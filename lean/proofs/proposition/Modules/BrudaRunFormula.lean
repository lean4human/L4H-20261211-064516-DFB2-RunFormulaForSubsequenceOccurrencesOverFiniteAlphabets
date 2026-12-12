import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

open scoped BigOperators
namespace BrudaSubsequenceRuns

variable {A : Type*} [DecidableEq A]

def endingChoices (earlier final : Finset A) (k : ℕ) : Finset (Finset A) :=
  (earlier ∪ final).powersetCard k \ earlier.powersetCard k

theorem mem_endingChoices {earlier final chosen : Finset A} {k : ℕ} :
    chosen ∈ endingChoices earlier final k ↔
      chosen ⊆ earlier ∪ final ∧ chosen.card = k ∧ ¬ chosen ⊆ earlier := by
  rw [endingChoices, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hc⟩, hno⟩
    exact ⟨hsub, hc, fun h => hno ⟨h, hc⟩⟩
  · rintro ⟨hsub, hc, hno⟩
    exact ⟨⟨hsub, hc⟩, fun h => hno h.1⟩

theorem endingChoices_card (earlier final : Finset A) (k : ℕ)
    (disjoint : Disjoint earlier final) :
    (endingChoices earlier final k).card =
      (earlier.card + final.card).choose k - earlier.card.choose k := by
  rw [endingChoices, Finset.card_sdiff_of_subset
    (Finset.powersetCard_mono Finset.subset_union_left)]
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_union_of_disjoint disjoint]

theorem selected_blocks_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (earlier final : ι → Finset A) (k : ι → ℕ)
    (disjoint : ∀ i, Disjoint (earlier i) (final i)) :
    Fintype.card (∀ i, ↥(endingChoices (earlier i) (final i) (k i))) =
      ∏ i : ι, (((earlier i).card + (final i).card).choose (k i) -
        (earlier i).card.choose (k i)) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe, endingChoices_card _ _ _ (disjoint i)]

end BrudaSubsequenceRuns

open scoped BigOperators

namespace BrudaSubsequenceRuns

def word {A : Type*} {r : ℕ} (x : Fin r → A) (u : Fin r → ℕ) : List A :=
  (List.ofFn (fun i => List.replicate (u i) (x i))).flatten

@[simp] theorem word_succ {A : Type*} {r : ℕ} (x : Fin (r + 1) → A)
    (u : Fin (r + 1) → ℕ) :
    word x u = List.replicate (u 0) (x 0) ++
      word (fun i => x i.succ) (fun i => u i.succ) := by
  simp [word, List.ofFn_succ]

theorem word_length {A : Type*} {r : ℕ} (x : Fin r → A) (u : Fin r → ℕ) :
    (word x u).length = ∑ i, u i := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    rw [word_succ, List.length_append, List.length_replicate, ih, Fin.sum_univ_succ]

def position {A : Type*} {r : ℕ} (x : Fin r → A) (u : Fin r → ℕ) :
    (i : Fin r) × Fin (u i) ≃ Fin (word x u).length :=
  finSigmaFinEquiv.trans (finCongr (word_length x u).symm)

def offset {r : ℕ} (u : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ t : Fin i.val, u (Fin.castLE i.isLt.le t)

@[simp] theorem position_val {A : Type*} {r : ℕ} (x : Fin r → A)
    (u : Fin r → ℕ) (i : Fin r) (k : Fin (u i)) :
    (position x u ⟨i, k⟩).val = offset u i + k.val :=
  finSigmaFinEquiv_apply ⟨i, k⟩

@[simp] theorem offset_zero {r : ℕ} (u : Fin (r + 1) → ℕ) : offset u 0 = 0 := by
  simp [offset]

@[simp] theorem offset_succ {r : ℕ} (u : Fin (r + 1) → ℕ) (i : Fin r) :
    offset u i.succ = u 0 + offset (fun t : Fin r => u t.succ) i := by
  change (∑ t : Fin (i.val + 1), u (Fin.castLE i.succ.isLt.le t)) =
    u 0 + ∑ t : Fin i.val, u ((Fin.castLE i.isLt.le t).succ)
  rw [Fin.sum_univ_succ]
  rfl

theorem word_get_position {A : Type*} {r : ℕ} (x : Fin r → A)
    (u : Fin r → ℕ) (i : Fin r) (k : Fin (u i)) :
    (word x u).get (position x u ⟨i, k⟩) = x i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      have hk : k.val < (List.replicate (u 0) (x 0)).length := by simp
      simp only [List.get_eq_getElem, position_val, offset_zero, Nat.zero_add, word_succ,
        List.getElem_append_left hk, List.getElem_replicate]
    | succ i =>
      have hk := ih (fun t => x t.succ) (fun t => u t.succ) i k
      simp only [List.get_eq_getElem, position_val, offset_succ, word_succ] at hk ⊢
      rw [List.getElem_append_right (by simp; omega)]
      convert hk using 2
      simp
      omega

theorem offset_add_le {r : ℕ} (u : Fin r → ℕ) {i j : Fin r} (h : i < j) :
    offset u i + u i ≤ offset u j := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        simp only [offset_succ]
        have hij := ih (fun t => u t.succ) (Fin.succ_lt_succ_iff.mp h)
        omega

theorem position_lt_of_run_lt {A : Type*} {r : ℕ} (x : Fin r → A)
    (u : Fin r → ℕ) {i j : Fin r} (hi : i < j) (a : Fin (u i)) (b : Fin (u j)) :
    position x u ⟨i, a⟩ < position x u ⟨j, b⟩ := by
  have h := offset_add_le u hi
  have ha := a.isLt
  change (position x u ⟨i, a⟩).val < (position x u ⟨j, b⟩).val
  simp only [position_val]
  omega

theorem run_le_of_position_le {A : Type*} {r : ℕ} (x : Fin r → A)
    (u : Fin r → ℕ) (a b : (i : Fin r) × Fin (u i))
    (h : position x u a ≤ position x u b) : a.1 ≤ b.1 := by
  apply le_of_not_gt
  intro hlt
  exact (not_lt_of_ge h) (position_lt_of_run_lt x u hlt b.2 a.2)

def runOf {A : Type*} {R : ℕ} (y : Fin R → A) (v : Fin R → ℕ)
    (p : Fin (word y v).length) : Fin R :=
  ((position y v).symm p).1

theorem runOf_mono {A : Type*} {R : ℕ} (y : Fin R → A) (v : Fin R → ℕ) :
    Monotone (runOf y v) := by
  intro a b hab
  apply run_le_of_position_le y v ((position y v).symm a) ((position y v).symm b)
  simpa using hab

theorem runOf_letter {A : Type*} {R : ℕ} (y : Fin R → A) (v : Fin R → ℕ)
    (p : Fin (word y v).length) : y (runOf y v p) = (word y v).get p := by
  let q := (position y v).symm p
  change y q.1 = _
  have h := word_get_position y v q.1 q.2
  change (word y v).get (position y v q) = y q.1 at h
  simpa [q] using h.symm

variable {A : Type*} {r R : ℕ} {x : Fin r → A} {u : Fin r → ℕ}
  {y : Fin R → A} {v : Fin R → ℕ}

def lastOffset (u : Fin r → ℕ) (hu : ∀ i, 0 < u i) (i : Fin r) : Fin (u i) :=
  ⟨u i - 1, by have := hu i; omega⟩

variable (f : Fin (word x u).length → Fin (word y v).length)

def terminalRun (hu : ∀ i, 0 < u i) (i : Fin r) : Fin R :=
  runOf y v (f (position x u ⟨i, lastOffset u hu i⟩))

theorem selected_run_letter
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a)
    (i : Fin r) (k : Fin (u i)) :
    y (runOf y v (f (position x u ⟨i, k⟩))) = x i := by
  rw [runOf_letter y v, hletter, word_get_position]

theorem selected_run_finishes_by (hf : StrictMono f)
    (hu : ∀ i, 0 < u i) (i : Fin r) (k : Fin (u i)) :
    runOf y v (f (position x u ⟨i, k⟩)) ≤ terminalRun f hu i := by
  apply runOf_mono y v
  apply hf.monotone
  change (position x u ⟨i, k⟩).val ≤ (position x u ⟨i, lastOffset u hu i⟩).val
  rw [position_val, position_val]
  have hk := k.isLt
  simp only [lastOffset]
  omega

theorem terminalRun_letter (hu : ∀ i, 0 < u i)
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a) (i : Fin r) :
    y (terminalRun f hu i) = x i :=
  selected_run_letter f hletter i (lastOffset u hu i)

theorem terminalRun_before_adjacent (hf : StrictMono f) (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j)
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a)
    {i j : Fin r} (hij : i.val + 1 = j.val) (k : Fin (u j)) :
    terminalRun f hu i < runOf y v (f (position x u ⟨j, k⟩)) := by
  apply lt_of_le_of_ne
  · apply runOf_mono y v
    apply hf.monotone
    apply le_of_lt
    exact position_lt_of_run_lt x u (by change i.val < j.val; omega) _ _
  · intro heq
    apply hx i j hij
    rw [← terminalRun_letter f hu hletter i, heq, selected_run_letter f hletter]

theorem terminalRun_strictMono (hf : StrictMono f) (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j)
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a) :
    StrictMono (terminalRun f hu) := by
  cases r with
  | zero => exact fun i _ _ => i.elim0
  | succ r =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact terminalRun_before_adjacent f hf hu hx hletter rfl _

theorem selected_run_after_earlier (hf : StrictMono f) (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j)
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a)
    {t i : Fin r} (hti : t < i) (k : Fin (u i)) :
    terminalRun f hu t < runOf y v (f (position x u ⟨i, k⟩)) := by
  change t.val < i.val at hti
  let j : Fin r := ⟨i.val - 1, by have := i.isLt; omega⟩
  have htj : t ≤ j := by change t.val ≤ i.val - 1; omega
  have hji : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
  exact lt_of_le_of_lt ((terminalRun_strictMono f hf hu hx hletter).monotone htj)
    (terminalRun_before_adjacent f hf hu hx hletter hji k)

def positionsIn (y : Fin R → A) (v : Fin R → ℕ) (s : Finset (Fin R)) :
    Finset (Fin (word y v).length) :=
  (s.sigma (fun _ => Finset.univ : (j : Fin R) → Finset (Fin (v j)))).map
    (position y v).toEmbedding

@[simp] theorem mem_positionsIn (s : Finset (Fin R)) (p : Fin (word y v).length) :
    p ∈ positionsIn y v s ↔ runOf y v p ∈ s := by
  unfold positionsIn runOf
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, heq⟩
    have h : q = (position y v).symm p := (position y v).eq_symm_apply.mpr heq
    subst q
    exact (Finset.mem_sigma.mp hq).1
  · intro h
    refine ⟨(position y v).symm p, Finset.mem_sigma.mpr ⟨h, Finset.mem_univ _⟩, ?_⟩
    exact (position y v).apply_symm_apply p

@[simp] theorem card_positionsIn (s : Finset (Fin R)) :
    (positionsIn y v s).card = ∑ j ∈ s, v j := by
  simp [positionsIn, Finset.card_sigma]

end BrudaSubsequenceRuns

namespace BrudaSubsequenceRuns

variable {A : Type*} [DecidableEq A] {r R : ℕ} {x : Fin r → A}
  {u : Fin r → ℕ} {y : Fin R → A} {v : Fin R → ℕ}

def earlierRuns (x : Fin r → A) (y : Fin R → A) (g : Fin r → Fin R) (i : Fin r) :
    Finset (Fin R) :=
  Finset.univ.filter (fun j => (∀ t : Fin r, t < i → g t < j) ∧ j < g i ∧ y j = x i)

def earlierPositions (x : Fin r → A) (y : Fin R → A) (v : Fin R → ℕ)
    (g : Fin r → Fin R) (i : Fin r) : Finset (Fin (word y v).length) :=
  positionsIn y v (earlierRuns x y g i)

def finalPositions (y : Fin R → A) (v : Fin R → ℕ) (g : Fin r → Fin R)
    (i : Fin r) : Finset (Fin (word y v).length) :=
  positionsIn y v {g i}

@[simp] theorem mem_earlierPositions (g : Fin r → Fin R) (i : Fin r)
    (p : Fin (word y v).length) :
    p ∈ earlierPositions x y v g i ↔
      (∀ t : Fin r, t < i → g t < runOf y v p) ∧
        runOf y v p < g i ∧ y (runOf y v p) = x i := by
  simp [earlierPositions, earlierRuns]

omit [DecidableEq A] in
@[simp] theorem mem_finalPositions (g : Fin r → Fin R) (i : Fin r)
    (p : Fin (word y v).length) :
    p ∈ finalPositions y v g i ↔ runOf y v p = g i := by
  simp [finalPositions]

theorem earlier_final_disjoint (g : Fin r → Fin R) (i : Fin r) :
    Disjoint (earlierPositions x y v g i) (finalPositions y v g i) := by
  rw [Finset.disjoint_left]
  intro p he hf
  exact (ne_of_lt ((mem_earlierPositions g i p).mp he).2.1)
    ((mem_finalPositions g i p).mp hf)

def pickedBlock (f : Fin (word x u).length → Fin (word y v).length)
    (i : Fin r) : Finset (Fin (word y v).length) :=
  Finset.univ.image (fun k : Fin (u i) => f (position x u ⟨i, k⟩))

omit [DecidableEq A] in
theorem pickedBlock_card {f : Fin (word x u).length → Fin (word y v).length}
    (hf : StrictMono f) (i : Fin r) : (pickedBlock f i).card = u i := by
  rw [pickedBlock, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  have h := (position x u).injective (hf.injective hab)
  cases h
  rfl

theorem pickedBlock_mem {f : Fin (word x u).length → Fin (word y v).length}
    (hf : StrictMono f) (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j)
    (hletter : ∀ a, (word y v).get (f a) = (word x u).get a) (i : Fin r) :
    pickedBlock f i ∈ endingChoices (earlierPositions x y v (terminalRun f hu) i)
      (finalPositions y v (terminalRun f hu) i) (u i) := by
  rw [mem_endingChoices]
  refine ⟨?_, pickedBlock_card hf i, ?_⟩
  · intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_union, mem_earlierPositions, mem_finalPositions]
    rcases lt_or_eq_of_le (selected_run_finishes_by f hf hu i k) with h | h
    · exact Or.inl ⟨fun t ht => selected_run_after_earlier f hf hu hx hletter ht k,
        h, selected_run_letter f hletter i k⟩
    · exact Or.inr h
  · intro hsub
    have hp : f (position x u ⟨i, lastOffset u hu i⟩) ∈ pickedBlock f i :=
      Finset.mem_image.mpr ⟨lastOffset u hu i, Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ ((mem_earlierPositions _ _ _).mp (hsub hp)).2.1

end BrudaSubsequenceRuns

namespace BrudaSubsequenceRuns

variable {A : Type*} [DecidableEq A] {r R : ℕ} {x : Fin r → A}
  {u : Fin r → ℕ} {y : Fin R → A} {v : Fin R → ℕ}

def endpointMaps (x : Fin r → A) (y : Fin R → A) : Finset (Fin r → Fin R) :=
  Finset.univ.filter (fun g => StrictMono g ∧ ∀ i, y (g i) = x i)

def blockChoices (x : Fin r → A) (u : Fin r → ℕ) (y : Fin R → A) (v : Fin R → ℕ)
    (g : Fin r → Fin R) (i : Fin r) : Finset (Finset (Fin (word y v).length)) :=
  endingChoices (earlierPositions x y v g i) (finalPositions y v g i) (u i)

abbrev Choices (x : Fin r → A) (u : Fin r → ℕ) (y : Fin R → A) (v : Fin R → ℕ) :=
  (g : ↥(endpointMaps x y)) × (∀ i, ↥(blockChoices x u y v g.val i))

def occurrences (x : Fin r → A) (u : Fin r → ℕ) (y : Fin R → A) (v : Fin R → ℕ) :
    Finset (Fin (word x u).length → Fin (word y v).length) :=
  Finset.univ.filter (fun f => StrictMono f ∧
    ∀ a : Fin (word x u).length, (word y v).get (f a) = (word x u).get a)

theorem endpointMaps_spec {g : Fin r → Fin R} (hg : g ∈ endpointMaps x y) :
    StrictMono g ∧ ∀ i, y (g i) = x i := by
  simpa [endpointMaps] using hg

theorem block_spec (c : Choices x u y v) (i : Fin r) :
    (c.2 i).val ⊆ earlierPositions x y v c.1.val i ∪ finalPositions y v c.1.val i ∧
    (c.2 i).val.card = u i ∧ ¬ (c.2 i).val ⊆ earlierPositions x y v c.1.val i :=
  mem_endingChoices.mp (c.2 i).property

def blockPosition (c : Choices x u y v) (i : Fin r) (k : Fin (u i)) :
    Fin (word y v).length :=
  (c.2 i).val.orderEmbOfFin (block_spec c i).2.1 k

theorem blockPosition_mem (c : Choices x u y v) (i : Fin r) (k : Fin (u i)) :
    blockPosition c i k ∈ (c.2 i).val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem run_of_blockPosition (c : Choices x u y v) (i : Fin r) (k : Fin (u i)) :
    let j := runOf y v (blockPosition c i k)
    (∀ t : Fin r, t < i → c.1.val t < j) ∧ j ≤ c.1.val i ∧ y j = x i := by
  have h := (block_spec c i).1 (blockPosition_mem c i k)
  change (blockPosition c i k ∈ _ ∪ _) at h
  rw [Finset.mem_union, mem_earlierPositions, mem_finalPositions] at h
  rcases h with ⟨hprev, hlt, hletter⟩ | heq
  · exact ⟨hprev, hlt.le, hletter⟩
  · rw [heq]
    have hg := endpointMaps_spec c.1.property
    exact ⟨fun _ ht => hg.1 ht, le_rfl, hg.2 i⟩

def stitch (c : Choices x u y v) (p : Fin (word x u).length) : Fin (word y v).length :=
  let a := (position x u).symm p
  blockPosition c a.1 a.2

@[simp] theorem stitch_position (c : Choices x u y v) (i : Fin r) (k : Fin (u i)) :
    stitch c (position x u ⟨i, k⟩) = blockPosition c i k := by
  change (fun a : (i : Fin r) × Fin (u i) => blockPosition c a.1 a.2)
    ((position x u).symm (position x u ⟨i, k⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem stitch_strictMono (c : Choices x u y v) : StrictMono (stitch c) := by
  intro a b hab
  obtain ⟨⟨i, k⟩, rfl⟩ := (position x u).surjective a
  obtain ⟨⟨j, l⟩, rfl⟩ := (position x u).surjective b
  simp only [stitch_position]
  rcases lt_or_eq_of_le (run_le_of_position_le x u ⟨i, k⟩ ⟨j, l⟩ hab.le) with hij | rfl
  · have h := lt_of_le_of_lt (run_of_blockPosition c i k).2.1
      ((run_of_blockPosition c j l).1 i hij)
    let p := (position y v).symm (blockPosition c i k)
    let q := (position y v).symm (blockPosition c j l)
    change p.1 < q.1 at h
    have hlt := position_lt_of_run_lt y v h p.2 q.2
    change position y v p < position y v q at hlt
    simpa [p, q] using hlt
  · apply ((c.2 i).val.orderEmbOfFin (block_spec c i).2.1).strictMono
    change (position x u ⟨i, k⟩).val < (position x u ⟨i, l⟩).val at hab
    simp only [position_val] at hab
    exact Nat.lt_of_add_lt_add_left hab

theorem stitch_letter (c : Choices x u y v) (a : Fin (word x u).length) :
    (word y v).get (stitch c a) = (word x u).get a := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (position x u).surjective a
  rw [stitch_position, word_get_position, ← runOf_letter y v]
  exact (run_of_blockPosition c i k).2.2

theorem pickedBlock_stitch (c : Choices x u y v) (i : Fin r) :
    pickedBlock (stitch c) i = (c.2 i).val := by
  simp only [pickedBlock, stitch_position, blockPosition, Finset.image_orderEmbOfFin_univ]

theorem terminalRun_stitch (c : Choices x u y v) (hu : ∀ i, 0 < u i) :
    terminalRun (stitch c) hu = c.1.val := by
  funext i
  change runOf y v (stitch c (position x u ⟨i, lastOffset u hu i⟩)) = _
  rw [stitch_position]
  apply le_antisymm (run_of_blockPosition c i (lastOffset u hu i)).2.1
  obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp (block_spec c i).2.2
  have hpFinal := (Finset.mem_union.mp ((block_spec c i).1 hp)).resolve_left hnot
  rw [mem_finalPositions] at hpFinal
  obtain ⟨k, hk⟩ := ((c.2 i).val.orderIsoOfFin (block_spec c i).2.1).surjective ⟨p, hp⟩
  have hpk : blockPosition c i k = p := congrArg Subtype.val hk
  have hkl : k ≤ lastOffset u hu i := by
    change k.val ≤ u i - 1
    have := k.isLt
    omega
  rw [← hpFinal, ← hpk]
  exact runOf_mono y v (((c.2 i).val.orderEmbOfFin (block_spec c i).2.1).monotone hkl)

def stitchOccurrence (c : Choices x u y v) : ↥(occurrences x u y v) :=
  ⟨stitch c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stitch_strictMono c, stitch_letter c⟩⟩

theorem stitchOccurrence_injective (hu : ∀ i, 0 < u i) :
    Function.Injective (stitchOccurrence (x := x) (u := u) (y := y) (v := v)) := by
  intro c d h
  have hs : stitch c = stitch d := congrArg Subtype.val h
  have hends : c.1 = d.1 :=
    Subtype.ext ((terminalRun_stitch c hu).symm.trans ((congrArg (terminalRun · hu) hs).trans
      (terminalRun_stitch d hu)))
  have hblocks (i : Fin r) : (c.2 i).val = (d.2 i).val := by
    rw [← pickedBlock_stitch c i, ← pickedBlock_stitch d i, hs]
  cases c with
  | mk gc bc =>
    cases d with
    | mk gd bd =>
      change gc = gd at hends
      subst gd
      congr 1
      funext i
      exact Subtype.ext (hblocks i)

theorem stitchOccurrence_surjective (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j) :
    Function.Surjective (stitchOccurrence (x := x) (u := u) (y := y) (v := v)) := by
  intro f
  have hf := (Finset.mem_filter.mp f.property).2
  have hg : terminalRun f.val hu ∈ endpointMaps x y := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, terminalRun_strictMono f.val hf.1 hu hx hf.2,
      terminalRun_letter f.val hu hf.2⟩
  let c : Choices x u y v := ⟨⟨terminalRun f.val hu, hg⟩, fun i =>
    ⟨pickedBlock f.val i, pickedBlock_mem hf.1 hu hx hf.2 i⟩⟩
  refine ⟨c, Subtype.ext ?_⟩
  funext a
  obtain ⟨⟨i, k⟩, rfl⟩ := (position x u).surjective a
  change stitch c (position x u ⟨i, k⟩) = f.val (position x u ⟨i, k⟩)
  rw [stitch_position]
  have hmono : StrictMono (fun l : Fin (u i) => f.val (position x u ⟨i, l⟩)) := by
    intro l l' h
    apply hf.1
    change (position x u ⟨i, l⟩).val < (position x u ⟨i, l'⟩).val
    simp only [position_val, Nat.add_lt_add_iff_left]
    exact h
  exact (congrFun (Finset.orderEmbOfFin_unique (block_spec c i).2.1
    (fun l => Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩) hmono) k).symm

end BrudaSubsequenceRuns

namespace BrudaSubsequenceRuns

theorem run_formula {A : Type*} [DecidableEq A] {r R : ℕ}
    (x : Fin r → A) (u : Fin r → ℕ) (y : Fin R → A) (v : Fin R → ℕ)
    (hu : ∀ i, 0 < u i)
    (hx : ∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j) :
    (occurrences x u y v).card = (endpointMaps x y).sum (fun g =>
      Finset.univ.prod (fun i =>
        Nat.choose ((∑ j ∈ earlierRuns x y g i, v j) + v (g i)) (u i) -
          Nat.choose (∑ j ∈ earlierRuns x y g i, v j) (u i))) := by
  rw [← Fintype.card_coe]
  have e := Equiv.ofBijective (stitchOccurrence (x := x) (u := u) (y := y) (v := v))
    ⟨stitchOccurrence_injective hu, stitchOccurrence_surjective hu hx⟩
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (endpointMaps x y)]
  apply Finset.sum_congr rfl
  intro g _
  unfold blockChoices
  rw [selected_blocks_count _ _ u (earlier_final_disjoint (x := x) (y := y) (v := v) g.val)]
  apply Finset.prod_congr rfl
  intro i _
  simp [earlierPositions, finalPositions]

end BrudaSubsequenceRuns
