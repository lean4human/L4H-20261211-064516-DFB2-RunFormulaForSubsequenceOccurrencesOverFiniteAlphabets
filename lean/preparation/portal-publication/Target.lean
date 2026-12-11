import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (m r R : ℕ) (x : Fin r → Fin m) (y : Fin R → Fin m)
        (u : Fin r → ℕ) (v : Fin R → ℕ),
      2 ≤ m →
      (∀ i, 0 < u i) →
      (∀ j, 0 < v j) →
      (∀ i j : Fin r, i.val + 1 = j.val → x i ≠ x j) →
      (∀ i j : Fin R, i.val + 1 = j.val → y i ≠ y j) →
      let pattern := (List.ofFn (fun i => List.replicate (u i) (x i))).flatten
      let host := (List.ofFn (fun j => List.replicate (v j) (y j))).flatten
      let occurrences :=
        (Finset.univ.filter (fun f : Fin pattern.length → Fin host.length =>
          StrictMono f ∧ ∀ a : Fin pattern.length, host.get (f a) = pattern.get a)).card
      let endpoints :=
        Finset.univ.filter (fun g : Fin r → Fin R =>
          StrictMono g ∧ ∀ i : Fin r, y (g i) = x i)
      let earlierCount := fun (g : Fin r → Fin R) (i : Fin r) =>
        (Finset.univ.filter (fun j : Fin R =>
          (∀ t : Fin r, t < i → g t < j) ∧ j < g i ∧ y j = x i)).sum v
      occurrences = endpoints.sum (fun g =>
        Finset.univ.prod (fun i : Fin r =>
          Nat.choose (earlierCount g i + v (g i)) (u i) -
            Nat.choose (earlierCount g i) (u i)))
