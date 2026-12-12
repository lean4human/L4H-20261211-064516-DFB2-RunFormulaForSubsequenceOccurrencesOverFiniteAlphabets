import Target
import BrudaRunFormula

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m r R x y u v _ hu _ hx _
  exact BrudaSubsequenceRuns.run_formula x u y v hu hx
