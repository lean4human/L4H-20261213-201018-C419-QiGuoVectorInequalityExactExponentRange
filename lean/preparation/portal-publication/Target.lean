import Mathlib

def wishpool_target_prop : Prop := (
∀ α : ℝ,
  (∀ (n : ℕ), 0 < n →
    ∀ (x : ℝ), 0 < x →
    ∀ (weights : Fin n → ℝ), (∀ k : Fin n, 0 < weights k) →
      let total : ℝ := Finset.sum Finset.univ weights
      Finset.sum Finset.univ
          (fun k : Fin n => Real.rpow (weights k) α / (Real.exp (x / weights k) - 1)) ≤
        Real.rpow total α / (Real.exp (x / total) - 1)) ↔
    0 ≤ α
)
