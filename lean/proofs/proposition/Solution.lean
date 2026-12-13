-- trureturing-ref: 0e76509f4777b23fab61ab6b5b2fa258fe8a435a
import Target
import D5.S3.Analytic.QiGuoMatrixParameters.Result

open scoped BigOperators

open D5.S3.Analytic.QiGuoMatrixParameters.Result (summand)

def QiGuo.VectorInequality (α : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x →
    ∀ (weights : Fin n → ℝ), (∀ k, 0 < weights k) →
      (∑ k, summand α x (weights k)) ≤ summand α x (∑ k, weights k)

theorem QiGuo.vectorOfMatrix (α : ℝ) (hα : 0 ≤ α) : QiGuo.VectorInequality α := by
  intro n hn x hx weights hw
  have hmatrix := (D5.S3.Analytic.QiGuoMatrixParameters.Result.result α 2).2
    (Or.inr ⟨hα, le_rfl⟩)
  let oneRow : Matrix (Fin 1) (Fin n) ℝ := fun _ j => weights j
  have hrow := hmatrix 1 n Nat.zero_lt_one hn oneRow (fun _ j => hw j) x hx
  simp only [Fin.sum_univ_one, oneRow] at hrow
  linarith

theorem QiGuo.exponentOfVector (α : ℝ) (h : QiGuo.VectorInequality α) : 0 ≤ α := by
  have hmatrix : ∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (a : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < a i j) →
      ∀ (x : ℝ), 0 < x →
        2 * (∑ i, ∑ j, summand α x (a i j)) ≤
          (∑ i, summand α x (∑ j, a i j)) + (∑ j, summand α x (∑ i, a i j)) := by
    intro m n hm hn a ha x hx
    have hrow : (∑ i, ∑ j, summand α x (a i j)) ≤
        ∑ i, summand α x (∑ j, a i j) :=
      Finset.sum_le_sum (fun i _ => h n hn x hx (a i) (ha i))
    have hcol : (∑ j, ∑ i, summand α x (a i j)) ≤
        ∑ j, summand α x (∑ i, a i j) :=
      Finset.sum_le_sum (fun j _ => h m hm x hx (fun i => a i j) (fun i => ha i j))
    rw [Finset.sum_comm] at hcol
    linarith
  rcases (D5.S3.Analytic.QiGuoMatrixParameters.Result.result α 2).1 hmatrix with hbad | hgood
  · norm_num at hbad
  · exact hgood.1

theorem wishpool_solution : wishpool_target_prop := by
  intro α
  change QiGuo.VectorInequality α ↔ 0 ≤ α
  exact ⟨QiGuo.exponentOfVector α, QiGuo.vectorOfMatrix α⟩
