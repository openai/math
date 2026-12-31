module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD

/-! # Contractions in the real frame -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

variable (e : ℝ)

public section

lemma covector_rc (f) : rc (covector e f) = covector e f := by
  funext j
  cases j using quadCases <;> simp [rc, covector, sub_eq_add_neg]

lemma coLeg_rc (i) : rc (coLeg e i) = coLeg e i := covector_rc e _

private lemma expand (f : Fin 4 → ℂ) :
    quad (f 0) (e * ((f 1 - Complex.I * f 2) / (Real.sqrt 2 : ℂ)))
      (e * ((f 1 + Complex.I * f 2) / (Real.sqrt 2 : ℂ))) (f 3) =
    ∑ i, f i • coLeg e i := by
  rw [Fin.sum_univ_four]
  simp [coLeg, covector]
  funext j
  cases j using quadCases <;> simp <;> ring

lemma covector_eq (f) : covector e f = ∑ i, f i • coLeg e i :=
  expand e (fun i => f i)

lemma State.symbol_covector (s : State) (w l : ℝ) (f) :
    s.symbol w l (covector e f) = ∑ i, f i • s.symbol w l (coLeg e i) := by
  rw [covector_eq]
  simp only [Fin.sum_univ_four, State.symbol_add, State.symbol_smul]

lemma coLeg_depth (i) : coLeg e i 3 = if i = 3 then 1 else 0 := by
  simp [coLeg, covector, apply_ite Complex.ofReal]

lemma D_coLeg (f) (p) :
    D e f p = ∑ i, (fderiv ℝ f p (leg p i)) • coLeg e i :=
  expand e (fun i => fderiv ℝ f p (leg p i))

lemma pair_D_coLeg (f) (p) (v) :
    pair (D e f p) v = ∑ i, pair (coLeg e i) v * fderiv ℝ f p (leg p i) := by
  rw [D_coLeg]
  simp only [Fin.sum_univ_four, pair_add_left, pair_smul_left, mul_comm (pair _ _)]

lemma pair_coLeg_conj (i) (v) :
    conj (pair (coLeg e i) v) = pair (coLeg e i) (rc v) := by
  rw [← pair_rc_rc, coLeg_rc]

lemma pair_coLeg_re (i) {v} (h : rc v = v) :
    ((pair (coLeg e i) v).re : ℂ) = pair (coLeg e i) v := by
  rw [← Complex.conj_eq_iff_re, pair_coLeg_conj, h]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
