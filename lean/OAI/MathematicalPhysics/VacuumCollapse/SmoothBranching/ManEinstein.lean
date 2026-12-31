module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-! # Cosmological constant in four dimensions

The trace reversal of $\mathrm{Ric} - \Lambda g$ is $G + \Lambda g$, with $G$ the Einstein
tensor. Thus the vacuum equation (with constant $\Lambda$) is equivalent to the vanishing of
this trace-reversed tensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

open scoped TensorRing.Gen

open scoped ContDiff

private def tr (g h : Mat 4 4) : ℝ :=
  ∑ i, ∑ j, g⁻¹ i j * h i j

private lemma tr_sub (g h : Mat 4 4) (t : ℝ) :
    tr g (h - t • g) = tr g h - t * tr g g := by
  simp only [tr, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  tensor_ring

namespace Coord.IsMetricAt

variable {r : ℕ∞ω} {g : V 4 → Mat 4 4} {x : V 4}

private lemma tr_self (hg : IsMetricAt r g x) : tr (g x) (g x) = 4 := by
  change ∑ i, ((g x)⁻¹ * (g x).transpose) i i = 4
  rw [hg.isSymm.eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne)]
  simp

lemma einstein_add_smul (hg : IsMetricAt r g x) (Λ : ℝ) :
    einstein g x + Λ • g x = (ricci g x - Λ • g x) -
      (2⁻¹ * ∑ i, ∑ j, (g x)⁻¹ i j * (ricci g x - Λ • g x) i j) • g x := by
  let R := ricci g x
  let G := g x
  change R - (2⁻¹ * tr G R) • G + Λ • G =
    (R - Λ • G) - (2⁻¹ * tr G (R - Λ • G)) • G
  have ht : tr G G = 4 := hg.tr_self
  rw [tr_sub, ht]
  ext
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma einstein_add_smul_eq_zero (hg : IsMetricAt r g x) (Λ : ℝ) :
    einstein g x + Λ • g x = 0 ↔ ricci g x = Λ • g x := by
  rw [hg.einstein_add_smul, ← sub_eq_zero (a := ricci g x)]
  let R := ricci g x - Λ • g x
  let G := g x
  change R - (2⁻¹ * tr G R) • G = 0 ↔ R = 0
  have ht : tr G G = 4 := hg.tr_self
  have hz : tr G 0 = 0 := by simp [tr]
  constructor
  · intro h
    have h' := congrArg (tr G) h
    rw [tr_sub, hz, ht] at h'
    have h0 : tr G R = 0 := by linarith only [h']
    rwa [h0, mul_zero, zero_smul, sub_zero] at h
  · intro h
    rw [h, hz, mul_zero, zero_smul, sub_zero]

end Coord.IsMetricAt

namespace Mfd.IsMetricAt

variable {M : Mfd 4} {r : ℕ∞ω} {g : M → Mat 4 4} {x : M}

lemma einstein_add_smul (hg : M.IsMetricAt r g x) (Λ : ℝ) :
    M.einstein g x + Λ • g x = (M.ricci g x - Λ • g x) -
      (2⁻¹ * ∑ i, ∑ j, (g x)⁻¹ i j * (M.ricci g x - Λ • g x) i j) • g x := by
  have h := hg.coord.einstein_add_smul Λ
  rw [inChart_center] at h
  exact h

lemma einstein_add_smul_eq_zero (hg : M.IsMetricAt r g x) (Λ : ℝ) :
    M.einstein g x + Λ • g x = 0 ↔ M.ricci g x = Λ • g x := by
  have h := hg.coord.einstein_add_smul_eq_zero Λ
  rw [inChart_center] at h
  exact h

end Mfd.IsMetricAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
