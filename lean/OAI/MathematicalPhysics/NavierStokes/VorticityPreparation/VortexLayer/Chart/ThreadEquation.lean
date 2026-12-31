module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates

/-!
# The thread equation

Reusable matrix calculus for moving frames.
`Thread I t P Q B` says that, at the point in question, `B` intertwines
the evolution ℬ ↦ Qℬ with ℬ ↦ Pℬ: it satisfies the differential equation
B′ = PB − BQ. This only requires an algebra. For matrices, think of the
action on vectors: if u′ = Qu then (Bu)′ = P(Bu).

Also `Scaling` for weights, and `thread_ax` for unwinding axes.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer.Chart

open Set
open scoped FastNormed

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- Derivative along a path, in two frames. -/
def Thread (I : Set ℝ) (t : ℝ) (P Q : M) (B : ℝ → M) : Prop :=
  HasDerivWithinAt B (P * B t - B t * Q) I t

namespace Thread

variable {I : Set ℝ} {t : ℝ} {P Q R : M} {B C : ℝ → M}

lemma mul (hb : Thread I t P Q B) (hc : Thread I t Q R C) :
    Thread I t P R (fun s => B s * C s) := by
  apply (HasDerivWithinAt.mul hb hc).congr_deriv
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

lemma congr (hb : Thread I t P Q B) (ht : t ∈ I) (h : EqOn C B I) :
    Thread I t P Q C := by
  unfold Thread
  rw [h ht]
  exact HasDerivWithinAt.congr hb (fun _ hi => h hi) (h ht)

lemma zero : Thread I t P Q (fun _ => (0 : M)) := by
  unfold Thread
  rw [mul_zero, zero_mul, sub_zero]
  exact hasDerivWithinAt_const ..

lemma const (B : M) : Thread I t 0 0 (fun _ => B) := by
  unfold Thread
  rw [mul_zero, zero_mul, sub_zero]
  exact hasDerivWithinAt_const ..

lemma ringInverse [CompleteSpace M] (hb : Thread I t P Q B) (hi : IsUnit (B t)) :
    Thread I t Q P (fun s => Ring.inverse (B s)) := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) hi.unit
  rw [← Ring.inverse_unit, IsUnit.unit_spec] at h
  refine (h.comp_hasDerivWithinAt t hb).congr_deriv ?_
  let D := Ring.inverse (B t)
  have hd : B t * D = 1 := Ring.mul_inverse_cancel _ hi
  have hd' : D * B t = 1 := Ring.inverse_mul_cancel _ hi
  change -(D * (P * B t - B t * Q) * D) = _
  rw [mul_sub, ← mul_assoc D (B t), hd', one_mul, sub_mul, neg_sub,
    mul_assoc, mul_assoc, hd, mul_one]

lemma inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P Q : E →L[ℝ] E} {B : ℝ → E →L[ℝ] E} (hb : Thread I t P Q B)
    (hi : (B t).IsInvertible) :
    Thread I t Q P (fun s => (B s).inverse) := by
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact hb.ringInverse ⟨⟨_, _, hi.self_comp_inverse, hi.inverse_comp_self⟩, rfl⟩

lemma from_zero (h : HasDerivWithinAt B (P * B t) I t) : Thread I t P 0 B := by
  rw [Thread, mul_zero, sub_zero]
  exact h

open scoped FastVector in
lemma transpose {P Q : Mat 3 3} {B : ℝ → Mat 3 3} (hb : Thread I t P Q B) :
    Thread I t (-transp Q) (-transp P) (fun s => transp (B s)) := by
  refine ((transpCLM ℝ).hasFDerivAt.comp_hasDerivWithinAt t hb).congr_deriv ?_
  rw [map_sub, transpCLM_apply, transpCLM_apply, transp_mul, transp_mul,
    neg_mul, mul_neg, neg_sub_neg]

end Thread

/-- A scalar with prescribed logarithmic derivative (also allows zeros). -/
def Scaling (I : Set ℝ) (t a : ℝ) (r : ℝ → ℝ) : Prop :=
  HasDerivWithinAt r (a * r t) I t

variable {I : Set ℝ} {t a b : ℝ} {r f : ℝ → ℝ}

namespace Scaling

lemma rate (h : Scaling I t a r) (he : a = b) : Scaling I t b r := he ▸ h

lemma const (x : ℝ) : Scaling I t 0 (fun _ => x) := by
  rw [Scaling, zero_mul]
  exact hasDerivWithinAt_const ..

lemma ratio (h : Scaling I t a r) (k : Scaling I t b f) (hn : f t ≠ 0) :
    Scaling I t (a - b) (fun s => r s / f s) := by
  refine (HasDerivWithinAt.div h k hn).congr_deriv ?_
  field_simp

lemma inverse (h : Scaling I t a r) (hn : r t ≠ 0) : Scaling I t (-a) (fun s => (r s)⁻¹) := by
  simpa only [zero_sub, one_div] using (const 1).ratio h hn

lemma power (h : Scaling I t a r) (q : ℝ) (hn : r t ≠ 0) :
    Scaling I t (a * q) (fun s => r s ^ q) := by
  refine (HasDerivWithinAt.rpow_const h (.inl hn)).congr_deriv ?_
  rw [Real.rpow_sub_one hn]
  field_simp

lemma inverse_cube (h : Scaling I t (-a) r) (hn : r t ≠ 0) :
    Scaling I t (a * 3) (fun s => (r s ^ 3)⁻¹) := by
  have g := h.power 3 hn
  norm_num at g
  simpa using g.inverse (pow_ne_zero _ hn)

end Scaling

lemma Thread.weight {P Q : M} {B : ℝ → M} (hb : Thread I t P Q B) (h : Scaling I t a r) :
    Thread I t (P + a • (1 : M)) Q (fun s => r s • B s) := by
  refine (HasDerivWithinAt.smul h hb).congr_deriv ?_
  rw [add_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc, mul_smul, smul_sub,
    sub_add_eq_add_sub]

lemma Thread.smul {P Q : M} {B : ℝ → M} (hb : Thread I t P Q B) (a : ℝ) :
    Thread I t P Q (fun s => a • B s) := by
  simpa only [zero_smul, add_zero] using hb.weight (.const a)

lemma Thread.weightRight {P Q : M} {B : ℝ → M} (hb : Thread I t P Q B)
    (h : Scaling I t a r) :
    Thread I t P (Q - a • (1 : M)) (fun s => r s • B s) := by
  apply (hb.weight h).congr_deriv
  rw [add_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm a _ 1, mul_one,
    sub_sub_eq_add_sub]

open scoped FastVector

private lemma vert (d : ℝ) : vertScale d = 1 + (d - 1) • outer ez ez := by
  rw [vertScale_eq]
  have : outer ez ez = (EuclideanSpace.proj 2).smulRight ez := by
    ext v : 1
    rw [outer_apply, show dot ez v = v 2 from dot_unitVec_left 2 v]
    rfl
  rw [this]

lemma Scaling.vertical (h : Scaling I t a r) :
    Thread I t 0 (-(a • outer ez ez)) (fun s => vertScale (r s)) := by
  rw [Thread, zero_mul, zero_sub, mul_neg, neg_neg]
  suffices HasDerivWithinAt (fun s => 1 + (r s - 1) • outer ez ez)
      (vertScale (r t) * (a • outer ez ez)) I t by simpa only [vert]
  refine (((HasDerivWithinAt.sub_const 1 h).smul_const _).const_add 1).congr_deriv ?_
  ext v : 1
  rw [mul_smul_comm, smul_apply, smul_apply, mul_apply_eq_comp,
    outer_apply, map_smul, vertScale_ez, smul_smul, smul_smul, smul_smul, mul_right_comm]

/-- The diagonal thread of the unwinding axes. -/
theorem thread_ax {c : Chart} {t γ : ℝ} (hne : c.R t ≠ 0)
    (hr : HasDerivAt c.R (-γ * c.R t) t) {I : Set ℝ} :
    Thread I t 0 (γ • vertScale (-2)) c.ax := by
  have h : Scaling I t (-γ) c.R := hr.hasDerivWithinAt
  have e : γ • vertScale (-2) = -((γ * 3) • outer ez ez) - (-γ) • (1 : Mat 3 3) := by
    rw [vert, smul_add, smul_smul, show (-2 : ℝ) - 1 = -3 by norm_num,
      mul_neg, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
  rw [e]
  exact (h.inverse_cube hne).vertical.weightRight h

end VorticityPreparation.VortexLayer.Chart

end

end OAI.MathematicalPhysics.NavierStokes
