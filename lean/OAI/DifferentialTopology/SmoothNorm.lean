module

public import OAI.DifferentialTopology.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smoothness of the norm away from zero and differential formulas for scalar operations. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped InnerProductSpace
variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {x : X} {g : X → E}

section Inv
variable {A : Type} [NormedField A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {t : X → A}

@[fun_prop] lemma SmoothAt.inv {z : A} (p : z ≠ 0) :
    SmoothAt (fun v : A => v⁻¹) z := by
 apply smoothAt_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact contDiffAt_inv ℝ q
@[tangent_differential] lemma SmoothAt.inv.differentialRule {z : A} (p : z ≠ 0) (w : A) :
    differential (fun v : A => v⁻¹) z w = -(w/(z^2)) := by
 rw [differential_eq_fderiv, hasFDerivAt_inv' p |>.fderiv]
 simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
 rw [div_eq_mul_inv, ←inv_pow]
 ring

lemma SmoothAt.recip (a : SmoothAt t x) (p : t x ≠ 0) : SmoothAt (fun y => (t y)⁻¹) x :=
    a.thenComp (.inv p)

@[fun_prop] lemma SmoothAt.div {s : X → A} (a : SmoothAt s x) (b : SmoothAt t x) (p : t x ≠ 0) :
    SmoothAt (fun y => s y / t y) x := by
 simp_rw [div_eq_mul_inv]; exact a.mul (b.recip p)
@[tangent_differential] lemma SmoothAt.div.differentialRule {s : X → A} (a : SmoothAt s x) (b : SmoothAt t x) (p : t x ≠ 0) (w : Ambient X) :
    differential (fun y => s y/t y) x w = differential s x w/t x - s x * (differential t x w/(t x)^2) := by
 simp only [div_eq_mul_inv]
 simp [differentialProc, div_eq_mul_inv, sub_eq_add_neg]
 ring
end Inv

section Pow
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {t : X → A}

@[fun_prop] lemma SmoothAt.pow (a : SmoothAt t x) (n : ℕ) :
    SmoothAt (fun y => t y ^ n) x := a.thenComp (.of_contDiff (by fun_prop) (f := fun y => y^n))
@[tangent_differential] lemma SmoothAt.pow.differentialRule (a : SmoothAt t x) (n : ℕ) (w : Ambient X) :
    differential (fun y => t y ^ n) x w = n * t x ^ (n-1) * differential t x w := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun y => t y^n) = (fun y => ambientMap t y ^ n) := by rw[ambientMap_eq_comp, ambientMap_eq_comp t]; rfl
 rw[differential, e, (a.hasFDerivAt_ambientMap.pow n).fderiv, ambientMap_embed]
 simp; rfl
end Pow

@[fun_prop] lemma SmoothAt.inner {f : X → E} (a : SmoothAt f x) (b : SmoothAt g x) :
    SmoothAt (fun y =>⟪f y, g y⟫_ℝ) x := by
 apply (a.mk b).thenComp (g := fun q =>⟪q.1, q.2⟫_ℝ)
 exact .of_contDiff contDiff_inner

@[tangent_differential] lemma SmoothAt.inner.differentialRule {f : X → E} (a : SmoothAt f x) (b : SmoothAt g x) (w : Ambient X) :
    differential (fun y =>⟪f y, g y⟫_ℝ) x w =⟪f x, differential g x w⟫_ℝ+⟪differential f x w, g x⟫_ℝ := by
 have : Nonempty X := ⟨x⟩
 have e : ambientMap (fun y =>⟪f y, g y⟫_ℝ) = (fun y =>⟪ambientMap f y, ambientMap g y⟫_ℝ) := by rw[ambientMap_eq_comp, ambientMap_eq_comp f, ambientMap_eq_comp g]; rfl
 rw[differential, e, (a.hasFDerivAt_ambientMap.inner ℝ b.hasFDerivAt_ambientMap).fderiv, ambientMap_embed, ambientMap_embed]
 exact fderivInnerCLM_apply ℝ _ _

@[fun_prop] lemma SmoothAt.norm_sq (a : SmoothAt g x) :
    SmoothAt (fun y =>‖g y‖ ^2) x := a.thenComp (.of_contDiff (contDiff_norm_sq ℝ))
@[tangent_differential] lemma SmoothAt.norm_sq.differentialRule (a : SmoothAt g x) (w : Ambient X) :
    differential (fun y =>‖g y‖ ^2) x w = 2*⟪g x, differential g x w⟫_ℝ := by
 simp_rw[←real_inner_self_eq_norm_sq]
 rw [SmoothAt.inner.differentialRule a a, real_inner_comm (g x), two_mul]

@[fun_prop] lemma SmoothAt.sqr {z : ℝ} (p : z ≠ 0) :
    SmoothAt Real.sqrt z := by
 apply smoothAt_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact Real.contDiffAt_sqrt q

@[tangent_differential] lemma SmoothAt.sqr.differentialRule {z : ℝ} (p : z ≠ 0) (w : ℝ) :
    differential Real.sqrt z w = w/(2*Real.sqrt z) := by
 rw [differential_eq_fderiv, (Real.hasDerivAt_sqrt p).hasFDerivAt.fderiv]
 change w * _ = _
 simp [div_eq_mul_inv]

@[fun_prop] lemma SmoothAt.norm' {z : E} (p : z ≠ 0) :
    SmoothAt (fun y : E =>‖y‖) z := by
 apply smoothAt_iff.mpr
 filter_upwards [eventually_ne_nhds p] with u q
 exact contDiffAt_norm ℝ q
@[tangent_differential] lemma SmoothAt.norm'.differentialRule {z : E} (p : z ≠ 0) (w : E) :
    differential (fun y : E =>‖y‖) z w =⟪z, w⟫_ℝ/‖z‖ := by
 have q :‖z‖^2 ≠ 0 := by positivity
 rw [show (fun y : E =>‖y‖) = (fun y : E =>√(‖y‖^2)) from funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm]
 erw [differential_apply_app (.norm_sq (.id z)) (.sqr q), SmoothAt.sqr.differentialRule q, SmoothAt.norm_sq.differentialRule (.id z), differential_apply_id, tangentProjection_apply_vector]
 erw [Real.sqrt_sq (norm_nonneg _)]
 simp
 field_simp

end DifferentialTopology

end

end

end OAI
