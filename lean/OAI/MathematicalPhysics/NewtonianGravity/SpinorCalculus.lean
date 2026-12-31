module

public import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
public import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Canonical calculus of spinors

The Euclidean phase form on spinors is related directly to angular
momentum and frame rotations by

    Ω(v,w)/2 = ⟪J(w), δFrame Frameᵀ⟫,

where the velocity on the right is taken as a bivector and the variation
is by v. This is a primitive identity (the skew-symmetrized cotangent
one-form). It will allow angular frame/momentum parameters themselves
to be Darboux coordinates locally.

Also: the moment map generates left rotations, and momentum modulus
generates yaw.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section
namespace Spinor

open scoped FastNormed FastRotation RealInnerProductSpace
open Symp Filter Topology
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_sub → clm_sub, map_smul → clm_smul
attribute [local simp high] clm_zero clm_add clm_neg clm_sub clm_smul

variable {d : ℕ} (hd : d = 2 ∨ d = 3)
variable {w v : Spinor d}

local notation "Ω" => canon (V (d - 1))

/-! ### Analytic structure -/

lemma analyticAt_dot_self (w : Spinor d) : AnalyticAt ℝ (fun u => dot u u) w :=
  AnalyticAt.ngBilinear (hf := analyticAt_id) dot analyticAt_id

lemma analyticAt_I (w : Spinor d) : AnalyticAt ℝ I w :=
  (analyticAt_dot_self w).div_const

lemma analyticAt_toUnit (hw : w ≠ 0) : AnalyticAt ℝ toUnit w :=
  let h := dot_self_pos hw
  (AnalyticAt.ngSmul ((AnalyticAt.ngSqrt (analyticAt_dot_self w) h.ne').fun_inv
    (Real.sqrt_pos_of_pos h).ne'))
    analyticAt_id

lemma analyticAt_yaw (d) (θ : ℝ) : AnalyticAt ℝ (@yaw d) θ := by
  have h : AnalyticAt ℝ (fun t => t / 2) θ := analyticAt_id.div_const
  unfold yaw
  exact (AnalyticAt.ngSmul (Real.analyticAt_cos.fun_comp h) analyticAt_const).fun_add
    (AnalyticAt.ngSmul (Real.analyticAt_sin.fun_comp h) analyticAt_const)

include hd

lemma analyticAt_frame (hw : w ≠ 0) : AnalyticAt ℝ frame w := by
  have h := analyticAt_dot_self w
  have hn := (dot_self_pos hw).ne'
  have ha := AnalyticAt.ngClm (im.analyticAt w) spin
  have h₁ := (((analyticAt_const (v := (2 : ℝ))).fun_mul (re.analyticAt w)).fun_div h hn)
  have h₂ := ((analyticAt_const (v := (2 : ℝ))).fun_div h hn)
  refine (((analyticAt_const (v := (1 : V d →L[ℝ] V d))).fun_add
    (AnalyticAt.ngSmul h₁ ha)).fun_add (AnalyticAt.ngSmul h₂ (ha.fun_mul ha))).congr ?_
  exact (eventually_ne_nhds hw).mono fun _ hy => (frame_eq hd hy).symm

lemma analyticAt_pole (hw : w ≠ 0) : AnalyticAt ℝ pole w :=
  AnalyticAt.ngClmApply ((analyticAt_wedgeMap _).fun_comp (analyticAt_frame hd hw)) analyticAt_const

lemma analyticAt_J (w : Spinor d) : AnalyticAt ℝ J w := by
  rw [funext (J_eq hd)]
  exact AnalyticAt.ngSmul analyticAt_const
    (AnalyticAt.ngClm (AnalyticAt.ngBilinear (hf := (halfTurnGen.analyticAt w)) mul
      (bar.analyticAt w)) im)

lemma analyticAt_cayley (a : Biv d) : AnalyticAt ℝ cayley a := by
  rw [funext (cayley_eq hd)]
  exact AnalyticAt.fun_comp (analyticAt_toUnit (one_add_imag_ne hd a))
    (analyticAt_const.fun_add (imag.analyticAt a))

omit hd

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngSpinorRot {a : E → Biv d} {θ : E → ℝ}
    (ha : AnalyticAt ℝ a x) (hθ : AnalyticAt ℝ θ x) :
    AnalyticAt ℝ (fun t => rot (a t) (θ t)) x := by
  unfold rot
  have h := hθ.div_const (c := 2)
  exact (AnalyticAt.ngSmul (Real.analyticAt_cos.fun_comp h) analyticAt_const).fun_add
    (AnalyticAt.ngSmul (Real.analyticAt_sin.fun_comp h) (AnalyticAt.ngClm ha imag))

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngShortest {f g : E → V d}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : 0 < 1 + ⟪f x, g x⟫) :
    AnalyticAt ℝ (fun t => shortest (f t) (g t)) x := by
  have hp : 0 < 2 * (1 + ⟪f x, g x⟫) := by positivity
  have hc := (analyticAt_const (v := (1 : ℝ))).fun_add (AnalyticAt.ngInner hf hg)
  unfold shortest
  exact AnalyticAt.ngSmul ((AnalyticAt.ngSqrt (analyticAt_const.fun_mul hc) hp.ne').fun_inv
    (Real.sqrt_pos_of_pos hp).ne')
      ((AnalyticAt.ngSmul hc analyticAt_const).fun_add (AnalyticAt.ngClm
        (AnalyticAt.ngBilinear (hf := hf) wedge hg) imag))

include hd in
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngSpinorRead {u : E → Spinor d} {R :
    E → V d →L[ℝ] V d} {j : E → ℝ}
    (hu : AnalyticAt ℝ u x) (hR : AnalyticAt ℝ R x) (hj : AnalyticAt ℝ j x)
    (hu' : u x ≠ 0) (h : cayleyDen (R x * vadj (frame (u x))) ≠ 0) (hj' : 0 < j x) :
    AnalyticAt ℝ (fun t => read (u t) (R t) (j t)) x := by
  have hrel := hR.fun_mul (AnalyticAt.ngClm ((analyticAt_frame hd hu').fun_comp hu) vadj)
  have hI := I_pos hu'
  unfold read
  refine AnalyticAt.ngSmul (AnalyticAt.ngSqrt (hj.fun_div ((analyticAt_I _).fun_comp hu) hI.ne')
    (div_pos hj' hI).ne') (AnalyticAt.ngBilinear mul ?_ hu)
  exact (analyticAt_cayley hd _).fun_comp (AnalyticAt.fun_comp (analyticAt_cayleyInv h) hrel)

end

include hd in
lemma analyticAt_meridian {p : Biv d} (h : 0 < 1 + ⟪north d, p⟫) :
    AnalyticAt ℝ meridian p := by
  rcases hd with rfl | rfl
  · exact analyticAt_const
  · exact AnalyticAt.ngShortest analyticAt_const analyticAt_id h

/-! ### Canonical action -/

lemma canon_eq (u v : Spinor d) : Ω u v = dot u (halfTurnGen v) := by
  rw [canon_apply, dot_apply, halfTurnGen_apply]
  simp only [inner_neg_right]
  rw [real_inner_comm u.2, sub_eq_add_neg]

lemma halfTurnGen_sq (u : Spinor d) : halfTurnGen (halfTurnGen u) = -u := by
  simp [halfTurnGen_apply, Prod.ext_iff]

lemma canon_halfTurnGen (u v : Spinor d) : Ω (halfTurnGen u) v = dot u v := by
  rw [(isSymp_canon _).skew, canon_eq, halfTurnGen_sq, clm_neg, neg_neg, dot_comm]

lemma halfTurnGen_yaw (θ : ℝ) (u : Spinor d) :
    halfTurnGen (yaw θ u) = yaw θ (halfTurnGen u) := by simp [yaw_apply]

include hd

lemma canon_mul (u v w : Spinor d) :
    Ω (mul u v) (mul u w) = dot u u * Ω v w := by
  rw [canon_eq, halfTurnGen_mul hd, dot_mul_mul_left hd, canon_eq]

lemma preserves_mul (hw : dot w w = 1) : Preserves Ω Ω (mul w) := by
  intro u v
  rw [canon_mul hd, hw, _root_.one_mul]

lemma preserves_yaw (θ : ℝ) : Preserves Ω Ω (yaw θ) := by
  intro u v
  rw [canon_eq, halfTurnGen_yaw, dot_yaw hd, canon_eq]

lemma canon_imag_mul (a : Biv d) (u v : Spinor d) :
    Ω (mul (imag a) u) v = Ω (mul (imag a) v) u := by
  conv_rhs => rw [(isSymp_canon _).skew, canon_eq]
  rw [canon_eq, dot_mul_left hd]
  simp only [bar_imag hd, clm_neg, neg_apply, halfTurnGen_mul hd]

omit hd

lemma fderiv_I (w v : Spinor d) :
    fderiv ℝ I w v = dot w v / 2 := by
  have hi := Dx.id w v
  unfold I
  rw [((hi.bilinear dot hi).div_const 4).eq, dot_comm v w]
  ring

private lemma ham_eq {H : Spinor d → ℝ} {u : Spinor d}
    (h : ∀ v, fderiv ℝ H w v = Ω u v / 2) :
    ham (fun _ => Ω) H w = (2⁻¹ : ℝ) • u := by
  rw [ham, (isSymp_canon _).inverse_eq_iff]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [clm_smul, smul_apply, smul_eq_mul, h, div_eq_inv_mul]

lemma ham_I (w : Spinor d) : ham (fun _ => Ω) I w = (2⁻¹ : ℝ) • halfTurnGen w :=
  ham_eq (by intro v; rw [canon_halfTurnGen, fderiv_I])

include hd

lemma fderiv_inner_J (a : Biv d) (w v : Spinor d) :
    fderiv ℝ (fun u => ⟪a, J u⟫) w v = Ω (mul (imag a) w) v / 2 := by
  have hi := Dx.id w v
  simp only [inner_J hd, ← canon_eq]
  rw [(((hi.clm_comp (mul (imag a))).bilinear Ω hi).div_const 4).eq, canon_imag_mul hd a v w]
  ring

lemma inner_fderiv_J (a : Biv d) (w v : Spinor d) :
    ⟪a, fderiv ℝ J w v⟫ = Ω (mul (imag a) w) v / 2 := by
  rw [← fderiv_inner_J hd]
  exact ((Dx.fderiv (analyticAt_J hd w).differentiableAt v).clm_comp (innerSL ℝ a)).eq.symm

lemma ham_J (a : Biv d) (w : Spinor d) :
    ham (fun _ => Ω) (fun u => ⟪a, J u⟫) w = (2⁻¹ : ℝ) • mul (imag a) w :=
  ham_eq (fderiv_inner_J hd a w)

omit hd

open Real in
private lemma dx_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {u v : E} (hu : A u = v) (hv : A v = -u) (θ : ℝ) :
    Dx θ 1 (fun t => cos (t / 2) • u + sin (t / 2) • v)
      ((2⁻¹ : ℝ) • A (cos (θ / 2) • u + sin (θ / 2) • v)) := by
  have h := (Dx.id θ 1).div_const 2
  refine ((h.cos.smul_const u).add (h.sin.smul_const v)).congr ?_
  vector [hu, hv]

lemma hasDerivAt_yaw (w : Spinor d) (θ : ℝ) :
    HasDerivAt (fun t => yaw t w) (ham (fun _ => Ω) I (yaw θ w)) θ := by
  simp only [yaw_apply, ham_I]
  exact (dx_circle rfl (halfTurnGen_sq w) θ).hasDerivAt

include hd

lemma dx_rot {a : Biv d} (ha : ‖a‖ = 1) (θ : ℝ) :
    Dx θ 1 (rot a) ((2⁻¹ : ℝ) • mul (imag a) (rot a θ)) := by
  unfold rot
  exact dx_circle (Spinor.mul_one hd _) (by simp [imag_mul_self hd, ha]) θ

lemma hasDerivAt_rot_mul {a : Biv d} (ha : ‖a‖ = 1) (w : Spinor d) (θ : ℝ) :
    HasDerivAt (fun t => mul (rot a t) w)
      (ham (fun _ => Ω) (fun u => ⟪a, J u⟫) (mul (rot a θ) w)) θ := by
  rw [ham_J hd, ← Spinor.mul_assoc hd, ← mul_smul_left]
  exact ((dx_rot hd ha θ).clm_comp (mul.flip w)).hasDerivAt

/-! ### Primitive identity -/

lemma unspin_frame (w : Spinor d) :
    unspin w.frame = (2 * re w / dot w w) • im w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [frame_eq hd hw]
  simp

lemma labMC_frame (w u : Spinor d) :
    labMC w.frame u.frame = (2 * dot w u / (dot u u * dot w w)) • im (mul u (bar w)) := by
  simp only [labMC_apply, ← frame_bar hd, ← frame_mul hd, unspin_frame hd,
    re_mul_bar hd, dot_comm u w, dot_mul_self hd, dot_bar_self hd]

lemma labMC_fderiv_frame (hw : w ≠ 0) (v : Spinor d) :
    labMC w.frame (fderiv ℝ frame w v) = (2 / dot w w) • im (mul v (bar w)) := by
  let c (u : Spinor d) := 2 * dot w u / (dot u u * dot w w)
  have hn := (dot_self_pos hw).ne'
  have hc : AnalyticAt ℝ c w :=
    (analyticAt_const.fun_mul ((dot w).analyticAt w)).fun_div
      ((analyticAt_dot_self w).fun_mul analyticAt_const) (mul_ne_zero hn hn)
  have hi : Dx w v (fun u => im (mul u (bar w))) (im (mul v (bar w))) :=
    (Dx.clm _ _ (mul.flip (bar w))).clm_comp im
  have hf := Dx.fderiv (analyticAt_frame hd hw).differentiableAt v
  apply Eq.trans (hf.clm_comp (labMC w.frame)).eq.symm
  have hi' := (Dx.fderiv hc.differentiableAt v).smul hi
  refine (hi'.congr_of_eventuallyEq (.of_forall (labMC_frame hd w))).eq.trans ?_
  have cw : c w = 2 / dot w w := by unfold c; vector [hn]
  simp only [mul_bar_self hd, clm_smul, im_one hd, smul_zero, zero_add, cw]

lemma primitive_frame (hw : w ≠ 0) (v : Spinor d) :
    ⟪w.J, labMC w.frame (fderiv ℝ frame w v)⟫ = Ω v w / 2 := by
  rw [labMC_fderiv_frame hd hw, real_inner_smul_right, J, real_inner_smul_left,
    inner_pole_im hd, dot_comm _ v, canon_eq, I]
  vector [dot_self_pos hw]

lemma primitive_body (hw : w ≠ 0) (v : Spinor d) :
    ⟪w.I • north d, bodyMC w.frame (fderiv ℝ frame w v)⟫ = Ω v w / 2 := by
  have h := (isRot_frame hd hw).isOrth
  rw [← h.isOrth_wedgeMap.inner_map_map, clm_smul, wedgeMap_bodyMC h]
  exact primitive_frame hd hw v

end Spinor

end

end

end OAI.MathematicalPhysics.NewtonianGravity
