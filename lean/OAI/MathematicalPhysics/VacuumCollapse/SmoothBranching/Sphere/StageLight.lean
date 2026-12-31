module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Stage construction: Cartesian time

SB Xb2 using Za3.1. A criterion (`House`) for `Cyl.Base` from local temporal
conditions in chambers. Through the blend region, calculate positivity of
the Cartesian time derivative as a nonnegative combination of a chamber
time and a radial derivative (and the coefficients don't vanish together).
Then check orientation compatibility on overlap via the common temporal
radial covector.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl World
open Real (exp)

structure House (g : Fabric) : Prop where
  pos_axis : ∀ x, sp x = 0 → 0 < x 0 → Sliced (met g x)
  i : ∀ u, rad (sp u) ≤ 0.14 → Sliced (gi g u)
  e : ∀ u, 0.112 ≤ rad (sp u) → Sliced (ge g u)
  rad_i : ∀ u, rad (sp u) ∈ Icc 0.112 0.14 → (Cone.ofSlice (gi g u)).temporal (tx 0 (sp u))
  rad_e : ∀ u, rad (sp u) ∈ Icc 0.112 0.14 → (Cone.ofSlice (ge g u)).temporal (tx 0 (sp u))
  rear : ∀ u, rad (sp u) ∈ Icc 0.182 0.203 → (Cone.ofSlice (ge g u)).temporal (tx 0 (sp u))

variable {g : Fabric} {u : V 4} {c : Ch}

private theorem slice_of_rise (hs : Sliced (back c g u))
    (hr : Rising (Cone.ofSlice (back c g u)) u (fun z => place c z 0)) :
    Sliced (met g (place c u)) ∧ (ori c g u).temporal (Pi.single 0 1) := by
  let C := (Cone.ofSlice (back c g u)).pull (frame c u)⁻¹
  have hm : C.g = met g (place c u) := pull_pull_inv _ (frame_det c u)
  have hc : C.pull (frame c u) = Cone.ofSlice (back c g u) :=
    Cone.pull_inv_pull _ (frame_det c u)
  have hg : C.Good := (Cone.pull_good_iff.mp (hc.symm ▸ hs.good)).1
  have ht : C.temporal (Pi.single 0 1) := by
    rw [← C.pull_temporal (frame_det c u), hc]
    intro v hv hn
    rw [mulVec_transpose, ← dotProduct_mulVec, single_dotProduct, one_mul,
      frame, smul_mulVec, Pi.smul_apply, smul_eq_mul, jacmat_mulVec]
    apply mul_pos (Real.exp_pos _)
    have hq := hr v hv hn
    rw [fderiv_apply ((contDiff_place c).differentiable (by simp) _)] at hq
    exact hq
  rw [ori, ← hm, hg.slice_eq ht, hc]
  exact ⟨hg.sliced ht, hs.temporal⟩

private theorem mix_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a+b) (hx : 0 < x) (hy : 0 < y) : 0 < a*x + b*y := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_mul, zero_add]
    exact mul_pos (by rarith [h]) hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

private theorem rising_blend {t r : V 4 → ℝ} {C : Cone 4} {q : ℝ → ℝ}
    (ht : DifferentiableAt ℝ t u) (hr : DifferentiableAt ℝ r u)
    (ht' : Rising C u t) (hr' : Rising C u r)
    (σ : ℝ) {d : ℝ} (hd : HasDerivAt q d (r u))
    (ha : 0 ≤ σ * q (r u)) (hb : 0 ≤ d) (hs : 0 < σ * q (r u) + d) :
    Rising C u (fun v => exp (σ*t v) * q (r v)) := by
  have hf := ((ht.hasFDerivAt.const_mul σ).exp).mul
    (hd.hasFDerivAt.comp u hr.hasFDerivAt)
  intro v hv hn
  have hp := mul_pos (Real.exp_pos (σ*t u))
    (mix_pos ha hb hs (ht' v hv hn) (hr' v hv hn))
  change HasFDerivAt (fun v => exp (σ*t v) * q (r v)) _ u at hf
  rw [hf.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Function.comp_apply]
  rarith [hp]

private theorem db (r : ℝ) : HasDerivAt blend (deriv blend r) r :=
  (contDiff_blend.differentiable (by simp) r).hasDerivAt

private theorem qI_good (r : ℝ) (hr : r ≤ 0) :
    ∃ d, HasDerivAt qI d r ∧ 0 ≤ -1*qI r ∧ 0 ≤ d ∧ 0 < -1*qI r + d := by
  have h := monotone_blend hr; rw [blend_zero] at h
  have hb := blend_nonneg r
  have hd := monotone_blend.deriv_nonneg (x := r)
  have he := (Real.exp_pos r).le
  have hp := mul_nonneg hd he
  refine ⟨_, ((db r).mul (Real.hasDerivAt_exp r)).sub ((db r).const_sub _), ?_, ?_, ?_⟩
  · rw [qI]
    rarith [h, mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr hr)]
  · rarith [hd, hp, mul_nonneg hb he]
  · rw [qI]; rarith [hd, hp, h]

private theorem qD_good (r : ℝ) (hr : 0 ≤ r) :
    ∃ d, HasDerivAt qD d r ∧ 0 ≤ 1*qD r ∧ 0 ≤ d ∧ 0 < 1*qD r + d := by
  have h := monotone_blend hr; rw [blend_zero] at h
  have hb := sub_nonneg.mpr (blend_le_one r)
  have hd := monotone_blend.deriv_nonneg (x := r)
  have he := (Real.exp_pos (-r)).le
  have hp := mul_nonneg hd he
  have dn : HasDerivAt (fun v => exp (-v)) (-exp (-r)) r := by
    simpa only [Pi.neg_apply, mul_neg, mul_one] using (hasDerivAt_id' r).neg.exp

  refine ⟨_, (db r).sub (((db r).const_sub _).mul dn), ?_, ?_, ?_⟩
  · rw [qD]
    rarith [h, mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))]
  · rarith [hd, hp, mul_nonneg hb he]
  · rw [qD]; rarith [hd, hp, h]

private theorem dt : DifferentiableAt ℝ (fun u => u 0) u :=
  differentiableAt_apply _ _

private theorem dr : DifferentiableAt ℝ (fun u => radClock (sp u)) u :=
  (contDiff_radClock.comp contDiff_sp).differentiable (by simp) _

private theorem rising_r {C : Cone 4} (h : 1/32 < rad (sp u))
    (ht : C.temporal (tx 0 (sp u))) :
    Rising C u (fun u => radClock (sp u)) :=
  (rising_radClock h).mpr
    ((rising_rad (rad_pos_iff.mp (by rarith [h]))).mpr ht)

private theorem c_rad : ContinuousAt (fun u => rad (sp u)) u :=
  (continuous_rad.comp continuous_sp).continuousAt

private theorem bound_left : 0.12 ≤ radiusAt (-1/2) := by
  rw [radiusAt, rim]
  darith [Real.add_one_le_exp (-1/2/100)]

/-- Cartesian time is temporal on the left of the rim if chamber time is,
and, near the rim, the radial coordinate also is. -/
theorem light_i (h : rad (sp u) ≤ rim) (hs : Sliced (gi g u))
    (hr : 0.12 ≤ rad (sp u) → (Cone.ofSlice (gi g u)).temporal (tx 0 (sp u))) :
    Sliced (met g (ofI u)) ∧ (ori .i g u).temporal (Pi.single 0 1) := by
  apply slice_of_rise hs
  have ht := (rising_time (x := u)).mpr hs.temporal
  rcases lt_or_ge (rad (sp u)) (radiusAt (-1/2)) with hl | hm
  · have he : (fun v => place .i v 0) =ᶠ[𝓝 u] (fun t => -exp (-t)) ∘ fun v => v 0 := by
      filter_upwards [c_rad.eventually (ge_mem_nhds hl)] with v hv
      change ofI v 0 = -exp (-(v 0))
      rw [ofI_left hv, Pi.smul_apply, tx_zero, smul_eq_mul, mul_neg_one]
    rw [rising_congr he]
    have hd : HasDerivAt (fun t => -exp (-t)) (exp (-(u 0))) (u 0) := by
      simpa only [Pi.neg_apply, mul_neg, mul_one, neg_neg] using! (hasDerivAt_id' (u 0)).neg.exp.neg
    exact (rising_comp dt hd (Real.exp_pos _)).mpr ht

  · have hb := bound_left.trans hm
    have hp : 1/32 < rad (sp u) := by darith [hb]
    have hn := rad_pos_iff.mp (show 0 < rad (sp u) by rarith [hp])
    have hz : radClock (sp u) ≤ 0 := by rwa [radClock_eq hp.le, rI_le_iff hn, radiusAt_zero]
    obtain ⟨_, hd, ha, hb', hsum⟩ := qI_good _ hz
    have he : (fun v => place .i v 0) =
        (fun v => exp (-1*v 0) * qI (radClock (sp v))) := by
      funext v
      rw [place, ofI, Pi.smul_apply, tx_zero, smul_eq_mul, neg_one_mul]
    rw [he]
    exact rising_blend dt dr ht (rising_r hp (hr hb)) _ hd ha hb' hsum

/-- The analogous criterion on the right. -/
theorem light_e (h : rim ≤ rad (sp u)) (hs : Sliced (ge g u))
    (hr : rad (sp u) ≤ 0.13 → (Cone.ofSlice (ge g u)).temporal (tx 0 (sp u))) :
    Sliced (met g (ofE u)) ∧ (ori .e g u).temporal (Pi.single 0 1) := by
  apply slice_of_rise hs
  have ht := (rising_time (x := u)).mpr hs.temporal
  rcases lt_or_ge (radiusAt (1/2)) (rad (sp u)) with hl | hm
  · have he : (fun v => place .e v 0) =ᶠ[𝓝 u] exp ∘ fun v => v 0 :=
      (c_rad.eventually (le_mem_nhds hl)).mono fun _ hv => ofE_time hv
    rw [rising_congr he]
    exact (rising_comp dt (Real.hasDerivAt_exp _) (Real.exp_pos _)).mpr ht

  · have hb : rad (sp u) ≤ 0.13 := by darith [hm, radiusAt_half]
    have hp : 1/32 < rad (sp u) := lt_of_lt_of_le (by rw [rim]; norm_num) h
    have hn := rad_pos_iff.mp (show 0 < rad (sp u) by rarith [hp])
    have hz : 0 ≤ radClock (sp u) := by rwa [radClock_eq hp.le, le_rI_iff hn, radiusAt_zero]
    obtain ⟨_, hd, ha, hb', hsum⟩ := qD_good _ hz
    have he : (fun v => place .e v 0) =
        (fun v => exp (1*v 0) * qD (radClock (sp v))) := by
      funext v
      rw [place, ofE, ofI, Pi.smul_apply, tx_zero, smul_eq_mul, one_mul, switch_time, sp_switch,
        qI_eq, ← mul_assoc, ← Real.exp_add, neg_sub, sub_add_cancel]
    rw [he]
    exact rising_blend dt dr ht (rising_r hp (hr hb)) _ hd ha hb' hsum

private theorem orient_switch {c' : Ch} (ho : Over c c' switch u)
    (h : Good g) (hu : 1/32 < rad (sp u)) (hs : Sliced (back c g u))
    (hr : (Cone.ofSlice (back c g u)).temporal (tx 0 (sp u)))
    (hr' : (Cone.ofSlice (back c' g (switch u))).temporal (tx 0 (sp (switch u))))
    (ht' : (ori c' g (switch u)).temporal (Pi.single 0 1)) :
    (ori c g u).temporal (Pi.single 0 1) := by
  have hq : (ori c g u).temporal (tx 0 (sp u)) := by
    have hn := rad_pos_iff.mp (show 0 < rad (sp u) by rarith [hu])
    rw [← rising_rad hn, ← rising_radClock hu]
    have he : (fun u : V 4 => radClock (sp u)) = (fun u => radClock (sp u)) ∘ switch :=
      funext fun v => (congrArg radClock (sp_switch v)).symm
    rw [he, ho.rising dr, ← (h.cone c' (switch u)).slice_eq ht']
    exact rising_r (by rwa [sp_switch]) hr'
  have e : ori c g u = Cone.ofSlice (back c g u) :=
    ((h.cone c u).ofTemporal_eq hq).symm.trans (hs.good.ofTemporal_eq hr)
  rw [e]
  exact hs.temporal

private theorem rim_low : 0.112 ≤ rim := by rw [rim]; norm_num

private theorem rim_hi : rim ≤ 0.14 := by rw [rim]; norm_num

namespace House
variable (h : House g)
include h

private theorem left (hu : rad (sp u) ≤ rim) :
    Sliced (met g (ofI u)) ∧ (ori .i g u).temporal (Pi.single 0 1) :=
  have hi := hu.trans rim_hi
  light_i hu (h.i u hi) fun hl => h.rad_i u ⟨by darith [hl], hi⟩

private theorem right (hu : rim ≤ rad (sp u)) :
    Sliced (met g (ofE u)) ∧ (ori .e g u).temporal (Pi.single 0 1) :=
  have hl := rim_low.trans hu
  light_e hu (h.e u hl) fun hi => h.rad_e u ⟨hl, by darith [hi]⟩

private theorem ofI_slice (u : V 4) : Sliced (met g (ofI u)) := by
  rcases le_total (rad (sp u)) rim with hl | hr
  · exact (h.left hl).1
  · change Sliced (met g (place .i u))
    rw [(over_ie u).eq]
    exact (h.right (by rwa [sp_switch])).1

private theorem good : Good g := by
  intro x hx
  by_cases hd : x ∈ domI
  · rw [← ofI_toI hd]
    exact h.ofI_slice _
  change ¬ (sp x ≠ 0 ∨ x 0 < 0) at hd
  push Not at hd
  refine h.pos_axis x hd.1 (lt_of_le_of_ne hd.2 fun he => hx ?_)
  change x = 0
  rw [← tx_sp x, hd.1, ← he, tx_zero_zero]

/-- Criterion via local temporal conditions in chambers. -/
theorem base : Base g where
  good := h.good
  tau u hu := by
    rcases le_total (rad (sp u)) rim with hl | hr
    · exact (h.left hl).2
    · have hm : rad (sp u) ∈ Icc 0.112 0.14 := ⟨rim_low.trans hr, hu⟩
      exact orient_switch (over_ie u) h.good (by darith [hm.1]) (h.i u hu)
        (h.rad_i u hm) (h.rad_e _ (by rwa [sp_switch])) (h.right (by rwa [sp_switch])).2
  t u hu := by
    rcases le_total rim (rad (sp u)) with hr | hl
    · exact (h.right hr).2
    · exact orient_switch (over_ei u) h.good (by darith [hu.1]) (h.e u hu.1)
        (h.rad_e u hu) (h.rad_i _ (by rwa [sp_switch])) (h.left (by rwa [sp_switch])).2
  rear u hu := by
    have hr := rim_hi.trans (le_trans (by norm_num) hu.1)
    rw [← (h.good.cone .e u).slice_eq (h.right hr).2]
    exact h.rear u hu

end House

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
