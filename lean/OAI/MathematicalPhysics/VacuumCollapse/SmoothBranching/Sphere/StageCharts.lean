module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Stage coordinates

Chart overlap and symmetries. The panel conditions in `Stage.Valid` also
give metric properties in the chambers; radial levels of positive q are
spacelike.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl
open Real (exp log)

namespace Panel

variable {P : Panel} {t : ℝ × ℝ} {g : SO} {c : Ch} {G : Fabric}
variable (hp : P.RegularAt 1 t g)

theorem InjectiveOn.place {D} (h : P.InjectiveOn D) (c : Ch) :
    (P.post (Cyl.place c)).InjectiveOn D := by
  intro t u g k ht hu he
  apply h ht hu
  rw [← coords_place c (P.atFrame t g), ← coords_place c (P.atFrame u k),
    show Cyl.place c (P.atFrame t g) = _ from he]
  rfl

namespace RegularAt

include hp

theorem frame_place (c : Ch) :
    (P.post (place c)).frame t g = jacmat (place c) (P.atFrame t g) * P.frame t g :=
  post_frame hp.map.differentiableAt_one ((contDiff_place c).differentiable (by simp) _)

theorem read_place (c : Ch) (G : Fabric) :
    (P.post (place c)).read (met G) t g =
      exp (2 * scaleLog c (P.atFrame t g)) • P.read (back c G) t g := by
  rw [post_read hp.map.differentiableAt_one ((contDiff_place c).differentiable (by simp) _),
    read, ← exp_back, smul_pull]
  rfl

theorem frameEq_chamber {q a b : ℝ}
    (h : FrameEq (met G ((P.post (place c)).atFrame t g)) ((P.post (place c)).frame t g) q a)
    (he : exp (2 * scaleLog c (P.atFrame t g)) * b = a) :
    FrameEq (back c G (P.atFrame t g)) (P.frame t g) q b := by
  subst a
  let r := exp (2 * scaleLog c (P.atFrame t g))
  have hr : 0 < r := Real.exp_pos _
  refine ⟨pos_of_mul_pos_right h.pos hr.le, ?_⟩
  have eq : (P.post (place c)).read (met G) t g = (r*b) • baseMat q := h.eqn
  rw [hp.read_place, ← smul_smul] at eq
  change r • _ = _ at eq
  have ee := congrArg (r⁻¹ • ·) eq
  rw [inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne'] at ee
  exact ee

end RegularAt

def Similar (P : Panel) : Prop :=
  ∀ t : ℝ × ℝ, ∀ a : ℝ, ∀ g, P.atFrame (t.1+a,t.2) g = exp (-a) • P.atFrame t g

theorem Similar.frame (h : P.Similar) (hp : P.RegularAt 1 t g) (a : ℝ) :
    P.frame (t.1+a,t.2) g = exp (-a) • P.frame t g := by
  have sh (u : ℝ × ℝ) : u + (a,0) = (u.1+a,u.2) := Prod.ext rfl (add_zero _)
  have e := frame_transform (Q := P) (R := 1) (v := (a,0)) (M := exp (-a) • 1) hp
    (Eventually.of_forall fun u g => by rw [sh,one_mul,h,smul_mulVec,one_mulVec])
  rwa [sh,one_mul,smul_mul_assoc,Matrix.one_mul] at e

end Panel

theorem Portal.atFrame_shift (p : Portal) (t : ℝ × ℝ) (a : ℝ) (g : SO) :
    p.panel.atFrame (t.1+a,t.2) g = p.panel.atFrame t g + tx (p.σ*a) 0 := by
  simp only [Panel.atFrame, panel_point, ← tx_add, add_zero, ← mul_add, add_right_comm t.1 a]

theorem Portal.similar (p : Portal) (c : Ch) (he : c.sgn * p.σ = -1) :
    (p.panel.post (place c)).Similar := by
  intro t a g
  rw [Panel.post_atFrame, Panel.post_atFrame, p.atFrame_shift, place_shift,
    ← _root_.mul_assoc, he, neg_one_mul]

open World

namespace SO

variable (g : SO)

private theorem mulVec_ne {x : V 3} (hx : x ≠ 0) : g.1 *ᵥ x ≠ 0 := by
  rwa [← rad_pos_iff, rad_mulVec, rad_pos_iff]

theorem ofI_spin (u : V 4) :
    ofI (spin g *ᵥ u) = spin g *ᵥ ofI u := by
  rw [← tx_sp u, spin_mulVec_tx]
  by_cases h : sp u = 0
  · rw [h,mulVec_zero,ofI_axis,spin_mulVec_tx,mulVec_zero]
  rw [ofI_tx _ h, ofI_tx _ (mulVec_ne g h), mulVec_smul, spin_mulVec_tx, rI, rad_mulVec]
  rfl

theorem ofD_spin (u : V 4) :
    ofD (spin g *ᵥ u) = spin g *ᵥ ofD u := by
  rw [← tx_sp u, spin_mulVec_tx]
  by_cases h : sp u = 0
  · rw [h,mulVec_zero,ofD_axis,spin_mulVec_tx,mulVec_zero]
  rw [ofD_tx _ h, ofD_tx _ (mulVec_ne g h), mulVec_smul, spin_mulVec_tx, rD, rI, rad_mulVec]
  rfl

theorem switch_spin {u : V 4} (h : 1/32 ≤ rad (sp u)) :
    switch (spin g *ᵥ u) = spin g *ᵥ switch u := by
  rw [← tx_sp u, spin_mulVec_tx, switch_tx, switch_tx, radClock_eq h,
    radClock_eq (by rwa [rad_mulVec]), spin_mulVec_tx, rI, rad_mulVec]
  rfl

theorem ofE_spin {u : V 4} (h : 1/32 ≤ rad (sp u)) :
    ofE (spin g *ᵥ u) = spin g *ᵥ ofE u := by
  rw [ofE, ofE, switch_spin _ h, ofI_spin]

end SO

/-! ## Disk coordinate -/

variable {r : ℝ} {k : ℕ∞ω}

theorem diskSize_pos (hr : 0 < r) : 0 < diskSize r := mul_pos (Real.exp_pos _) hr

theorem annSize_pos (hr : 0 < r) : 0 < annSize r := mul_pos (Real.exp_pos _) hr

theorem diskSize_cd (hr : 0 < r) : ContDiffAt ℝ k diskSize r :=
  (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).log
    (mul_pos (by norm_num) hr).ne')).neg.exp.mul contDiffAt_id

theorem annSize_cd (hr : 0 < r) : ContDiffAt ℝ k annSize r :=
  ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).log
    (mul_pos (by norm_num) hr).ne')).neg.div_const _).exp.mul contDiffAt_id

private theorem log_shift (hr : 0 < r) (t : ℝ) :
    log (8 * (exp t * r)) = t + log (8*r) := by
  rw [mul_left_comm, Real.log_mul (Real.exp_pos _).ne'
    (mul_pos (by norm_num) hr).ne', Real.log_exp]

theorem ann_disk (hr : 0 < r) : annSize (diskSize r) = r := by
  rw [annSize,diskSize,log_shift hr,← _root_.mul_assoc,← Real.exp_add]
  convert one_mul r using 2
  rw [Real.exp_eq_one_iff]; rarith

theorem disk_ann (hr : 0 < r) : diskSize (annSize r) = r := by
  rw [diskSize,annSize,log_shift hr,← _root_.mul_assoc,← Real.exp_add]
  convert one_mul r using 2
  rw [Real.exp_eq_one_iff]; rarith

namespace Stage
open scoped DecArith

variable {S : Stage} {n : ℕ} {t : ℝ × ℝ} {y x : ℝ}

theorem Dry.sound_d (H : S.Dry) : S.d.Sound where
  sign := H.sound_e.sign
  pos x := diskSize_pos (H.sound_e.pos x)
  height_radius x := by
    rw [d_height,d_radius,ann_disk (H.sound_e.pos x),H.sound_e.height_radius]
  radius_height hr := by
    rw [d_height,d_radius,H.sound_e.radius_height (annSize_pos hr),disk_ann hr]

theorem SetUp.good_d (H : S.SetUp n) (hx : x < S.Y - S.c) :
    S.d.GoodAt (n+2 : ℕ) x where
  toSound := H.sound_d
  lag := (H.good_e hx).lag
  radius := cdComp (g := diskSize) (H.good_e hx).radius (diskSize_cd (H.sound_e.pos x))
  height := cdComp (g := S.e.height) (annSize_cd (H.sound_d.pos x)) (by
    rw [d_radius,ann_disk (H.sound_e.pos x)]
    exact (H.good_e hx).height)

theorem SetUp.regular_d (H : S.SetUp n) (hx : t.2 < S.Y - S.c) (g : SO) :
    S.d.panel.RegularAt (n+2 : ℕ) t g :=
  (H.good_d hx).regular (one_le n) _

section

variable (S)

theorem atFrameI (t) (g : SO) :
    S.I.atFrame t g = ofI (S.i.panel.atFrame t g) := rfl

theorem atFrameE (t) (g : SO) :
    S.E.atFrame t g = ofE (S.e.panel.atFrame t g) := rfl

theorem atFrameI_ne (t) (g : SO) : S.I.atFrame t g ≠ 0 := ofI_ne _

theorem atFrameE_ne (t) (g : SO) : S.E.atFrame t g ≠ 0 := ofE_ne _

theorem radialI : S.I.IsRadial := S.i.radial.post SO.ofI_spin

theorem similarI : S.I.Similar := S.i.similar .i (mul_one _)
theorem similarE : S.E.Similar := S.e.similar .e (one_mul _)

theorem scaleLog_i (t) (g : SO) :
    scaleLog .i (S.i.panel.atFrame t g) = -(t.1 + S.lagI t.2) := by
  rw [scaleLog, Ch.sgn, Portal.atFrame_zero, i_σ, i_lag]
  rarith

theorem bI_eq (t : ℝ × ℝ) :
    exp (2 * -(t.1 + S.lagI t.2)) * S.bI t.2 = S.aI t := by
  rw [bI,two_mul,Real.exp_add,← sq,← mul_pow,← mul_div_assoc,← Real.exp_add,
    show -(t.1 + S.lagI t.2) + S.lagI t.2 = -t.1 by rarith]
  rfl

theorem scaleLog_e (t) (g : SO) :
    scaleLog .e (S.e.panel.atFrame t g) = -(t.1 + S.lagE t.2) := by
  rw [scaleLog, Ch.sgn, Portal.atFrame_zero, e_σ, e_lag]
  rarith

theorem bE_eq (t : ℝ × ℝ) :
    exp (2 * -(t.1 + S.lagE t.2)) * S.bE t.2 = S.aE t := by
  rw [bE,two_mul,Real.exp_add,← sq,← mul_pow,← mul_div_assoc,← Real.exp_add,
    show -(t.1 + S.lagE t.2) + S.lagE t.2 = -t.1 by rarith]
  rfl

theorem scaleLog_d (t) (g : SO) :
    scaleLog .d (S.d.panel.atFrame t g) = -(t.1 + S.lagE t.2) :=
  S.scaleLog_e t g

end

namespace Dry

variable (H : S.Dry)
include H

theorem radialE (hx : t.2 < S.Y - S.c) (R g : SO) :
    S.E.atFrame t (R*g) = SO.spin R *ᵥ S.E.atFrame t g := by
  rw [atFrameE,atFrameE,S.e.radial R]
  exact SO.ofE_spin _ (by rw [H.sound_e.rad_atFrame]; darith [H.e_zone.mp hx])

theorem injI (D) : S.I.InjectiveOn D := (H.sound_i.injective D).place .i

theorem latI_le (hr : radiusAt (1/2) ≤ r) (t : ℝ × ℝ) (g : SO) :
    lat (S.I.atFrame t g) ≤ cut r ↔ S.radius t.2 ≤ r := by
  rw [atFrameI, lat_ofI_le hr, H.sound_i.rad_atFrame]
  rfl

theorem injE (D) : S.E.InjectiveOn D := (H.sound_e.injective D).place .e

theorem latE_le (hr : radiusAt (1/2) ≤ r) (t : ℝ × ℝ) (g : SO) :
    lat (S.E.atFrame t g) ≤ cut r ↔ S.e.radius t.2 ≤ r := by
  rw [atFrameE, lat_ofE_le hr, H.sound_e.rad_atFrame]

theorem atFrameD (hx : t.2 < S.Y - S.c) (g : SO) :
    S.E.atFrame t g = ofD (S.d.panel.atFrame t g) := by
  have hr : rad (S.e.radius t.2 • SO.ang g) = S.e.radius t.2 :=
    H.sound_e.rad_atFrame t g
  rw [atFrameE,Panel.atFrame,Panel.atFrame,Portal.panel_point,Portal.panel_point,
    ofE_tx _ (by rw [hr]; darith [H.e_zone.mp hx]),toDisk,rI,hr,smul_smul]
  rfl

theorem switch_match (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (g : SO) :
    switch (S.e.panel.atFrame (t.1 - S.shot.w t.2, S.Y - t.2) g) = S.i.panel.atFrame t g := by
  have hr : rad (S.radius t.2 • SO.ang g) = S.radius t.2 :=
    H.sound_i.rad_atFrame t g
  have hr' : 1/32 ≤ rad (S.radius t.2 • SO.ang g) := by
    darith [hr,H.radius_c,H.radius_mono hl]
  simp only [Panel.atFrame,Portal.panel_point,e_radius,sub_sub_cancel,e_σ,e_lag,
    i_σ,i_lag,i_radius,switch_tx,radClock_eq hr',rI,hr]
  congr 1
  rarith [H.lag_match hl hu]

theorem atFrame_match (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (g : SO) :
    S.I.atFrame t g = S.E.atFrame (t.1 - S.shot.w t.2, S.Y - t.2) g := by
  rw [atFrameI,atFrameE,ofE,H.switch_match hl hu]

end Dry

private theorem near_x {d : ℝ} (h : t.2 < d) :
    ∀ᶠ v in 𝓝 t, v.2 < d := continuousAt_snd.eventually (gt_mem_nhds h)

namespace SetUp

variable (H : S.SetUp n)
include H

theorem regI (hy : t.2 < S.Y - S.h) (g : SO) : S.I.RegularAt 1 t g :=
  (H.regularI hy g).of_le (one_le n)

theorem regE (hx : t.2 < S.Y - S.c) (g : SO) : S.E.RegularAt 1 t g :=
  (H.regularE hx g).of_le (one_le n)

theorem ok_i (hy : y < S.Y - S.h) : S.i.GoodAt 1 y :=
  (H.good_i hy).of_le (one_le n)

theorem reg_i (hy : t.2 < S.Y - S.h) (g : SO) :
    S.i.panel.RegularAt 1 t g :=
  (H.regular_i hy g).of_le (one_le n)

theorem ok_e (hx : x < S.Y - S.c) : S.e.GoodAt 1 x :=
  (H.good_e hx).of_le (one_le n)

theorem reg_e (hx : t.2 < S.Y - S.c) (g : SO) :
    S.e.panel.RegularAt 1 t g :=
  (H.regular_e hx g).of_le (one_le n)

theorem ok_d (hx : x < S.Y - S.c) : S.d.GoodAt 1 x :=
  (H.good_d hx).of_le (one_le n)

theorem reg_d (hx : t.2 < S.Y - S.c) (g : SO) :
    S.d.panel.RegularAt 1 t g :=
  (H.regular_d hx g).of_le (one_le n)

theorem frameE_post_d (hx : t.2 < S.Y - S.c) (g : SO) :
    S.E.frame t g = (S.d.panel.post ofD).frame t g :=
  Panel.frame_congr ((near_x hx).mono fun _ hx => H.atFrameD hx)

theorem frameI (hy : t.2 < S.Y - S.h) (g : SO) :
    S.I.frame t g = jacmat ofI (S.i.panel.atFrame t g) * S.i.panel.frame t g :=
  (H.reg_i hy g).frame_place .i

theorem readI (hy : t.2 < S.Y - S.h) (g : SO) (G : Fabric) :
    S.I.read (met G) t g = exp (2 * -(t.1 + S.lagI t.2)) • S.i.panel.read (gi G) t g := by
  rw [← S.scaleLog_i t g]
  exact (H.reg_i hy g).read_place .i G

theorem frameI_shift (hy : t.2 < S.Y - S.h) (g : SO) (a : ℝ) :
    S.I.frame (t.1+a,t.2) g = exp (-a) • S.I.frame t g :=
  S.similarI.frame (H.regI hy g) _

theorem frameE (hx : t.2 < S.Y - S.c) (g : SO) :
    S.E.frame t g = jacmat ofE (S.e.panel.atFrame t g) * S.e.panel.frame t g :=
  (H.reg_e hx g).frame_place .e

theorem readE (hx : t.2 < S.Y - S.c) (g : SO) (G : Fabric) :
    S.E.read (met G) t g = exp (2 * -(t.1 + S.lagE t.2)) • S.e.panel.read (ge G) t g := by
  rw [← S.scaleLog_e t g]
  exact (H.reg_e hx g).read_place .e G

theorem frameE_shift (hx : t.2 < S.Y - S.c) (g : SO) (a : ℝ) :
    S.E.frame (t.1+a,t.2) g = exp (-a) • S.E.frame t g :=
  S.similarE.frame (H.regE hx g) _

theorem spinI (hy : t.2 < S.Y - S.h) (R g : SO) :
    S.I.frame t (R*g) = SO.spin R * S.I.frame t g :=
  S.radialI.frame (H.regI hy g) _

theorem spinE (hx : t.2 < S.Y - S.c) (R g : SO) :
    S.E.frame t (R*g) = SO.spin R * S.E.frame t g := by
  have h := Panel.frame_transform (Q := S.E) (R := R) (v := 0) (M := SO.spin R)
    (H.regE hx g) ((near_x hx).mono fun _ h g => by rw [add_zero]; exact H.radialE h R g)
  rwa [add_zero] at h

theorem frameD (hx : t.2 < S.Y - S.c) (g : SO) :
    S.E.frame t g = jacmat ofD (S.d.panel.atFrame t g) * S.d.panel.frame t g := by
  rw [H.frameE_post_d hx]
  exact (H.reg_d hx g).frame_place .d

theorem frame_match (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (g : SO) :
    S.I.frame t g = S.E.frame (t.1 - S.shot.w t.2, S.Y - t.2) g * swapFrame (S.qI t.2) := by
  refine Panel.frame_swap (H.regI hu g) (H.regE (sub_lt_sub_left hl _) g)
    ?_ rfl (H.double.matching _ hl hu).dw
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hl),near_x hu] with t hl hu
  exact H.atFrame_match hl hu

theorem dradius_pos (hy : y < S.Y - S.h) : 0 < deriv S.radius y :=
  H.radius_mono.monotone.deriv_nonneg.lt_of_ne (right_ne_zero_of_mul_eq_one
    (H.ok_i hy).deriv_mul).symm

theorem dradius_e_neg (hx : x < S.Y - S.c) : deriv S.e.radius x < 0 :=
  H.radius_e_anti.antitone.deriv_nonpos.lt_of_ne (right_ne_zero_of_mul_eq_one
    (H.ok_e hx).deriv_mul)

end SetUp

namespace Dry

variable (H : S.Dry)
include H

theorem tv_i (hr : S.radius y ≤ 0.141) : y < S.Y - S.h :=
  H.i_zone (by darith [hr])

theorem tv_e (hr : 0.111 ≤ S.e.radius x) : x < S.Y - S.c :=
  H.e_zone.mpr (by darith [hr])

end Dry

namespace Valid

variable (H : S.Valid n)
include H

theorem eq_i (hy : t.2 < S.Y - S.h) (g : SO) :
    FrameEq (gi S.g (S.i.panel.atFrame t g)) (S.i.panel.frame t g) (S.qI t.2) (S.bI t.2) :=
  (H.reg_i hy g).frameEq_chamber (H.viewI hy g).toFrameEq
    (by rw [scaleLog_i, bI_eq])

theorem eq_e (hx : t.2 < S.Y - S.c) (g : SO) :
    FrameEq (ge S.g (S.e.panel.atFrame t g)) (S.e.panel.frame t g) (S.qE t.2)
      (S.bE t.2 * frost (S.E.atFrame t g)) :=
  (H.reg_e hx g).frameEq_chamber (H.viewE hx g).toFrameEq
    (by rw [scaleLog_e, ← _root_.mul_assoc, bE_eq])

theorem eq_d (hx : t.2 < S.Y - S.c) (g : SO) :
    FrameEq (gd S.g (S.d.panel.atFrame t g)) (S.d.panel.frame t g) (S.qE t.2)
      (S.bE t.2 * frost (S.E.atFrame t g)) := by
  rw [H.atFrameD hx]
  have h := (H.viewE hx g).toFrameEq
  rw [H.atFrameD hx,H.frameE_post_d hx] at h
  exact (H.reg_d hx g).frameEq_chamber h (by rw [scaleLog_d,← _root_.mul_assoc,bE_eq])

theorem view_i (hr : S.radius t.2 ≤ 0.141) (g : SO) :
    View (gi S.g (S.i.panel.atFrame t g)) (S.i.panel.frame t g) (S.qI t.2) (S.bI t.2) 1 :=
  (H.ok_i (H.tv_i hr)).view (H.eq_i (H.tv_i hr) g)
    (H.lagI_deriv hr).1 (H.lagI_deriv hr).2

theorem view_e (hr : 0.111 ≤ S.e.radius t.2) (g : SO) :
    View (ge S.g (S.e.panel.atFrame t g)) (S.e.panel.frame t g) (S.qE t.2)
      (S.bE t.2 * frost (S.E.atFrame t g)) (-1) :=
  (H.ok_e (H.tv_e hr)).view (H.eq_e (H.tv_e hr) g)
    (H.lagE_deriv hr).1 (H.lagE_deriv hr).2

theorem view_d (hr : 0.111 ≤ S.e.radius t.2) (g : SO) :
    View (gd S.g (S.d.panel.atFrame t g)) (S.d.panel.frame t g) (S.qE t.2)
      (S.bE t.2 * frost (S.E.atFrame t g)) (-1) :=
  (H.ok_d (H.tv_e hr)).view (H.eq_d (H.tv_e hr) g)
    (H.lagE_deriv hr).1 (H.lagE_deriv hr).2

theorem no_frostE (hr : S.e.radius t.2 ≤ 0.3) (g : SO) :
    frost (S.E.atFrame t g) = 1 := by
  rw [atFrameE,ofE]
  exact H.no_frost (by rwa [sp_switch,H.sound_e.rad_atFrame])

theorem viewE' (hx : t.2 < S.Y - S.c) (hr : S.e.radius t.2 ≤ 0.3) (g : SO) :
    View (met S.g (S.E.atFrame t g)) (S.E.frame t g) (S.qE t.2) (S.aE t) (-1) := by
  have h := H.viewE hx g
  rwa [H.no_frostE hr,mul_one] at h

theorem view_e' (hr : S.e.radius t.2 ∈ Icc 0.111 0.3) (g : SO) :
    View (ge S.g (S.e.panel.atFrame t g)) (S.e.panel.frame t g) (S.qE t.2) (S.bE t.2) (-1) := by
  have h := H.view_e hr.1 g
  rwa [H.no_frostE hr.2,mul_one] at h

variable {u : V 4}

theorem temporal_i (hr : rad (sp u) ∈ Ioc 0.1 0.141) :
    (Cone.ofSlice (gi S.g u)).temporal (tx 0 (sp u)) := by
  obtain ⟨t,g,rfl⟩ : ∃ t g, S.i.panel.atFrame t g = u :=
    ⟨_,H.sound_i.exists_atFrame (rad_pos_iff.mp (by darith [hr.1]))⟩
  rw [H.sound_i.rad_atFrame] at hr
  have hy := H.tv_i hr.2
  rw [Portal.sp_atFrame]
  exact (H.ok_i hy).radial_temporal (H.view_i hr.2 g) (H.qI_pos hr.1 hy)
    (mul_pos (mul_pos zero_lt_one (H.dradius_pos hy)) (H.radius_pos _))

theorem temporal_e (hr : 0.111 ≤ rad (sp u)) (hq : 0 < S.qE (S.e.y u)) :
    (Cone.ofSlice (ge S.g u)).temporal (tx 0 (sp u)) := by
  obtain ⟨t,g,rfl⟩ : ∃ t g, S.e.panel.atFrame t g = u :=
    ⟨_,H.sound_e.exists_atFrame (rad_pos_iff.mp (by darith [hr]))⟩
  rw [H.sound_e.rad_atFrame] at hr
  rw [H.sound_e.y_atFrame] at hq
  have hx := H.tv_e hr
  rw [Portal.sp_atFrame]
  exact (H.ok_e hx).radial_temporal (H.view_e hr g) hq
    (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos zero_lt_one) (H.dradius_e_neg hx))
      (H.sound_e.pos _))

theorem temporal_e_rear (hr : rad (sp u) ∈ Icc 0.182 0.211) :
    (Cone.ofSlice (ge S.g u)).temporal (tx 0 (sp u)) := by
  refine H.temporal_e (by darith [hr.1]) (H.qE_rear ?_)
  rwa [H.sound_e.radius_y (rad_pos_iff.mp (by darith [hr.1]))]

theorem temporal_e_double (hm : S.m = 0)
    (hr : rad (sp u) ∈ Icc 0.111 0.211) (hne : rad (sp u) ≠ 0.17) :
    (Cone.ofSlice (ge S.g u)).temporal (tx 0 (sp u)) := by
  have he := H.sound_e.radius_y (z := u) (rad_pos_iff.mp (by darith [hr.1]))
  rw [← he] at hne
  have hy : S.e.y u ≠ 0 := fun e => hne (e ▸ H.radius_zero)
  apply H.temporal_e hr.1
  rw [← he] at hr
  exact H.qE_pos_double hm (by darith [H.true_zone hr.2,H.b_lt]) (H.tv_e hr.1) hy

end Valid

/-! ## Launch position -/

def labRad (S : Stage) (s : ℝ) : ℝ := exp (-(s + S.lagI S.mid)) * 0.125

def labTime (S : Stage) (r : ℝ) : ℝ := -log (8*r) - S.lagI S.mid

section

variable (S) (s : ℝ) (g : SO)

theorem labRad_pos : 0 < S.labRad s := mul_pos (Real.exp_pos _) (by norm_num)

theorem labTime_rad : S.labTime (S.labRad s) = s := by
  rw [labTime,labRad,mul_left_comm,show (8:ℝ)*0.125=1 by norm_num,mul_one,Real.log_exp]
  rarith

theorem labRad_time (hr : 0 < r) : S.labRad (S.labTime r) = r := by
  rw [labRad,labTime,sub_add_cancel,neg_neg,Real.exp_log (mul_pos (by norm_num) hr)]
  darith

theorem labX_ne : S.labX s g ≠ 0 := S.atFrameI_ne _ _

theorem labX_shift (a : ℝ) : S.labX (s+a) g = exp (-a) • S.labX s g :=
  S.similarI (s,S.mid) _ _

theorem labX_spin (R : SO) : S.labX s (R*g) = SO.spin R *ᵥ S.labX s g :=
  S.radialI _ _ _

end

namespace Dry

variable (H : S.Dry) (s : ℝ) (g : SO)
include H

theorem labX_zero : S.labX s g 0 = 0 := by
  have h : radClock (sp (S.i.panel.atFrame (s,S.mid) g)) = 0 := by
    rw [radClock_eq_zero,H.sound_i.rad_atFrame,i_radius,H.radius_mid]
    norm_num [rim]
  rw [labX,atFrameI,ofI,Pi.smul_apply,tx_zero,h,Cyl.qI,blend_zero,Real.exp_zero]
  norm_num

theorem tx_labX : tx 0 (sp (S.labX s g)) = S.labX s g :=
  (H.labX_zero s g) ▸ tx_sp _

theorem sp_labX : sp (S.labX s g) = S.labRad s • SO.ang g := by
  rw [labX,atFrameI,sp_ofI,Portal.atFrame_zero,Portal.sp_atFrame,i_σ,i_radius,
    H.radius_mid,one_mul,smul_smul]
  rfl

theorem rad_sp_labX : rad (sp (S.labX s g)) = S.labRad s := by
  rw [H.sp_labX,rad_smul,abs_of_pos (S.labRad_pos _),SO.rad_ang,mul_one]

theorem dir_sp_labX : dir (sp (S.labX s g)) = SO.ang g := by
  rw [H.sp_labX,dir_smul (S.labRad_pos _),dir_eq (SO.rad_ang _)]

theorem sp_labX_ne : sp (S.labX s g) ≠ 0 := by
  rw [← rad_pos_iff,H.rad_sp_labX]
  exact S.labRad_pos _

theorem labX_eq {z : V 3} (hz : z ≠ 0) (hang : SO.ang g = dir z) :
    S.labX (S.labTime (rad z)) g = tx 0 z := by
  rw [← H.tx_labX,H.sp_labX,S.labRad_time (rad_pos_iff.mpr hz),hang,rad_smul_dir]

theorem exists_labX {z : V 3} (hz : z ≠ 0) : ∃ s g, S.labX s g = tx 0 z := by
  obtain ⟨g,hg⟩ := SO.exists_ang (rad_dir hz)
  exact ⟨_,_,H.labX_eq _ hz hg⟩

end Dry

namespace SetUp

variable (H : S.SetUp n) (s : ℝ) (g : SO) (e : ℝ)
include H

theorem labP_shift (a : ℝ) : S.labP (s+a) g e = exp a • S.labP s g e := by
  rw [labP,H.frameI_shift (t := (s,S.mid)) H.mid_hi,momentum_scale,Real.exp_neg,inv_inv,labP]

theorem lab_shift (a : ℝ) :
    S.lab (s+a) g e = (exp (-a) • (S.lab s g e).1, (S.lab s g e).2) := by
  rw [lab,S.labX_shift,H.labP_shift,sp_smul,dir_smul (Real.exp_pos _)]
  rfl

theorem labP_spin (R : SO) : S.labP s (R*g) e = R.1 *ᵥ S.labP s g e := by
  rw [labP,H.spinI H.mid_hi,momentum_spin,labP]

theorem lab_spin (R : SO) :
    S.lab s (R*g) e = (R.1 *ᵥ (S.lab s g e).1, R.1 *ᵥ (S.lab s g e).2) := by
  rw [lab,S.labX_spin,H.labP_spin,SO.spin_mulVec,sp_tx,dir,SO.rad_mulVec,← mulVec_smul]
  rfl

end SetUp

end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
