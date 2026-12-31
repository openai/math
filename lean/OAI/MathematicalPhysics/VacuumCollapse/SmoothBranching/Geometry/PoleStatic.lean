module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Static rays

A null Killing line whose momentum force is proportional to momentum
has an exact exponential contact multiplier, given by the surface gravity.
On any static sheet, this applies at zeros of the wind. The step map is the
flow of the wind; an eigendirection at a zero propagates explicitly.

We also build a static sheet at a constant-radius sphere from the null
surface condition alone. The key calculation is in `NullSphere.force_tan`;
it upgrades characteristics of the surface to trajectories of the ray flow.

The final sections use angular Lyapunov structure and linearized wind to
get dynamical consequences. This includes some general tools also for the
E-chamber neck.

Provides `CSSAPI` and begins the proof of `PoleAPI`. (See `Pole.API`.)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {g : Met}

lemma SteadyMetric.atTime (h : SteadyMetric g) (t : ℝ) (x : V 3) :
    g (tx t x) = g (tx 0 x) := by
  simpa only [h t, zero_add] using (shift_tx t g 0 x).symm

lemma SteadyMetric.reg (h : SteadyMetric g) {x : V 3} (hx : Regular g (tx 0 x)) (t : ℝ) :
    Regular g (tx t x) := by
  rw [← zero_add t, ← tx_shift, ← regular_shift, h t]
  exact hx

lemma SteadyMetric.fieldTime (h : SteadyMetric g) (t : ℝ) (e : Phase) :
    field g (t,e) = field g (0,e) := by
  simpa only [h t, zero_add] using (field_shift t g 0 e).symm

lemma timeSq_eq (g : Met) (x : V 3) :
    timeSq g x = bil (g (tx 0 x)) (tx 1 0) (tx 1 0) := by
  rw [tx_single_zero, bil_single]
  rfl

lemma diff_timeSq {x : V 3} (hx : Regular g (tx 0 x)) :
    DifferentiableAt ℝ (timeSq g) x :=
  (entryL (0 : Fin 4) (0 : Fin 4)).differentiableAt.comp x <|
    (hx.cd.differentiableAt (by decide)).comp x
      ((differentiableAt_const 0).tx differentiableAt_id)

lemma d_timeSq {x : V 3} (hx : Regular g (tx 0 x)) (u : V 3) :
    fderiv ℝ (timeSq g) x u = bil (fderiv ℝ g (tx 0 x) (tx 0 u)) (tx 1 0) (tx 1 0) := by
  rw [tx_single_zero, bil_single]
  obtain ⟨c, rfl, hc⟩ := exists_curve x u
  exact ((diff_timeSq hx).hasFDerivAt.comp_hasDerivAt _ hc).unique <|
    (entryL (0 : Fin 4) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt _ <|
      (hx.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_const _ 0).tx hc)

private lemma dot_ext {x y : V 3}
    (h : ∀ u, x ⬝ᵥ u = y ⬝ᵥ u) : x = y := by
  funext i
  simpa using h (Pi.single i 1)

/-- Recognizing a characteristic direction from its momentum. -/
lemma vel_of_null {G : Mat 4 4} {v p : V 3} {D : ℝ}
    (h : Sliced G) (hv : bil G (tx 1 v) (tx 1 v) = 0)
    (hd : 0 < D)
    (hp : ∀ u, bil G (tx 1 v) (tx 0 u) = -D * (p ⬝ᵥ u)) :
    Bichar.vel G p = v := by
  have ht : 0 < tx 1 v 0 := zero_lt_one
  have he : mom G (tx 1 v) = D • p := by
    apply dot_ext
    intro u
    rw [mom, ← dot_tx_zero, neg_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm, ← bil, bil_comm h.isSymm, hp, neg_mul, neg_neg]
  have hm := tang_mom h hv ht
  rw [he, tang_smul G p hd, tx_zero, one_smul] at hm
  exact (congrArg sp hm).trans (sp_tx ..)

/-- Forcing relation at a zero of velocity. -/
lemma force_static_dot {x p : V 3} (hx : Regular g (tx 0 x)) (hp : p ≠ 0)
    (he : Bichar.vel (g (tx 0 x)) p = 0) (κ : ℝ) (u : V 3) :
    force g (tx 0 x) p ⬝ᵥ u = -κ * (p ⬝ᵥ u) ↔
    fderiv ℝ (timeSq g) x u = -2 * κ * bil (g (tx 0 x)) (tx 1 0) (tx 0 u) := by
  have hu := wav_dot hx.sliced hp (tx 0 u)
  rw [dot_tx_zero, sp_wav] at hu
  have hne := (aff_neg hx.sliced hp).ne
  rw [hx.force hp, hamVar, hu, tang, he, d_timeSq hx]
  constructor
  · intro h
    apply mul_left_cancel₀ hne
    rarith [h]
  · intro h
    rw [h]
    ring

private lemma ray_build {x p : ℝ → V 3} {k : ℝ → ℝ}
    (hk : Continuous k) (hp : ∀ t, rad (p t) = 1)
    (hr : ∀ t, Regular g (tx t (x t)))
    (hdx : ∀ t, HasDerivAt x (field g (t,x t,p t)).1 t)
    (hdp : ∀ t, HasDerivAt p ((field g (t,x t,p t)).2 - k t • p t) t)
    (s t : ℝ) :
    Lives g s (x s, p s) t ∧ pRay g s (x s, p s) t = (x t, p t) ∧
      mult g s (x s, p s) t = Real.exp (-(∫ u in s..t, k u)) := by
  let q t := Real.exp (∫ u in s..t, k u)
  have hq t : 0 < q t := Real.exp_pos _
  have hdq t : HasDerivAt q (q t * k t) t :=
    (hk.integral_hasStrictDerivAt s t).hasDerivAt.exp
  let e t := rescale (q t) (x t, p t)
  have hs : e s = (x s, p s) := by simp [e,q]
  have hsD : (rays g).Sol e (uIcc s t) := by
    intro u _
    refine ⟨⟨hr _, smul_ne_zero (hq u).ne'
      (rad_pos_iff.mp ((hp u).symm ▸ zero_lt_one))⟩, HasDerivAt.hasDerivWithinAt ?_⟩
    change HasDerivAt e (field g (u, rescale _ _)) u
    rw [field_rescale (hq u)]
    have hd := (hdq u).smul (hdp u)
    rw [smul_sub, smul_smul, sub_add_cancel] at hd
    exact (hdx u).prodMk hd
  obtain ⟨hl, he⟩ := Bichar.follows hsD hs
  refine ⟨hl, ?_, ?_⟩
  · rw [pRay, he]
    exact (normed_rescale (hq t) _).trans (normed_eq (hp t))
  · rw [mult, he, Real.exp_neg]
    change rad (p s) / rad (q t • p t) = (q t)⁻¹
    rw [rad_smul, hp, hp, abs_of_pos (hq t), mul_one, one_div]

/-- A static characteristic with exponent κ. -/
structure Rest (g : Met) (e : Phase) (κ : ℝ) : Prop where
  steady : SteadyMetric g
  reg : Regular g (tx 0 e.1)
  unit : rad e.2 = 1
  still : Bichar.vel (g (tx 0 e.1)) e.2 = 0
  force_eq : force g (tx 0 e.1) e.2 = (-κ) • e.2

namespace Rest

variable {e : Phase} {κ : ℝ} (he : Rest g e κ)

lemma of_static (hg : SteadyMetric g) (hr : Regular g (tx 0 e.1)) (hu : rad e.2 = 1)
    (hs : Bichar.vel (g (tx 0 e.1)) e.2 = 0)
    (hd : ∀ v, fderiv ℝ (timeSq g) e.1 v = -2 * κ * bil (g (tx 0 e.1)) (tx 1 0) (tx 0 v)) :
    Rest g e κ := by
  refine ⟨hg, hr, hu, hs, dot_ext fun v => ?_⟩
  rw [smul_dotProduct]
  exact (force_static_dot hr (rad_pos_iff.mp (hu.symm ▸ zero_lt_one)) hs κ v).mpr (hd v)

include he

lemma ne : e.2 ≠ 0 := rad_pos_iff.mp (he.unit.symm ▸ zero_lt_one)

lemma ham_zero : ham (g (tx 0 e.1)) e.2 = 0 := by
  rw [← dot_vel he.reg.sliced he.ne, he.still, dotProduct_zero]

lemma cov_eq (t : ℝ) : Bichar.cov g t e = tx 0 e.2 := by
  rw [Bichar.cov, wav, he.steady.atTime, he.ham_zero, neg_zero]

lemma rate_eq {v : V 3} (hv : e.2 ⬝ᵥ v ≠ 0) :
    -(fderiv ℝ (timeSq g) e.1 v) /
      (2 * bil (g (tx 0 e.1)) (tx 1 0) (tx 0 v)) = κ := by
  have hu := wav_dot he.reg.sliced he.ne (tx 0 v)
  rw [dot_tx_zero, sp_wav, tang, he.still] at hu
  have hd := (force_static_dot he.reg he.ne he.still κ v).mp
    (by rw [he.force_eq, smul_dotProduct, smul_eq_mul])
  rw [hu] at hv
  exact (div_eq_iff (mul_ne_zero (by norm_num) (right_ne_zero_of_mul hv))).mpr (by rarith [hd])

lemma rays (s t : ℝ) :
    Lives g s e t ∧ pRay g s e t = e ∧ mult g s e t = Real.exp (κ * (t-s)) := by
  rw [show κ * (t-s) = -(∫ _ : ℝ in s..t, -κ) from by
    rw [intervalIntegral.integral_const, smul_eq_mul]; rarith]
  refine ray_build (x := fun _ => e.1) (p := fun _ => e.2)
    continuous_const (fun _ => he.unit) (he.steady.reg he.reg) ?_ ?_ s t
  · intro t
    rw [he.steady.fieldTime]
    change HasDerivAt _ (Bichar.vel _ _) _
    rw [he.still]
    exact hasDerivAt_const _ _
  · intro t
    rw [he.steady.fieldTime]
    change HasDerivAt _ (force _ _ _ - _) _
    rw [he.force_eq, sub_self]
    exact hasDerivAt_const _ _

end Rest

lemma exists_rest {e : Phase} (hg : SteadyMetric g)
    (hl : Lives g 0 e 0) (hr : ∀ t, pRay g 0 e t = e) :
    ∃ κ, Rest g e κ := by
  let q (t : ℝ) := rad (ray g 0 e t).2
  have hq : DifferentiableAt ℝ q 0 :=
    DifferentiableAt.comp (g := rad) (f := fun t => (ray g 0 e t).2) 0
      (differentiableAt_rad hl.finish.2) hl.deriv.differentiableAt.snd
  have hd := hl.deriv
  rw [ray_self] at hd
  have he : field g (0,e) = (0, deriv q 0 • e.2) := hd.unique <|
    ((hasDerivAt_const _ e.1).prodMk (hq.hasDerivAt.smul_const e.2)).congr_of_eventuallyEq
      (.of_forall fun t => by
        change ray _ _ _ _ = rescale _ e
        exact (rescale_normed _).symm.trans (congrArg (rescale _) (hr t)))
  refine ⟨-(deriv q 0), hg, hl.start.1, ?_, congrArg Prod.fst he, ?_⟩
  · rw [← hr 0]
    exact hl.rad_pRay
  · rw [neg_neg]
    exact congrArg Prod.snd he

namespace Sheet

variable {h : Sheet} {x : V 3}

/-! A few general sheet formulas. -/

namespace Radial

lemma unit_ne (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

lemma d_angle (hx : x ≠ 0) : DifferentiableAt ℝ angle x :=
  (contDiffAt_angle hx (k := 1)).differentiableAt (by decide)

lemma angle_tan (hx : x ≠ 0) (v : V 3) :
    angle x ⬝ᵥ fderiv ℝ angle x v = 0 := by
  rw [fderiv_angle hx, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    rad_eq_one.mp (rad_angle x)]
  simp

lemma d_angle_tan (hx : rad x = 1) {v : V 3} (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ angle x v = v := by
  rw [fderiv_angle (unit_ne hx), angle_eq hx, hx, inv_one, one_smul,
    hv, zero_smul, sub_zero]

lemma exists_unit_curve (hx : rad x = 1) {v : V 3} (hv : x ⬝ᵥ v = 0) :
    ∃ c : ℝ → V 3, x = c 0 ∧ (∀ t, rad (c t) = 1) ∧ HasDerivAt c v 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  refine ⟨angle ∘ c, (angle_eq hx).symm, fun _ => rad_angle _, ?_⟩
  simpa only [d_angle_tan hx hv] using
    (d_angle (unit_ne hx)).hasFDerivAt.comp_hasDerivAt _ hc

lemma dot_of_unit {c : ℝ → V 3} {v : V 3} {t : ℝ}
    (h : HasDerivAt c v t) (hu : ∀ t, rad (c t) = 1) : c t ⬝ᵥ v = 0 := by
  have hn := unit_ne (hu t)
  rw [← angle_eq (hu t), angle_eq_dir hn, ← fderiv_rad hn]
  exact ((differentiableAt_rad hn).hasFDerivAt.comp_hasDerivAt _ h).unique
    ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq (.of_forall hu))

variable (hv : h.Valid g)
include hv

lemma regular (s : ℝ) (x : V 3) : Regular g (h.pt s x) :=
  (hv.lives s x s).start.1

lemma diff_gap (s : ℝ) (x : V 3) : DifferentiableAt ℝ h.gap (h.pt s x) :=
  (hv.radGraph_reg.cd_gap_zero (mem_univ _) (hv.gap_pt s x)).differentiableAt (by decide)

lemma cd_phase (s : ℝ) (hx : rad x = 1) : ContDiffAt ℝ 2 (h.phase s) x :=
  (hv.reg.phase s hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma diff_phase (s : ℝ) (hx : rad x = 1) : DifferentiableAt ℝ (h.phase s) x :=
  (cd_phase hv s hx).differentiableAt (by decide)

lemma phase_unit_tan (s : ℝ) (hx : rad x = 1) (v : V 3) :
    (h.phase s x).2 ⬝ᵥ (fderiv ℝ (h.phase s) x v).2 = 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  exact dot_of_unit (deriv_snd ((diff_phase hv s hx).hasFDerivAt.comp_hasDerivAt _ hc))
    (fun _ => hv.unit ..)

lemma phase_taut (s : ℝ) (hx : rad x = 1) (v : V 3) :
    taut (h.phase s x) (fderiv ℝ (h.phase s) x v) = 0 := by
  have hu := hv.conormal s x (tx 0 (fderiv ℝ (h.phase s) x v).1)
  rw [dot_tx_zero, cov, Bichar.cov, sp_wav] at hu
  rw [taut, hu]
  refine mul_eq_zero_of_right _ ?_
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  have hd := deriv_fst ((diff_phase hv s hx).hasFDerivAt.comp_hasDerivAt _ hc)
  have hp : HasDerivAt (fun t => h.pt s (c t)) (tx 0 _) 0 :=
    (hasDerivAt_const _ s).tx hd
  have he := HasFDerivAt.comp_hasDerivAt (l := h.gap) 0 (diff_gap hv s (c 0)).hasFDerivAt hp
  exact he.unique
    ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq (.of_forall fun _ => hv.gap_pt ..))

lemma phase_angle (s : ℝ) (hx : rad x = 1) (v : V 3) :
    fderiv ℝ angle (h.phase s x).1 (fderiv ℝ (h.phase s) x v).1 =
      fderiv ℝ angle x v := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  have hd := deriv_fst ((diff_phase hv s hx).hasFDerivAt.comp_hasDerivAt _ hc)
  have hd₁ := (d_angle (hv.phase_ne s (c 0))).hasFDerivAt.comp_hasDerivAt _ hd
  have hd₂ := (d_angle (unit_ne hx)).hasFDerivAt.comp_hasDerivAt _ hc
  exact hd₁.unique (hd₂.congr_of_eventuallyEq (.of_forall fun _ => hv.angle_phase ..))

variable [RayAPI]

lemma jac_tan (s : ℝ) (hx : rad x = 1) (t : ℝ) (v : V 3) :
    h.step g s x t ⬝ᵥ h.jac g s x t v = 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  exact dot_of_unit (c := fun u => h.step g s (c u) t)
    ((hv.raw.diff_step s hx t).hasFDerivAt.comp_hasDerivAt _ hc)
    (fun _ => rad_step ..)

lemma phase_step (s : ℝ) (hx : rad x = 1) (t : ℝ) (v : V 3) :
    phaseD (pRay g) s (h.phase s x) t (fderiv ℝ (h.phase s) x v) =
      fderiv ℝ (h.phase t) (h.step g s x t) (h.jac g s x t v) := by
  have hd : DifferentiableAt ℝ (fun e => pRay g s e t) (h.phase s x) :=
    ((RayAPI.cd (hv.lives s x t)).1.differentiableAt (by decide)).comp _
      (f := fun e => (s,e,t))
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  have hd₁ := hd.hasFDerivAt.comp_hasDerivAt _
    ((diff_phase hv s hx).hasFDerivAt.comp_hasDerivAt _ hc)
  have hd₂ := HasFDerivAt.comp_hasDerivAt 0 (f := fun u => h.step g s (c u) t)
    (diff_phase hv t (rad_step h g s (c 0) t)).hasFDerivAt
    ((hv.raw.diff_step s hx t).hasFDerivAt.comp_hasDerivAt _ hc)
  exact hd₁.unique (hd₂.congr_of_eventuallyEq (.of_forall fun _ => hv.invariant ..))

end Radial

open Radial

private lemma wind_cd_of (hd : ContDiffAt ℝ 2 (h.phase 0) x)
    (hx : (h.phase 0 x).1 ≠ 0) (hp : h.p 0 x ≠ 0) (hr : Regular g (h.pt 0 x)) :
    ContDiffAt ℝ 2 (h.wind g) x := by
  have hg : ContDiffAt ℝ 2 (g ∘ h.pt 0) x :=
    hr.cd.comp x (contDiffAt_const.tx hd.fst)
  have ha : ContDiffAt ℝ 2 (fderiv ℝ angle) (h.phase 0 x).1 :=
    (contDiffAt_angle hx (k := 3)).fderiv_right (by decide)
  have hv := (cd_vel hr.sliced hp).comp x (hg.prodMk hd.snd)
  exact (ha.comp x hd.fst).clm_apply hv

/-! ## CSS -/

namespace CSS

variable (hc : h.CSS g)
include hc

lemma phase_rest (t : ℝ) : h.phase t = h.phase 0 := by
  funext y
  simpa only [hc.static, zero_add] using (h.shift_phase t 0 y).symm

lemma cov_rest (s : ℝ) (x : V 3) : h.cov g s x = tx 0 (h.p s x) := by
  have hd : HasDerivAt (fun t => h.pt t x) (tx 1 0) s := by
    simp_rw [pt, hc.phase_rest]
    exact (hasDerivAt_id' s).tx (hasDerivAt_const _ _)
  have dz : fderiv ℝ h.gap (h.pt s x) (tx 1 0) = 0 :=
    ((diff_gap hc.valid s x).hasFDerivAt.comp_hasDerivAt (l := h.gap) s hd).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall fun _ => hc.valid.gap_pt ..))
  have hn := hc.valid.conormal s x (tx 1 0)
  rw [dz, mul_zero, dot_tx, mul_one, dotProduct_zero, add_zero] at hn
  calc h.cov g s x
    _ = tx (h.cov g s x 0) (sp (h.cov g s x)) := (tx_sp _).symm
    _ = _ := by rw [hn, cov, Bichar.cov, sp_wav]; rfl

lemma wind_cd (hx : rad x = 1) : ContDiffAt ℝ 2 (h.wind g) x :=
  wind_cd_of (cd_phase hc.valid 0 hx) (hc.valid.phase_ne _ _)
    (hc.valid.p_ne _ _) (regular hc.valid ..)

lemma wind_tan (hx : rad x = 1) : x ⬝ᵥ h.wind g x = 0 := by
  have hd := angle_tan (hc.valid.phase_ne 0 x)
  rw [hc.valid.angle_phase, angle_eq hx] at hd
  exact hd _

private lemma pos_eq (s : ℝ) (x : V 3) (t : ℝ) :
    (ray g s (h.phase s x) t).1 = (h.phase 0 (h.step g s x t)).1 := by
  rw [← pRay_fst, hc.valid.invariant]
  conv => lhs; rw [hc.phase_rest t]

private lemma pos_deriv (s : ℝ) (x : V 3) (t : ℝ) :
    HasDerivAt (fun u => (ray g s (h.phase s x) u).1)
      (Bichar.vel (g (h.pt 0 (h.step g s x t))) (h.p 0 (h.step g s x t))) t := by
  have hd := deriv_fst (hc.valid.lives s x t).deriv
  let e := ray g s (h.phase s x) t
  have he : dir e.2 = h.p 0 (h.step g s x t) := by
    change (pRay _ _ _ _).2 = _
    rw [hc.valid.invariant, hc.phase_rest t]; rfl
  change HasDerivAt _ (Bichar.vel (g (tx t e.1)) e.2) _ at hd
  rw [← vel_dir, he, hc.steady.atTime, show e.1 = _ from hc.pos_eq s x t] at hd
  exact hd

lemma step_deriv (s : ℝ) (x : V 3) (t : ℝ) :
    HasDerivAt (h.step g s x) (h.wind g (h.step g s x t)) t := by
  let c u := (ray g s (h.phase s x) u).1
  have he : c t = _ := hc.pos_eq s x t
  have hn : c t ≠ 0 := he.symm ▸ hc.valid.phase_ne _ _
  rw [wind, ← he]
  exact (d_angle hn).hasFDerivAt.comp_hasDerivAt _ (hc.pos_deriv s x t)

variable [RayAPI]

private lemma stationary_velocity (hx : rad x = 1) :
    (fderiv ℝ (h.phase 0) x (h.wind g x)).1 = Bichar.vel (g (h.pt 0 x)) (h.p 0 x) := by
  have hd := deriv_fst
    ((diff_phase hc.valid 0 (rad_step h g 0 x 0)).hasFDerivAt.comp_hasDerivAt 0 (hc.step_deriv ..))
  have he := hd.unique ((hc.pos_deriv ..).congr_of_eventuallyEq
    (.of_forall fun t => (hc.pos_eq 0 x t).symm))
  rwa [hc.valid.raw.step_self, angle_eq hx] at he

lemma generator_eq (hx : rad x = 1) :
    h.generator g x = tang (g (h.pt 0 x)) (h.p 0 x) := by
  rw [generator, tang, stationary_velocity hc hx]

lemma null (hx : rad x = 1) :
    bil (g (h.pt 0 x)) (h.generator g x) (h.generator g x) = 0 := by
  rw [hc.generator_eq hx]
  exact tang_null (regular hc.valid ..).sliced (hc.valid.p_ne 0 x)

lemma orth (hx : rad x = 1) (v : V 3) :
    bil (g (h.pt 0 x)) (h.generator g x) (tx 0 (fderiv ℝ (h.phase 0) x v).1) = 0 := by
  rw [hc.generator_eq hx]
  have hr := (regular hc.valid 0 x).sliced
  have hn := hc.valid.p_ne 0 x
  apply (mul_eq_zero.mp ?_).resolve_left (aff_neg hr hn).ne
  rw [← wav_dot hr hn, dot_tx_zero, sp_wav]
  exact phase_taut hc.valid 0 hx v

omit hc [RayAPI] in
private lemma ode_unique (v : V 3 → V 3) {c d : ℝ → V 3}
    (hc : ∀ t, HasDerivAt c (v (c t)) t)
    (hd : ∀ t, HasDerivAt d (v (d t)) t)
    (hc' : ∀ t, ContDiffAt ℝ 1 v (c t))
    (hd' : ∀ t, ContDiffAt ℝ 1 v (d t))
    {s : ℝ} (he : c s = d s) (t : ℝ) : c t = d t :=
  (odeC_good (fun p => v p.2)).unique (γ := c) (δ := d) isPreconnected_univ
    (fun t _ => ⟨by exact (hc' t).comp (t,c t) contDiffAt_snd, (hc t).hasDerivWithinAt⟩)
    (fun t _ => ⟨by exact (hd' t).comp (t,d t) contDiffAt_snd, (hd t).hasDerivWithinAt⟩)
    (mem_univ _) he (mem_univ _)

lemma orbit (hx : rad x = 1) (hw : h.wind g x = 0) :
    h.Orbit g (fun _ => x) := by
  refine ⟨fun _ => hx, fun s => ode_unique (h.wind g) (d := fun _ => x)
    (hc.step_deriv s x) (fun t => hw.symm ▸ hasDerivAt_const t x)
    (fun _ => (hc.wind_cd (rad_step ..)).of_le (by decide))
    (fun _ => (hc.wind_cd hx).of_le (by decide))
    ((hc.valid.raw.step_self s x).trans (angle_eq hx))⟩

lemma jac_deriv (s : ℝ) (hx : rad x = 1) (v : V 3) (t : ℝ) :
    HasDerivAt (fun t => h.jac g s x t v)
      (fderiv ℝ (h.wind g) (h.step g s x t) (h.jac g s x t v)) t := by
  have hf : ContDiffAt ℝ 1 (fun q : ℝ × V 3 => h.step g s q.2 q.1) (t,x) := by
    have hd := (hc.valid.raw.cd_step s hx t).comp (t,x)
      (f := fun q => (s,q.2,q.1)) (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
    exact hd
  have hw : ContDiffAt ℝ 1 (fun q : ℝ × V 3 => h.wind g q.2) (t,h.step g s x t) :=
    (((hc.wind_cd (rad_step h g s x t)).comp (t,h.step g s x t)
      contDiffAt_snd).of_le (by decide))
  have hv := ode_variation (t := t) hf hw (.of_forall fun _ => hc.step_deriv ..)
  have hd := hv.clm_apply (hasDerivAt_const _ v)
  rw [map_zero, add_zero] at hd
  exact hd

lemma jac_exp {v : V 3} {d : ℝ} (hx : rad x = 1) (hw : h.wind g x = 0)
    (hv : x ⬝ᵥ v = 0) (he : fderiv ℝ (h.wind g) x v = d • v) (s t : ℝ) :
    h.jac g s x t v = Real.exp (d * (t-s)) • v := by
  let A := fderiv ℝ (h.wind g) x
  refine ode_unique A (c := fun t => h.jac g s x t v)
    (d := fun t => Real.exp (d * (t-s)) • v) (s := s) ?_ ?_
    (fun _ => A.contDiff.contDiffAt) (fun _ => A.contDiff.contDiffAt) ?_ t
  · intro u
    have hd := hc.jac_deriv s hx v u
    have ho : h.step g s x u = x := (hc.orbit hx hw).step s u
    rwa [ho] at hd
  · intro u
    dsimp only [A]
    rw [map_smul, he, smul_smul]
    have hd := (((hasDerivAt_id' u).sub_const s).const_mul d).exp.smul_const v
    rwa [mul_one] at hd
  · rw [hc.valid.raw.jac_self, d_angle_tan hx hv, sub_self, mul_zero, Real.exp_zero, one_smul]

lemma rest (hx : rad x = 1) (hw : h.wind g x = 0) :
    Rest g (h.phase 0 x) (h.grav g x) := by
  have hp t : pRay g 0 (h.phase 0 x) t = h.phase 0 x := by
    have ho : h.step g 0 x t = x := (hc.orbit hx hw).step 0 t
    rw [hc.valid.invariant, ho, hc.phase_rest t]
  obtain ⟨κ, hk⟩ := exists_rest hc.steady (hc.valid.lives 0 x 0) hp
  have he : h.grav g x = κ := hk.rate_eq (hc.valid.facing_ne 0 x)
  exact he.symm ▸ hk

lemma m_exp (hx : rad x = 1) (hw : h.wind g x = 0) (s t : ℝ) :
    h.m g s x t = Real.exp (h.grav g x * (t-s)) := by
  rw [m, hc.phase_rest]
  exact ((hc.rest hx hw).rays s t).2.2

end CSS

/-! ## Building a spherical sheet -/

structure NullSphere (g : Met) (r σ : ℝ) : Prop where
  pos : 0 < r
  sign : |σ| = 1
  steady : SteadyMetric g
  regular {x : V 3} : rad x = 1 → Regular g (tx 0 (r • x))
  null {x : V 3} : rad x = 1 → ham (g (tx 0 (r • x))) (σ • x) = 0

namespace NullSphere

variable {r σ : ℝ} (hn : NullSphere g r σ)
include hn

lemma angle (hx : rad x = 1) : SmoothBranching.angle (r • x) = x := by
  rw [angle_smul hn.pos, angle_eq hx]

lemma base_ne (hx : rad x = 1) : r • x ≠ 0 := smul_ne_zero hn.pos.ne' (unit_ne hx)

lemma unit (hx : rad x = 1) : rad (σ • x) = 1 := by rw [rad_smul, hx, hn.sign, mul_one]

lemma sigma_ne : σ ≠ 0 := abs_pos.mp (hn.sign.symm ▸ zero_lt_one)

omit hn in
lemma wind_angle (x : V 3) :
    (sphere r σ).wind g (SmoothBranching.angle x) = (sphere r σ).wind g x := by
  simp only [wind, pt, sphere_phase, sphere_p, angle_angle]

lemma velocity (hx : rad x = 1) :
    r • (sphere r σ).wind g x = Bichar.vel (g (tx 0 (r • x))) (σ • x) := by
  have hu := dot_vel (hn.regular hx).sliced (unit_ne (hn.unit hx))
  rw [hn.null hx, smul_dotProduct, smul_eq_mul] at hu
  simp only [wind, pt, sphere_phase, sphere_p, angle_eq hx]
  rw [fderiv_angle (hn.base_ne hx), hn.angle hx, rad_smul, hx, mul_one, abs_of_pos hn.pos,
    (mul_eq_zero.mp hu).resolve_left hn.sigma_ne, smul_inv_smul₀ hn.pos.ne', zero_smul, sub_zero]

lemma tangent (hx : rad x = 1) : x ⬝ᵥ (sphere r σ).wind g x = 0 := by
  have ht := angle_tan (hn.base_ne hx)
  rw [hn.angle hx] at ht
  simp only [wind, sphere_phase, angle_eq hx]
  exact ht _

lemma cd (hx : rad x = 1) : ContDiffAt ℝ 2 ((sphere r σ).wind g) x := by
  refine wind_cd_of (((sphere_reg r σ 2).phase 0 hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id)) ?_ ?_ ?_
  · exact hn.base_ne (rad_angle x)
  · exact unit_ne (hn.unit (rad_angle x))
  · exact hn.regular (rad_angle x)

/-- Transverse force, by varying the null condition on the sphere. -/
lemma force_tan (hx : rad x = 1) {u : V 3} (hu : x ⬝ᵥ u = 0) :
    force g (tx 0 (r • x)) (σ • x) ⬝ᵥ u = (σ • (sphere r σ).wind g x) ⬝ᵥ u := by
  apply mul_left_cancel₀ hn.pos.ne'
  rw [← smul_eq_mul, ← dotProduct_smul, (hn.regular hx).force (unit_ne (hn.unit hx))]
  obtain ⟨c, rfl, hu', hc⟩ := exists_unit_curve hx hu
  have hd := ((hn.regular hx).cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ 0).tx (hc.const_smul r))
  have hder := deriv_ham hd (hc.const_smul σ)
    (.of_forall fun t => (hn.regular (hu' t)).sliced) (unit_ne (hn.unit hx))
  have he := hder.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    (.of_forall fun t => hn.null (hu' t)))
  simp only [Function.comp_apply, Pi.smul_apply, ← hn.velocity hx,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at he
  rw [smul_dotProduct, dotProduct_comm, smul_eq_mul]
  exact neg_eq_of_add_eq_zero_right he

omit hn in
private lemma project {p f w : V 3} (hp : rad p = 1)
    (hw : w ⬝ᵥ p = 0) (ht : ∀ u, p ⬝ᵥ u = 0 → f ⬝ᵥ u = w ⬝ᵥ u) :
    f - (f ⬝ᵥ p) • p = w := by
  apply dot_ext
  intro u
  have he := ht (u - (p ⬝ᵥ u) • p) (by
    rw [dotProduct_sub, dotProduct_smul, rad_eq_one.mp hp, smul_eq_mul, mul_one, sub_self])
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm,
    dotProduct_sub, dotProduct_smul, hw, smul_zero, sub_zero] at he
  rw [sub_dotProduct, smul_dotProduct]
  exact he

lemma field_eq (hx : rad x = 1) (t : ℝ) :
    let p := σ • x
    let f := field g (t, r • x, p)
    let w := (sphere r σ).wind g x
    f.1 = r • w ∧ f.2 - (f.2 ⬝ᵥ p) • p = σ • w := by
  dsimp only
  rw [hn.steady.fieldTime]
  refine ⟨(hn.velocity hx).symm, project (hn.unit hx) ?_ fun u hu => hn.force_tan hx ?_⟩
  · rw [dotProduct_comm, smul_dotProduct, dotProduct_smul, hn.tangent hx, smul_zero, smul_zero]
  · rw [smul_dotProduct, smul_eq_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_left hn.sigma_ne

lemma invariant (s : ℝ) (x : V 3) (t : ℝ) :
    Lives g s ((sphere r σ).phase s x) t ∧
      pRay g s ((sphere r σ).phase s x) t =
        (sphere r σ).phase t ((sphere r σ).step g s x t) := by
  let v (q : ℝ × V 3) := (sphere r σ).wind g q.2
  have hv : SphereField.Good v 2 univ := by
    refine ⟨fun {s x} _ hx => ?_, fun _ => hn.tangent, by decide, by decide,
      isPreconnected_univ, mem_univ _⟩
    exact (hn.cd hx).comp (s,x) contDiffAt_snd
  let c := (odeC v).flow s (SmoothBranching.angle x)
  have hu t : rad (c t) = 1 :=
    hv.rad_flow (mem_univ s) (mem_univ t) (rad_angle x)
  have hd t : HasDerivAt c (v (t,c t)) t :=
    hv.hasDerivAt_flow (mem_univ s) (mem_univ t) (rad_angle x)
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let a t := (t, r • c t, σ • c t)
  have ha : Continuous a :=
    continuous_id.prodMk ((hc.const_smul r).prodMk (hc.const_smul σ))
  have hr t := hn.steady.reg (hn.regular (hu t)) t
  have hf : Continuous (field g ∘ a) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := a) (cd1_field
        (q := a t) ⟨hr t, unit_ne (hn.unit (hu t))⟩).continuousAt ha.continuousAt
  have hk : Continuous (fun t => (field g (a t)).2 ⬝ᵥ (σ • c t)) :=
    hf.snd.dotProduct (hc.const_smul σ)
  obtain ⟨hl, he, _⟩ := ray_build (x := fun t => r • c t) (p := fun t => σ • c t) hk
    (fun t => hn.unit (hu t)) hr
    (fun t => (hn.field_eq (hu t) t).1.symm ▸ (hd t).const_smul r)
    (fun t => (hn.field_eq (hu t) t).2.symm ▸ (hd t).const_smul σ) s t
  have hs : (sphere r σ).phase s x = (r • c s, σ • c s) := by
    rw [sphere_phase, show c s = _ from Evolution.flow_self ..]
  rw [step, hs, he, sphere_phase, angle_angle, hn.angle (hu t)]
  exact ⟨hl, rfl⟩

lemma d_gap (s : ℝ) (x : V 3) (v : V 4) :
    fderiv ℝ (sphere r σ).gap ((sphere r σ).pt s x) v = SmoothBranching.angle x ⬝ᵥ sp v := by
  let z := (sphere r σ).pt s x
  have hz : sp z = r • SmoothBranching.angle x := sp_tx ..
  have hn' : sp z ≠ 0 := hz.symm ▸ hn.base_ne (rad_angle x)
  have hd : HasFDerivAt (sphere r σ).gap ((fderiv ℝ rad (sp z)).comp (spCLM 3)) z :=
    ((differentiableAt_rad hn').hasFDerivAt.comp z (spCLM 3).hasFDerivAt).sub_const r
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, spCLM_apply, fderiv_rad hn',
    ← angle_eq_dir hn', hz, hn.angle (rad_angle x)]

lemma css : (sphere r σ).CSS g where
  steady := hn.steady
  static := sphere_static r σ
  valid := {
    canonical := fun s x => by simp [sphere]
    pos := fun _ _ => hn.pos
    unit := fun _ x => hn.unit (rad_angle x)
    facing_ne := fun s x => (sphere_facing r σ s x).symm ▸ hn.sigma_ne
    reg := sphere_reg r σ 2
    lives := fun s x t => (hn.invariant s x t).1
    invariant := fun s x t => (hn.invariant s x t).2
    conormal := by
      intro s x v
      rw [sphere_facing, hn.d_gap, cov, Bichar.cov, sphere_phase, wav]
      simp only [hn.steady.atTime s, hn.null (rad_angle _), neg_zero]
      rw [dotProduct_comm, dot_tx_zero, dotProduct_comm, smul_dotProduct, smul_eq_mul]
  }

end NullSphere

/-- Build the spherical sheet with a given tangential drift, by testing
the characteristic direction against spatial vectors. -/
lemma css_of_drift {r σ : ℝ} (w : V 3 → V 3)
    (hr : 0 < r) (hs : |σ| = 1) (hg : SteadyMetric g)
    (h : ∀ x, rad x = 1 →
      let z := tx 0 (r • x)
      let v := tx 1 (r • w x)
      Regular g z ∧ x ⬝ᵥ w x = 0 ∧ bil (g z) v v = 0 ∧
        ∃ D : ℝ, 0 < D ∧ ∀ u, bil (g z) v (tx 0 u) = -σ * D * (x ⬝ᵥ u)) :
    (sphere r σ).CSS g ∧ (sphere r σ).wind g = w ∘ angle := by
  have hv {x} (hx : rad x = 1) : Bichar.vel (g (tx 0 (r • x))) (σ • x) = r • w x := by
    obtain ⟨hz, _, he, D, hd, hu⟩ := h x hx
    refine vel_of_null hz.sliced he hd fun u => ?_
    rw [hu, smul_dotProduct, smul_eq_mul]
    rarith
  have hn : NullSphere g r σ := by
    refine ⟨hr, hs, hg, fun hx => (h _ hx).1, fun {x} hx => ?_⟩
    have hp : σ • x ≠ 0 := unit_ne (by rw [rad_smul, hs, hx, mul_one])
    rw [← dot_vel (h x hx).1.sliced hp, hv hx, smul_dotProduct, dotProduct_smul,
      (h x hx).2.1, smul_zero, smul_zero]
  refine ⟨hn.css, ?_⟩
  funext x
  rw [← NullSphere.wind_angle]
  exact smul_right_injective _ hr.ne'
    ((hn.velocity (rad_angle x)).trans (hv (rad_angle x)))

/-! ## Round case

Zero wind and angle-independent gravity: all principal estimates
follow immediately. -/

namespace Growth

variable {f : Score} {C r s σ : ℝ}

lemma wt_zero (σ : ℝ) : weight σ 0 = 1 := by
  funext u x t
  simp [weight]

lemma wt_pos (σ r s : ℝ) (x : V 3) (t : ℝ) : 0 < weight σ r s x t := Real.exp_pos _

lemma wt_add (σ r s : ℝ) : weight σ (r + s) = weight σ r * weight σ s := by
  funext u x t
  simp [weight, add_mul, Real.exp_add]

lemma wt_exp (σ r : ℝ) : weight σ r = exponential (r * σ) := by
  funext u x t
  simp [weight, exponential, mul_assoc]

lemma weighted_bound {D : DC.Domain (V 3)} (hb : DC.Bound D f σ C r) (s : ℝ) :
    DC.Bound D (weight σ s * f) σ C (r - s) := by
  intro u x t hx ht
  calc
    _ = weight σ s u x t * f u x t := rfl
    _ ≤ weight σ s u x t * (C * Real.exp (-r * σ * (t-u))) :=
      mul_le_mul_of_nonneg_left (hb u x t hx ht) (wt_pos ..).le
    _ = _ := by
      rw [mul_left_comm, weight, ← Real.exp_add]
      congr 2
      rarith

lemma decay_weight (hb : DC.Bound sph f σ C r) (hs : s < r) :
    Decay σ (weight σ s * f) :=
  decay_of_bound (weighted_bound hb s) (sub_pos.mpr hs)

lemma decayAt_weight {q : ℝ → V 3} (hb : DC.Bound (fun t x => x = q t) f σ C r) (hs : s < r) :
    DecayAt σ (weight σ s * f) q :=
  decayAt_of_bound (weighted_bound hb s) (sub_pos.mpr hs)

lemma strict_term {i : ℕ} {a : Score}
    (hf : Decay σ (weight σ (-(i:ℝ) * r) * f))
    (ha : Decay σ (weight σ r * a))
    (hn : ∀ u x t, rad x = 1 → 0 ≤ a u x t) : Decay σ (f * a ^ i) := by
  suffices hh : ∀ n : ℕ,
      Decay σ (weight σ ((-(i:ℝ) * r) + n * r) * f * a ^ n) by
    simpa only [neg_mul, neg_add_cancel, wt_zero, one_mul] using hh i
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have hd := ih.mul ha fun u x t hx => mul_nonneg (wt_pos ..).le (hn u x t hx)
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, wt_add, pow_succ,
      mul_right_comm _ (weight σ r) f,
      ← mul_assoc, mul_right_comm _ (weight σ r) (a ^ n), mul_assoc _ (weight σ r)]
    exact hd

end Growth

open Growth

namespace CSS

lemma round [RayAPI] (hc : h.CSS g) {κ d : ℝ}
    (hw : ∀ x, rad x = 1 → h.wind g x = 0)
    (hg : ∀ x, rad x = 1 → h.grav g x = κ) (hd : |d| = 1) (hk : d * κ < 0) :
    h.Gentle g d |κ| ∧ ∀ j, h.Strict g d j := by
  have hk' : 0 < |κ| := abs_pos.mpr (right_ne_zero_of_mul hk.ne)
  have he : κ = -|κ| * d := by
    have h₁ : d * κ = -|κ| := by
      simpa only [abs_mul, hd, one_mul, neg_neg] using
        (congrArg Neg.neg (abs_of_neg hk)).symm
    rw [← h₁]
    rarith [(sq_abs d).symm.trans (by rw [hd, one_pow]) * κ]
  have hm s x t (hx : rad x = 1) :
      h.m g s x t = Real.exp (-|κ| * d * (t-s)) := by
    rw [hc.m_exp hx (hw x hx), hg x hx, ← he]
  have Bm : DC.Bound sph (h.m g) d 1 |κ| := by
    intro s x t hx _
    rw [hm s x t hx, one_mul]
  have Bi : DC.Bound sph (h.m g)⁻¹ d 1 (-|κ|) := by
    intro s x t hx _
    change (h.m g s x t)⁻¹ ≤ _
    rw [hm s x t hx, ← Real.exp_neg, ← neg_mul, ← neg_mul, one_mul]
  have ho s x t : h.step g s x t = angle x := by
    have hz := (hc.orbit (rad_angle x) (hw _ (rad_angle x))).step s t
    exact (hc.valid.canonical.step g s x t).symm.trans hz
  obtain ⟨C, hC, hb⟩ :=
    (hc.valid.raw.tame_b (hc.periodic zero_lt_one)).short.pos 0
  have hb' s x t (hx : rad x = 1) : h.b g s x t ≤ C := by
    have h₁ := hb s x s hx (by simp)
    simpa only [b, jac, ho] using h₁
  have ha s x t : h.a g s x t ≤ C := hb' _ _ _ (rad_step ..)
  have Ba : DC.Bound sph (h.a g) d C 0 := by
    intro s x t _ _
    simpa using ha s x t
  have Bb : DC.Bound sph (h.b g) d C 0 := by
    intro s x t hx _
    simpa using hb' s x t hx
  constructor
  · refine ⟨hk', decay_weight Bm ?_, decay_weight Bi ?_,
      decay_weight Bb ?_, decay_weight Ba ?_⟩
    all_goals linarith only [hk']
  · intro _ i _
    apply decay_of_bound (C := C ^ i) _ hk'
    intro s x t hx _
    change h.m g s x t * h.a g s x t ^ i ≤ _
    rw [← hm s x t hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (a_nonneg ..) (ha ..) i)
      (hc.valid.raw.m_pos ..).le

end CSS

theorem makeCSSAPI [RayAPI] : CSSAPI where
  laws hc := {
    cd := hc.wind_cd
    tang := hc.wind_tan
    velocity := hc.generator_eq
    null := hc.null
    orth := hc.orth
    step_deriv := hc.step_deriv
    orbit := hc.orbit
    mult := hc.m_exp
    jac := hc.jac_exp
    round := hc.round
  }
  sphere_css hr hs hg h := by
    obtain ⟨hc, hw⟩ := css_of_drift (fun _ => 0) hr hs hg (by
      intro x hx
      obtain ⟨hz, hq, hd⟩ := h x hx
      simp only [smul_zero]
      exact ⟨hz, dotProduct_zero _, (timeSq_eq ..).symm.trans hq, hd⟩)
    exact ⟨hc, fun x => congrFun hw x⟩

/-! ## North–south via height -/

namespace Height

lemma slope_le {f f' : ℝ → ℝ} {r a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hr : ∀ t ∈ Icc a b, f' t ≤ r) :
    f b ≤ f a + (b-a) * r := by
  have h t : HasDerivAt (fun u => f a + (u-a) * r) r t := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' t).sub_const a).mul_const r).const_add (f a))
  exact image_le_of_deriv_right_le_deriv_boundary
    (B := fun u => f a + (u-a) * r) (B' := fun _ => r)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => hr t (Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩

lemma slope_false {f f' : ℝ → ℝ} {a r : ℝ} (hd : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hr : ∀ t ≥ a, f' t ≤ r) (hn : r < 0)
    {L : ℝ} (hl : ∀ t ≥ a, L ≤ f t) : False := by
  obtain ⟨d, hd0, hd'⟩ : ∃ d, 0 < d ∧ (L - f a) / r < d :=
    match exists_gt (max 0 ((L - f a) / r)) with
    | ⟨d, h⟩ => ⟨d, max_lt_iff.mp h⟩
  have had := (le_add_of_nonneg_right hd0.le : a ≤ a+d)
  have h := (hl _ had).trans (slope_le had (fun t ht => hd t ht.1) (fun t ht => hr t ht.1))
  rarith [h, (div_lt_iff_of_neg hn).mp hd']

variable {n : V 3}

lemma chord (hn : rad n = 1) (hx : rad x = 1) :
    rad (x - n) ^ 2 = 2 * (1 - n ⬝ᵥ x) := by
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, rad_eq_one.mp hx,
    rad_eq_one.mp hn, dotProduct_comm x n]
  rarith

lemma drop (hn : rad n = 1) (hx : rad x = 1) (hne : x ≠ n) : n ⬝ᵥ x < 1 := by
  have hp : 0 < rad (x - n) := rad_pos_iff.mpr (sub_ne_zero.mpr hne)
  rarith [hp * hp, chord hn hx]

lemma sink {K : Set (V 3)} (hK : IsCompact K) {c : ℝ → V 3} {w : V 3 → V 3}
    (hn : rad n = 1) (hu : ∀ t, rad (c t) = 1) (hm : ∀ t, c t ∈ K)
    (hd : ∀ t, HasDerivAt c (w (c t)) t)
    (hw : ContinuousOn w K)
    (hnw : ∀ y ∈ K, y ≠ n → y ≠ -n → n ⬝ᵥ w y < 0)
    {a : ℝ} (ha : c a ≠ n) :
    -n ∈ K ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t ≥ T, dist (c t) (-n) ≤ ε := by
  let f t := n ⬝ᵥ c t
  have hf t : HasDerivAt f (n ⬝ᵥ w (c t)) t := by
    simpa only [zero_dotProduct, zero_add] using (hasDerivAt_const _ n).dotProduct (hd t)
  have hr t : n ⬝ᵥ w (c t) ≤ 0 := by
    have ht := dot_of_unit (hd t) hu
    by_cases h : c t = n
    · subst n; exact ht.le
    by_cases h' : c t = -n
    · conv_lhs at ht => lhs; rw [h']
      rw [neg_dotProduct, neg_eq_zero] at ht
      exact ht.le
    exact (hnw _ (hm t) h h').le
  have hmono : Antitone f := by
    intro s t h
    simpa using slope_le h (fun u _ => hf u) (fun u _ => hr u)
  let J := closure (c '' Ici a)
  have hj t (ht : a ≤ t) : c t ∈ J := subset_closure ⟨t, ht, rfl⟩
  have hjk : J ⊆ K := closure_minimal (image_subset_iff.mpr fun t _ => hm t) hK.isClosed
  have hjf : J ⊆ {y | n ⬝ᵥ y ≤ f a} := closure_minimal
    (image_subset_iff.mpr fun _ ht => hmono ht)
    (isClosed_le (continuous_const.dotProduct continuous_id) continuous_const)
  have hjn : n ∉ J := by
    intro h
    have hle : n ⬝ᵥ n ≤ f a := hjf h
    rw [rad_eq_one.mp hn] at hle
    exact (drop hn (hu a) ha).not_ge hle
  have hjs : -n ∈ J := by
    by_contra h
    have hJ := hK.of_isClosed_subset isClosed_closure hjk
    obtain ⟨y, hy, hmax⟩ := hJ.exists_isMaxOn ⟨_, hj a le_rfl⟩
      ((continuousOn_const (c := n)).dotProduct (hw.mono hjk))
    have hn' := hnw y (hjk hy) (ne_of_mem_of_not_mem hy hjn) (ne_of_mem_of_not_mem hy h)
    apply slope_false (a := a) (fun t _ => hf t) (fun t ht => hmax (hj t ht)) hn' (L := -1)
    intro t _
    simpa only [hn, hu, mul_one] using (abs_le.mp (abs_dotProduct_le n (c t))).1
  refine ⟨hjk hjs, fun ε hε => ?_⟩
  obtain ⟨_, hle, t, _, rfl⟩ := mem_closure_iff.mp hjs
    {y | rad (y - -n) < ε}
    (isOpen_lt (continuous_rad.comp (continuous_id.sub continuous_const)) continuous_const)
    (by simpa using hε)
  refine ⟨t, fun u htu => ?_⟩
  rw [dist_eq_norm]
  refine le_trans (norm_le_rad _) (le_trans ?_ (show rad (c t - -n) < ε from hle).le)
  apply le_of_sq_le_sq _ (rad_nonneg _)
  have hs : rad (-n) = 1 := (rad_neg _).trans hn
  rw [chord hs (hu u), chord hs (hu t), neg_dotProduct, neg_dotProduct]
  have hf' : n ⬝ᵥ c u ≤ n ⬝ᵥ c t := hmono htu
  rarith [hf']

lemma ns [RayAPI] (hc : h.CSS g) (hn : rad n = 1)
    (hp : h.Attractor g (-1) (fun _ => n)) (hq : h.Attractor g 1 (fun _ => -n))
    (hw : ∀ y, rad y = 1 → y ≠ n → y ≠ -n → n ⬝ᵥ h.wind g y < 0) :
    h.NS g 1 (fun _ => n) (fun _ => -n) := by
  have hs := (rad_neg _).trans hn
  have cw : ContinuousOn (h.wind g) {y | rad y = 1} :=
    fun _ hy => (hc.wind_cd hy).continuousAt.continuousWithinAt
  refine ⟨hp, hq, fun _ => ?_, ?_, ?_⟩
  · intro he
    have hn' := rad_eq_one.mp hn
    conv_lhs at hn' => lhs; rw [he]
    rw [neg_dotProduct, rad_eq_one.mp hn] at hn'
    rarith [hn']
  · intro s x hx hne ε hε
    let c t := h.step g s x (-t)
    have hu t : rad (c t) = 1 := rad_step ..
    have hd t : HasDerivAt c (-h.wind g (c t)) t := by
      have d := (hc.step_deriv s x (-t)).scomp t (hasDerivAt_id' t).neg
      rw [neg_smul, one_smul] at d
      exact d
    have hw' y (hy : rad y = 1) (hne : y ≠ -n) (hne' : y ≠ - -n) :
        -n ⬝ᵥ -(h.wind g y) < 0 := by
      rw [neg_neg] at hne'
      rw [neg_dotProduct, dotProduct_neg, neg_neg]
      exact hw y hy hne' hne
    have ha : c (-s) ≠ -n := by
      simpa only [c, neg_neg, hc.valid.raw.step_self, angle_eq hx] using hne
    obtain ⟨T,hT⟩ := (sink (isCompact_rad_eq 1) hs hu hu
      (w := fun y => -(h.wind g y)) hd cw.neg hw' ha).2 ε hε
    refine ⟨T+s, fun t ht => ?_⟩
    simpa only [c, neg_neg] using hT (-t) (by rarith [ht])
  · intro s x hx hne ε hε
    have ha : h.step g s x s ≠ n := by
      rw [hc.valid.raw.step_self, angle_eq hx]
      exact hne
    obtain ⟨T,hT⟩ := (sink (isCompact_rad_eq 1) hn (rad_step h g s x)
      (rad_step h g s x) (hc.step_deriv s x) cw hw ha).2 ε hε
    exact ⟨T-s, fun t ht => hT t (by rarith [ht])⟩

end Height

/-! ## Diagonal poles

At a coordinate pole we use the coordinate horizontal basis. This
also permits constant 1 in operator norm estimates. -/

structure Diagonal (h : Sheet) (g : Met) (x : V 3) (j : Fin 3) (d : V 3) : Prop where
  css : h.CSS g
  axis : x = Pi.single j 1 ∨ x = -(Pi.single j 1 : V 3)
  zero : h.wind g x = 0
  eig (i : Fin 3) : i ≠ j →
    fderiv ℝ (h.wind g) x (Pi.single i 1) = d i • (Pi.single i 1 : V 3)

namespace Diagonal

variable {j : Fin 3} {d : V 3} (hd : h.Diagonal g x j d)
include hd

lemma rad_one : rad x = 1 := by
  rcases hd.axis with rfl | rfl
  · simp [rad_eq_one]
  · rw [rad_neg]
    simp [rad_eq_one]

variable [RayAPI]

lemma orbit : h.Orbit g (fun _ => x) := hd.css.orbit hd.rad_one hd.zero

lemma step (s t : ℝ) : h.step g s x t = x := hd.orbit.step s t

lemma jac_single (s t : ℝ) (i : Fin 3) (hi : i ≠ j) :
    h.jac g s x t (Pi.single i 1) = Real.exp (d i * (t-s)) • (Pi.single i 1 : V 3) := by
  refine hd.css.jac_exp hd.rad_one hd.zero ?_ (hd.eig i hi) s t
  rw [dotProduct_single]
  rcases hd.axis with rfl | rfl <;> simp [hi]

lemma jac_diag (s t : ℝ) (i : Fin 3) :
    h.jac g s x t (Pi.single i 1) =
      (if i = j then 0 else Real.exp (d i * (t-s))) • (Pi.single i 1 : V 3) := by
  by_cases hi : i = j
  · rw [hi, ite_eq_left rfl, zero_smul, hd.css.valid.raw.jac_comp s hd.rad_one s t,
      hd.css.valid.raw.jac_self, ContinuousLinearMap.comp_apply,
      fderiv_angle (unit_ne hd.rad_one), angle_eq hd.rad_one, dotProduct_single]
    rcases hd.axis with rfl | rfl <;> simp
  · rw [ite_eq_right hi]
    exact hd.jac_single s t i hi

lemma jac (s t : ℝ) (v : V 3) (i : Fin 3) :
    h.jac g s x t v i =
      v i * (if i = j then 0 else Real.exp (d i * (t-s))) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : V 3) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, hd.jac_diag, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma b_le {s t L : ℝ} (hL : ∀ i, i ≠ j → d i * (t-s) ≤ L) :
    h.b g s x t ≤ Real.exp L := by
  have hp := (Real.exp_pos L).le
  refine (h.jac g s x t).opNorm_le_bound hp fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hp (norm_nonneg _)), mul_comm]
  intro i
  rw [hd.jac, norm_mul]
  refine mul_le_mul (norm_le_pi_norm v i) ?_ (norm_nonneg _) (norm_nonneg _)
  split
  · rw [norm_zero]; exact hp
  · rename_i hi
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hL i hi)

lemma a_le {s t L : ℝ} (hL : ∀ i, i ≠ j → d i * (s-t) ≤ L) :
    h.a g s x t ≤ Real.exp L := by
  rw [a, hd.step]
  exact hd.b_le hL

variable {σ r : ℝ}

lemma bound_b (hσ : |σ| = 1) (hr : ∀ i, i ≠ j → r ≤ -(σ * d i)) :
    DC.Bound (fun _ y => y = x) (h.b g) σ 1 r := by
  intro s y t hy ht
  rw [one_mul, hy]
  refine hd.b_le fun i hi => ?_
  rcases (abs_eq zero_le_one).mp hσ with rfl | rfl <;> rarith [hr i hi * ht]

lemma bound_a (hσ : |σ| = 1) (hr : ∀ i, i ≠ j → r ≤ σ * d i) :
    DC.Bound (fun _ y => y = x) (h.a g) σ 1 r := by
  intro s y t hy ht
  rw [one_mul, hy]
  refine hd.a_le fun i hi => ?_
  rcases (abs_eq zero_le_one).mp hσ with rfl | rfl <;> rarith [hr i hi * ht]

omit hd [RayAPI] in
private lemma margin {f : Fin 3 → ℝ} (hr : ∀ i, i ≠ j → r < f i) :
    ∃ r' > r, ∀ i, i ≠ j → r' ≤ f i := by
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨k, hk, h⟩ := Finset.exists_min_image (Finset.univ.erase j) f ⟨i, by simp [hi]⟩
  exact ⟨f k, hr k (Finset.mem_erase.mp hk).1, fun i hi => h i (by simp [hi])⟩

lemma decay_b (hσ : |σ| = 1) (hr : ∀ i, i ≠ j → r < -(σ * d i)) :
    DecayAt σ (weight σ r * h.b g) (fun _ => x) := by
  obtain ⟨_, hlt, hle⟩ := margin hr
  exact decayAt_weight (hd.bound_b hσ hle) hlt

lemma decay_a (hσ : |σ| = 1) (hr : ∀ i, i ≠ j → r < σ * d i) :
    DecayAt σ (weight σ r * h.a g) (fun _ => x) := by
  obtain ⟨_, hlt, hle⟩ := margin hr
  exact decayAt_weight (hd.bound_a hσ hle) hlt

lemma attractor (hσ : |σ| = 1) (hr : ∀ i, i ≠ j → σ * d i < 0) :
    h.Attractor g σ (fun _ => x) := by
  refine ⟨hd.orbit, ?_⟩
  have hh := hd.decay_b (r := 0) hσ (fun i hi => neg_pos.mpr (hr i hi))
  rwa [wt_zero, one_mul] at hh

lemma turn {lo hi : ℝ} (hr : ∀ i, i ≠ j → d i ∈ Ioo lo hi) :
    h.Turn g (fun _ => x) lo hi := by
  constructor
  · have h₁ := hd.decay_b (σ := -1) (r := lo) (by simp)
      (fun i hi => by rarith [(hr i hi).1])
    rwa [wt_exp, mul_neg_one] at h₁
  · have h₁ := hd.decay_a (σ := -1) (r := -hi) (by simp)
      (fun i hi => by rarith [(hr i hi).2])
    rwa [wt_exp, mul_neg_one, neg_neg] at h₁

lemma bunch {i : ℕ} (hσ : |σ| = 1) (hr : ∀ i', i' ≠ j → r ≤ σ * d i')
    (hi : σ * h.grav g x < i * r) :
    DecayAt σ (h.m g * h.a g ^ i) (fun _ => x) := by
  apply decayAt_of_bound (C := 1) _ (sub_pos.mpr hi)
  intro s y t hy ht
  change h.m g s y t * h.a g s y t ^ i ≤ _
  rw [hy, one_mul, hd.css.m_exp hd.rad_one hd.zero]
  have ha := hd.bound_a hσ hr s x t rfl ht
  rw [one_mul] at ha
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a_nonneg ..) ha i)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases (abs_eq zero_le_one).mp hσ with rfl | rfl <;> rarith

end Diagonal

/-! ## Application to star -/

lemma N_axis : N 0 = 1 := by simp [N]

lemma N_hor (i : Fin 2) : N i.succ = 0 := by simp [N]

/-- Horizontal coordinates are faithful on a tangent plane. -/
lemma hor_zero {x v : V 3} (hx : x 0 ≠ 0) (hv : x ⬝ᵥ v = 0)
    (hz : ∀ i : Fin 2, v i.succ = 0) : v = 0 := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [dotProduct, Fin.sum_univ_succ] at hv
    simpa [hz, hx] using hv
  | succ i => exact hz i

lemma InCone.pos {i : Fin 2} {v x : V 3} (hc : InCone i v) (hx : x 0 ≠ 0)
    (hv : x ⬝ᵥ v = 0) (hn : v ≠ 0) : 0 < v i.succ := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hi : 0 ≤ v i.succ := by rarith [hc j hj, abs_nonneg (v j.succ)]
  refine hi.lt_of_ne ?_
  intro he
  apply hn
  apply hor_zero hx hv
  intro k
  by_cases hk : k = i
  · exact hk.symm ▸ he.symm
  · have h := hc k hk
    rwa [← he, zero_div, abs_nonpos_iff] at h

lemma phase_N (hv : h.Valid g) (s : ℝ) {v : V 3} (ht : N ⬝ᵥ v = 0) (i : Fin 2) :
    (fderiv ℝ (h.phase s) N v).1 i.succ = h.r s N * v i.succ := by
  have hp := phase_angle hv s rad_N v
  rw [d_angle_tan rad_N ht, fderiv_angle (hv.phase_ne _ _), hv.angle_phase, hv.rad_phase,
    angle_eq rad_N, inv_smul_eq_iff₀ (hv.pos s N).ne'] at hp
  have hi := congrFun hp i.succ
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, N_hor, mul_zero, sub_zero] using hi

namespace Star

variable {κ : ℝ} {b : V 2} {k μ : ℝ} (hs : h.Star g κ b k μ)
include hs

lemma source : h.Diagonal g N 0 (tx 0 b) := by
  refine ⟨hs.css, Or.inl rfl, hs.north, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact fun hi => (hi rfl).elim
  | succ i => intro; rw [tx_succ]; exact hs.north_D i

lemma sink : h.Diagonal g (-N) 0 (fun _ => -μ) := by
  refine ⟨hs.css, Or.inr rfl, hs.south, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact fun hi => (hi rfl).elim
  | succ i => exact fun _ => hs.south_D i

variable [RayAPI]

lemma source_jac (s t : ℝ) (v : V 3) (i : Fin 2) :
    h.jac g s N t v i.succ = v i.succ * Real.exp (b i * (t-s)) := by
  simp [hs.source.jac]

lemma ns (hb : ∀ i, 0 < b i) (hm : 0 < μ) : h.NS g 1 (fun _ => N) (fun _ => -N) := by
  refine Height.ns hs.css rad_N (hs.source.attractor (by simp) ?_)
    (hs.sink.attractor (by simp) (fun _ _ => by rarith [hm])) ?_
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hb i
  · intro x hx hn hs'
    simpa [N] using hs.lyap x hx hn hs'

omit hs [RayAPI] in
private lemma gap_exp (hb : b 0 < b 1) {i j : Fin 2} (hj : j ≠ i)
    {t : ℝ} (ht : 1 ≤ coneDir i * t) : Real.exp (b j * t) < Real.exp (b i * t) := by
  rw [Real.exp_lt_exp]
  have ht' := lt_of_lt_of_le zero_lt_one ht
  fin_cases i <;> fin_cases j
  · exact (hj rfl).elim
  · exact mul_lt_mul_of_neg_right hb (by simpa [coneDir] using ht')
  · exact mul_lt_mul_of_pos_right hb (by simpa [coneDir] using ht')
  · exact (hj rfl).elim

lemma cones (hb : b 0 < b 1) : h.ConeTest g (fun _ => N) := by
  have hn : 0 < N 0 := N_axis.symm ▸ zero_lt_one
  refine ⟨fun _ => hn, ?_, ?_, ?_⟩
  · have hf := hs.facing
    rw [Sheet.facing, angle_eq rad_N] at hf
    intro s
    rw [← phase_snd, hs.css.phase_rest, phase_snd]
    simpa [N] using hf
  · intro i s t v hv hv' hc ht j hj
    have hi : 0 < v i.succ / 20 := div_pos (hc.pos hn.ne' hv hv') (by norm_num)
    rw [hs.source_jac, hs.source_jac, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_div_right_comm]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hc j hj) (gap_exp hb hj ht.1)
      (Real.exp_pos _).le hi
  · intro i j s v hj hv hv' hc
    dsimp only
    have hr := hs.css.valid.pos s N
    rw [phase_N hs.css.valid s hv, phase_N hs.css.valid s hv, abs_mul, abs_of_pos hr,
      mul_div_assoc]
    exact mul_lt_mul_of_pos_left (by rarith [hc.pos hn.ne' hv hv', hc j hj]) hr

end Star

end Sheet
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makeCSSAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
