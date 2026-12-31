module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchShift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Profile
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce.Sources
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.FocusScale

/-!
# Integrating the connection to leading order

Assemble the `Echo` (AP leading connection, smooth functional of the
charge, calibrated on Schwarzschild). Given all-orders cylinder control
`Sense`, integrate the radial equation to read the coefficient with a
sharp error (with all derivatives) and then pass to AP zooms near the
center. The offset of advanced time drops out at leading order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false
noncomputable section
open SmoothBranching

/-!
## Input for the radial asymptotics on a past wedge

At infinity we have the connection expansion at x=0 from the scri trace.
In the bulk we initially have only a weaker decay towards the flat
connection, but have full leading asymptotics for the curvature; the
radial equation then allows reconstruction of the leading connection from
the final charge alone.
-/

@[expose] public section

open AP ADM SmoothBranching.Ultra Filter
open scoped ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Leading connection correction at scri (from the shear). -/
def shear (S : Q → ℂ) (q : Q) : Conn :=
  (0, (0, trip 0 0 (S q)), 0, conj (eth S q))

def scriErr (a : V 3) (s : Raw) (c : Charge) (p : Pt) : Conn :=
  connErr a s ((p.t, 0), p.q) - Real.exp (-p.t) • shear (fun q => (c q).1) p.q

/-- Free angular datum of the critical profile (relative to mass one). -/
def Radial.datum (c : Charge) (q : Q) := (c q).2 - 1

structure Sense (A : ℝ) (a : V 3) (s : Raw) (c : Charge) : Prop where
  works : Works (Wing.past.domain A) s
  smooth : c.Smooth
  scri (k : ℕ) (p : Hy Pt) : Near atTop p.t → Ev p.Regular →
    JetAt .base k (σ p.t ^ 30) (scriErr a s c) p
  interior (k : ℕ) : Estimate.O 1
    (interiorCost .past (Wing.past.domain A) a 1 k
      (fun _ => Profile.critical (Radial.datum c)) (fun _ => s))

end

namespace Radial
open scoped AP.CR

open Set Filter AP ADM Reduce SmoothBranching.Ultra
open AP.KP.Rad
open Seam (J Visible)
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## The leading term

The spatial leading connection on the past cylinder. Solve just the
radial equation at leading order with source given by the critical
curvature. The integral is parameterized by depth proportional to θ²;
this will save needing *any* distinct estimate at θ=0.

The leading term depends only on the charge off zero. We give joint
smoothness and calibrate on the Schwarzschild line.
-/

def load (c : Charge) (p : Pt) : W :=
  mass + Profile.critical (datum c) (seat p)

def slope (c : Charge) (p : Pt) : Conn :=
  Reduce.rad (p.x, mink) (load c p)

/-- Along fixed t, traverse from x=0. -/
def step (p : Pt) (θ : ℝ) : Pt := ((p.t, θ ^ 2 * p.x), p.q)

def advance (F : Pt → Conn) (p : Pt) (θ : ℝ) : Conn :=
  (2 * θ * p.x) • F (step p θ)

/-- Cylinder coefficient (multiply by exp(-t)). -/
def leading (c : Charge) (p : Pt) :=
  shear (fun q => (c q).1) p.q +
  ∫ θ in (0 : ℝ)..1, advance (slope c) p θ

/-- AP coefficient (multiply by r⁻¹, at zoom r). -/
def echo (c : Charge) (p : AP.Pt) :=
  Conn.zoomL p.v⁻¹ (p.v⁻¹ • leading c (fromAP p))

-- In the definition use seat, so time independence propagates syntactically.

lemma load_eq (c : Charge) (p : Pt) : load c p = mass + Profile.critical (datum c) p := by
  unfold load; exact congrArg _ (Profile.critical_time _ 1 p.t p.x p.q)

lemma cd_step (p : Pt) (θ : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry step) (p, θ) :=
  (contDiffAt_fst.fst.fst.prodMk ((contDiffAt_snd.pow 2).mul contDiffAt_fst.fst.snd)).prodMk
    contDiffAt_fst.snd

lemma step_bounds {p : Pt} (hp : 0 ≤ p.x) {θ} (ht : θ ∈ Icc (0 : ℝ) 1) :
    (step p θ).x ∈ Icc (0 : ℝ) p.x :=
  ⟨mul_nonneg (sq_nonneg _) hp, mul_le_of_le_one_left hp (pow_le_one₀ ht.1 ht.2)⟩

lemma cd_advance {p : Pt} {θ} {F} (h : ContDiffAt ℝ ∞ F (step p θ)) :
    ContDiffAt ℝ ∞ (Function.uncurry (advance F)) (p, θ) :=
  ((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst.fst.snd).smul
    (h.comp (p, θ) (cd_step p θ))

lemma center_facts {p : AP.Pt} (hp : p ∈ ADM.center) :
    0 < p.v ∧ (fromAP p).x ∈ Ioo (0 : ℝ) (7 / 5) ∧ p.u ≠ 0 := by
  have lo := lt_trans (by norm_num : (0 : ℝ) < 0.997) hp.2.1.1
  exact ⟨pos_of_mul_pos_left lo hp.1.1.le, ⟨lo, hp.2.1.2.trans (by norm_num)⟩, (center_ok hp).1⟩

/-! ## Smoothness and locality wrt off-zero equality -/

public lemma shear_congr {S T} {q} (h : S =ᶠ[𝓝 q] T) : shear S q = shear T q := by
  rw [shear, shear, eth_congr h, h.eq_of_nhds]

lemma echo_ext {c d : Charge} (he : ∀ q, q ≠ 0 → c q = d q) :
    EqOn (echo c) (echo d) ADM.center := by
  have e : Profile.critical (datum c) = Profile.critical (datum d) :=
    Profile.critical_ext fun q hq => by rw [datum, datum, he q hq]
  have h : slope c = slope d := by unfold slope load; rw [e]
  intro p hp
  have s : (fun q => (c q).1) =ᶠ[𝓝 (fromAP p).q] fun q => (d q).1 :=
    (eventually_ne_nhds (center_facts hp).2.2).mono fun q hq => congrArg Prod.fst (he q hq)
  rw [echo, echo, leading, leading, shear_congr s, h]

section Joint

variable {c : ℝ × ℝ → Charge} (hc : Charge.Joint c)
include hc

lemma shear_joint (z) {q} (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => shear (fun r => (c y.1 r).1) y.2) (z, q) := by
  have h := (hc z q hq).fst
  have he : ContDiffAt ℝ ∞ (fun y => eth (fun r => (c y.1 r).1) y.2) (z, q) :=
    contDiffAt_fun_eth (h.comp (f := fun y => (y.1.1, y.2)) ((z, q), q)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  have ht : ContDiffAt ℝ ∞ (fun y => trip 0 0 (c y.1 y.2).1) (z, q) :=
    contDiffAt_pi.mpr fun i => by
      fin_cases i; exact contDiffAt_const; exact contDiffAt_const; exact h
  unfold shear Conn
  exact contDiffAt_const.prodMk ((contDiffAt_const.prodMk ht).prodMk
    (contDiffAt_const.prodMk (Complex.conjCLE.contDiff.contDiffAt.comp (z, q) he)))

lemma datum_joint (z q) (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry fun z => datum (c z)) (z, q) :=
  (hc z q hq).snd.sub contDiffAt_const

variable [Seeley.Theory] {p : Pt}

lemma load_joint (z) (hx : p.x < 2) (hq : p.q ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => load (c y.1) y.2) (z, p) := by
  simp only [load_eq]
  exact contDiffAt_const.add (Profile.critical_joint (datum_joint hc) z hx hq)

lemma slope_joint (z) (hx : p.x < 2) (hq : p.q ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (slope ∘ c)) (z, p) :=
  (cd_rad.comp (z, p) (contDiffAt_snd.fst.snd.prodMk contDiffAt_const)).clm_apply
    (load_joint hc z hx hq)

lemma leading_joint (z) (hx : p.x ∈ Ico (0 : ℝ) 2) (hq : p.q ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (leading ∘ c)) (z, p) := by
  refine ((shear_joint hc z hq).comp (f := fun y => (y.1, y.2.q)) (z, p)
    (contDiffAt_fst.prodMk contDiffAt_snd.snd)).add
    (interval_cd (x := (z, p)) (f := fun a => advance (slope (c a.1.1)) a.1.2 a.2) ?_)
  intro θ ht
  have hs := slope_joint hc z ((step_bounds hx.1 ht).2.trans_lt hx.2) hq
  have hd := (cd_step p θ).comp (f := fun y => (y.1.2, y.2)) ((z, p), θ)
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact ((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst.snd.fst.snd).smul
    (hs.comp (f := fun y => (y.1.1, step y.1.2 y.2)) ((z, p), θ)
      (contDiffAt_fst.fst.prodMk hd))

lemma echo_joint (z) (y) (hy : y ∈ ADM.center) :
    ContDiffAt ℝ ∞ (Function.uncurry (echo ∘ c)) (z, y) := by
  obtain ⟨hv, hx, hq⟩ := center_facts hy
  have hd := (leading_joint hc z ⟨hx.1.le, hx.2.trans (by norm_num)⟩ hq).comp
    (f := fun z => (z.1, fromAP z.2)) (z, y)
    (contDiffAt_fst.prodMk ((contDiffAt_fromAP hv).comp (z, y) contDiffAt_snd))
  have hi : ContDiffAt ℝ ∞ (fun z => z.2.v⁻¹) (z, y) :=
    contDiffAt_snd.fst.fst.inv hv.ne'
  exact ((Conn.contDiffAt_zoomL (inv_ne_zero hv.ne')).comp
    (f := fun z => z.2.v⁻¹) (z, y) hi).clm_apply (hi.smul hd)

end Joint

section

variable [Seeley.Theory] {c : Charge}

lemma load_cd (hc : c.Smooth) {p : Pt} (hx : p.x < 2) (hq : p.q ≠ 0) :
    ContDiffAt ℝ ∞ (load c) p :=
  (load_joint hc.const 0 hx hq).comp p (contDiffAt_const.prodMk contDiffAt_id)

lemma slope_cd (hc : c.Smooth) {p : Pt} (hx : p.x < 2) (hq : p.q ≠ 0) :
    ContDiffAt ℝ ∞ (slope c) p :=
  (slope_joint hc.const 0 hx hq).comp p (contDiffAt_const.prodMk contDiffAt_id)

end

/-! ## Calibration

The unit mass radial slope is a + x b; the Schwarzschild
connection increment is exactly m times its primitive.
-/

lemma slope_mass (x : ℝ) : Reduce.rad (x, mink) mass = c₀ + x • c₁ := by
  rw [rad_apply]
  apring

lemma primitive_d (x : ℝ) : HasDerivAt primitive (c₀ + x • c₁) x := by
  have h := ((hasDerivAt_id' x).smul_const c₀).add
    ((((hasDerivAt_id' x).pow 2).div_const 2).smul_const c₁)
  simp at h; exact h

section

variable [Seeley.Theory] {c : Charge} {m : ℝ} (hc : c.Sch m)
include hc

lemma slope_sch {p : Pt} (hx : p.x ∈ Ico (0 : ℝ) 2) (hq : p.q ≠ 0) :
    slope c p = m • (c₀ + p.x • c₁) := by
  have d : Profile.critical (datum c) = Profile.critical (fun _ => (m : ℂ) - 1) :=
    Profile.critical_ext fun q hq => by rw [datum, hc q hq]
  have e : load c p = m • mass := by
    rw [load_eq, d]
    funext j
    simp only [mass, Pi.add_apply, Profile.critical_const _ hx hq,
      Pi.smul_apply, Complex.real_smul]
    split <;> simp
  rw [slope, e, map_smul, slope_mass]

lemma leading_sch {p : Pt} (hx : p.x ∈ Ico (0 : ℝ) 2) (hq : p.q ≠ 0) :
    leading c p = m • primitive p.x := by
  have hs : shear (fun q => (c q).1) p.q = 0 := by
    rw [shear_congr (T := fun _ => 0) ((eventually_ne_nhds hq).mono fun q hq =>
      congrArg Prod.fst (hc q hq)), shear, eth_const, map_zero]
    have : trip (0 : ℂ) 0 0 = 0 := by funext; simp [trip]
    rw [this]; rfl
  let g (θ : ℝ) := (2 * θ * p.x) • m • (c₀ + (θ ^ 2 * p.x) • c₁)
  have cg : Continuous g := by unfold g; fun_prop
  have hd (θ : ℝ) :
      HasDerivAt (fun s => m • primitive (s ^ 2 * p.x)) (g θ) θ := by
    have d : HasDerivAt (fun s => s ^ 2 * p.x) (2 * θ * p.x) θ := by
      simpa using ((hasDerivAt_id' θ).pow 2).mul_const p.x
    rw [show g θ = m • (2 * θ * p.x) • (c₀ + (θ ^ 2 * p.x) • c₁) from smul_comm ..]
    exact ((primitive_d _).scomp θ d).const_smul m
  have e : EqOn (advance (slope c) p) g (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro θ ht
    obtain ⟨hl, hr⟩ := step_bounds hx.1 ht
    rw [advance, slope_sch hc ⟨hl, hr.trans_lt hx.2⟩ hq]; rfl
  rw [leading, hs, zero_add, intervalIntegral.integral_congr e,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (cg.intervalIntegrable _ _)]
  simp [primitive]

end

lemma zoom_mink {r : ℝ} (hr : r ≠ 0) : Conn.zoomL r mink = mink := by
  have h := congrArg State.conn (KP.model_zoom 0 0 hr 0)
  rwa [State.zoom_conn, model_flat, mul_zero, smul_zero, model_flat] at h

lemma echo_sch [Seeley.Theory] {c : Charge} {m : ℝ} (hc : c.Sch m)
    (p : AP.Pt) (hp : p ∈ ADM.center) :
    echo c p = (KP.model m 0 p).conn - mink := by
  obtain ⟨hv, hx, hq⟩ := center_facts hp
  have hr := inv_ne_zero hv.ne'
  have e := congrArg State.conn (KP.model_zoom (p.v⁻¹ * m) 0 hr p)
  have hw : (p.zoom p.v⁻¹).w = (fromAP p).x := by
    change p.v⁻¹⁻¹ * _ = _; rw [inv_inv]; rfl
  rw [State.zoom_conn, model_conn, hw, map_add, zoom_mink hr,
      inv_mul_cancel_left₀ hr,
    smul_zero] at e
  rw [echo, leading_sch hc ⟨hx.1.le, hx.2.trans (by norm_num)⟩ hq,
    ← mul_smul, eq_sub_iff_add_eq', e]

section Path

/-!
## Jets along the radial path

At any interior observation point far along the cylinder, integrate
back to scri along `step`. For positive path parameter we have rough
control of C and sharper control of Weyl, with all jets (though input
jets are conormal, the path also zooms by exactly the right amount).
Thus the radial slope equals its leading profile plus a sharp error.

Weights are in units σ. C−mink costs σ¹⁵; Weyl costs σ¹⁶ with error σ³⁰,
so we gain at least σ³⁰ on the slope.
-/

def rhs (s : Raw) (p : Pt) := Reduce.rad (p.x, cylC s p) (cylW s p)

def rhsErr (s : Raw) (c : Charge) (p : Pt) :=
  rhs s p - weight 0 16 p • slope c p

structure Spot (p : Hy Pt) (z : Pt) : Prop where
  far : Near atTop p.t
  near : Near (𝓝 z) (seat p)
  good : z.x ∈ Ioo (0 : ℝ) (7 / 5)
  angle : z.q ≠ 0
  reg : Ev p.Regular

variable {A : ℝ} {a : V 3} {s : Raw} {c : Charge} {k : ℕ} {p : Hy Pt} {z : Pt}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Spot

variable (h : Spot p z)
include h

lemma depth : Ev (p.x ∈ Ioo (0 : ℝ) (7 / 5)) :=
  h.near.fst.snd.ev (isOpen_Ioo.mem_nhds h.good)

lemma nz : Ev (p.q ≠ 0) :=
  h.near.snd.ev (eventually_ne_nhds h.angle)

lemma pose : Pose p.t p z :=
  ⟨(h.depth.and h.nz).mono fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩, h.near, h.angle,
    Ioo_subset_Icc_self h.good, h.far, .of_forall le_rfl⟩

variable {θ : Hy ℝ} {θ₀ : ℝ}

lemma path_jet {F' : Hy (Pt → E)} {α : Hy ℝ}
    (hf : J k α (fun y => F' ((step p θ).zoom y)) (step p θ)) :
    J k α (fun y => F' (step y θ)) p := by
  let g (x : ℝ) (y : Pt) : Pt := ((y.t, y.x / x), y.q)
  let w : Hy (Pt → Pt) := fun y => step p θ + g p.x (-p + y)
  have wp : Ev (w p = step p θ) := .of_forall (by intro; simp [w, g, Pt.t, Pt.x])
  have gj : J k 1 (fun y => g p.x (-p + y)) p :=
    .comp_add_left (-p) (AuxJet.near_param (f := Function.uncurry g)
      h.near.fst.snd (by simpa only [neg_add_cancel] using Near.const (0 : Pt))
      ((contDiffAt_snd.fst.fst.prodMk
        (contDiffAt_snd.fst.snd.div contDiffAt_fst h.good.1.ne')).prodMk contDiffAt_snd.snd))
  have wj : J k 1 (fun y => w y - w p) p :=
    gj.congr (wp.mono fun e => .of_forall fun _ => by rw [e]; exact add_sub_cancel_left ..)
  apply ((hf.congr_point (wp.mono Eq.symm)).comp_centered (f := w) wj (.const k)).congr
  filter_upwards [h.depth] with _ hx
  refine .of_forall fun y => congrArg F' ?_
  simp [Pt.zoom, step, w, g, Pt.t, Pt.x]
  have hp : p.1.2 ≠ 0 := hx.1.ne'
  field_simp
  ring

variable (ht : Near (𝓝 θ₀) θ)
include ht

lemma step_visible : Visible k (fun y => seat (step y θ)) p (step z θ₀) :=
  (h.pose.visible.prod ((Seam.Center.const _).visible ht)).map _ (cd_step z θ₀)

/-! ## Model and profile along the path -/

lemma profile [Seeley.Theory] (hc : c.Smooth) (hr : θ₀ ∈ Icc (0 : ℝ) 1) :
    J k (σ p.t ^ 16)
      (fun y => weight 0 16 y • load c (step y θ)) p := by
  have l := (step_bounds h.good.1.le hr).2.trans_lt (h.good.2.trans (by norm_num : (7 : ℝ) / 5 < 2))
  have j : J k 1 (fun y => load c (step y θ)) p :=
    ((h.step_visible ht).map (load c) (load_cd hc l h.angle)).jet
  simpa only [mul_one] using (jet_weight_zero 16).smul j (.const k)

end Spot

/-! ## Pass along the path -/

def Inside (A : ℝ) (p : Pt) : Prop :=
  A < Real.exp p.t ∧ p.x ∈ Ioo (0 : ℝ) (7 / 5) ∧ p.q ≠ 0

lemma step_domain {p : Pt} (hp : Inside A p) {θ} (ht : θ ∈ Icc (0 : ℝ) 1) :
    Wing.past.domain A (step p θ) :=
  let hx := step_bounds hp.2.1.1.le ht
  ⟨hp.1.le, ⟨hx.1, hx.2.trans hp.2.1.2.le⟩, hp.2.2⟩

lemma small_depth {p : Pt} (hp : Wing.past.domain A p) : p.x ∈ Ico (0 : ℝ) 2 :=
  ⟨hp.2.1.1, hp.2.1.2.trans_lt (by norm_num)⟩

lemma Spot.inside (h : Spot p z) (A : ℝ) : Ev (∀ᶠ y in 𝓝 p, Inside A y) :=
  let time : Ev (A < Real.exp p.t) :=
    h.far.ev (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop A))
  (time.and (h.depth.and h.nz)).mono fun hp =>
    (continuousAt_fst.fst.rexp.eventually (lt_mem_nhds hp.1)).and
      ((continuousAt_fst.snd.eventually (isOpen_Ioo.mem_nhds hp.2.1)).and
        (continuousAt_snd.eventually (eventually_ne_nhds hp.2.2)))

namespace Spot
open SmoothBranching.Ultra.Extensions

variable [Seeley.Theory] [KP.ModelTheory] (h : Spot p z) (hs : Sense A a s c)
include h hs

section Positive

variable {θ : Hy ℝ} {θ₀ : ℝ} (ht : Near (𝓝 θ₀) θ)
    (hr : Ev (θ ∈ Icc (0 : ℝ) 1)) (hp : Ev (0 < θ))
include ht hr hp

omit [Seeley.Theory] in
lemma field :
    J k (σ p.t ^ 15) (fun y => cylC s (step y θ) - mink) p ∧
    J k (σ p.t ^ 30)
      (fun y => cylW s (step y θ) - weight 0 16 y • load c (step y θ)) p := by
  have in_dom : Ev (Wing.past.domain A (step p θ)) :=
    ((h.inside A).and hr).mono fun ht => step_domain ht.1.self_of_nhds ht.2
  obtain ⟨-, ml, -, mr⟩ := h.pose.model (k := k) (.const ‖a‖) (h.step_visible ht).fst.snd
  change J _ _ (fun y => cylC (lk a) (step y θ) - mink) _ at ml
  change J _ _ (fun y => cylW (lk a) (step y θ) - weight 0 16 y • mass) _ at mr
  obtain ⟨j, w⟩ := interiorCost_iff.mp (hs.interior k) (step p θ) in_dom h.reg
    ((hp.and h.depth).mono fun hx => mul_pos (pow_pos hx.1 _) hx.2.1)
  simp only [one_mul, Wing.maxVPower, Real.rpow_zero, mul_one] at j w
  constructor
  · have jl : J k (σ p.t ^ 15)
        (fun y => cylC s (step y θ) - cylC (lk a) (step y θ)) p :=
      h.path_jet (F' := connErr a s) (j.member false)
    simpa only [sub_add_sub_cancel] using jl.add (ml.weaken (h.pose.decay (by decide)))
  · have jr : J k (σ p.t ^ 30)
        (fun y => weylErr a (Profile.critical (datum c)) s (step y θ)) p :=
      h.path_jet (w.member false)
    apply (jr.add (mr.weaken (h.pose.decay (by decide)))).congr
    refine .of_forall (.of_forall fun y => ?_)
    dsimp only
    rw [load_eq, smul_add, weylErr, weight_16]
    simp only [cylW, step, Pt.t]
    abel

lemma rhs_jet :
    J k (σ p.t ^ 30) (fun y => rhsErr s c (step y θ)) p := by
  obtain ⟨jc, jw⟩ := h.field (k := k) hs ht hr hp
  have x := (h.step_visible (k := k) ht).fst.snd
  have vc : Visible k (fun y => cylC s (step y θ)) p mink := by
    simpa only [zero_add, sub_add_cancel] using
      (jc.visible (h.pose.small (by decide))).add (Visible.const mink)
  have rad := (x.prod vc).map _ cd_rad
  have delta := (x.prod vc).mapSub (x.prod (.const mink)) (p := σ p.t ^ 15) (by
    simp only [Prod.mk_sub_mk, sub_self]; exact JetAt.zero.prodMk jc) _ cd_rad
  have first := rad.jet.clm_apply jw (.const k)
  have second := delta.clm_apply (h.profile ht hs.smooth (ht.closed isClosed_Icc hr)) (.const k)
  simp only [one_mul] at first
  simp only [← pow_add] at second
  apply (first.add (J.weaken second (h.pose.decay (show 30 ≤ 15 + 16 by decide)))).congr
  refine .of_forall (.of_forall fun y => ?_)
  simp only [sub_apply, map_sub, sub_add_sub_cancel]
  rw [map_smul]; rfl

end Positive

/-- All path parameters: at zero no estimate is needed because the integrand
is identically zero. No differentiation in the path parameter. -/
lemma advance_jet (k : ℕ) {θ : Hy ℝ} (hr : Ev (θ ∈ Icc (0 : ℝ) 1)) :
    J k (σ p.t ^ 30) (fun y => advance (rhsErr s c) y θ) p := by
  rcases ev_or.mp (hr.mono fun h => h.1.eq_or_lt) with hz | hp
  · exact JetAt.zero.congr (hz.mono fun h => .of_forall fun _ => by simp [advance, ← h])
  obtain ⟨θ₀, -, ht⟩ := isCompact_Icc.exists_near hr
  have j : J k 1 (fun y => 2 * θ * y.x) p := by
    simpa only [one_mul, smul_eq_mul] using! h.pose.visible.jet.fst.snd.const_smul
      (Budget.bound_base.mpr (AuxJet.near_real ((Near.const 2).mul ht)))
  simpa only [one_mul] using! j.smul (h.rhs_jet hs ht hr hp) (.const k)

end Spot

end Path

/-! ## Radial equation -/

def err (s : Raw) (c : Charge) (p : Pt) :=
  cylC s p - mink - weight 0 16 p • leading c p

variable {A : ℝ} {a : V 3} {s : Raw} {c : Charge}

section

variable {p : Pt}

lemma integrable {F} (hp : Inside A p)
    (hc : ∀ p, Wing.past.domain A p → ContDiffAt ℝ ∞ F p) :
    IntervalIntegrable (advance F p) MeasureTheory.volume 0 1 :=
  (show ContinuousOn (advance F p) (Icc (0 : ℝ) 1) from fun _ ht =>
    ((cd_advance (hc _ (step_domain hp ht))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt).intervalIntegrable_of_Icc
      zero_le_one

variable (h : Sense A a s c)
include h

lemma rhs_cd (hp : Wing.past.domain A p) : ContDiffAt ℝ ∞ (rhs s) p :=
  let hc := (h.works.cd _ hp).self_of_nhds
  (cd_rad.comp p (contDiffAt_fst.snd.prodMk (cd_cylC hc))).clm_apply (cd_cylW hc)

lemma integrate (hp : Inside A p) :
    ∫ θ in (0 : ℝ)..1, advance (rhs s) p θ =
      cylC s p - cylC s ((p.t, 0), p.q) := by
  have d (θ) (ht : θ ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (cylC s ∘ step p) (advance (rhs s) p θ) θ := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd := step_domain hp ht
    have hc := (h.works.cd _ hd).self_of_nhds
    have dx : Entropy.dx (cylC s) (step p θ) = rhs s (step p θ) :=
      sub_eq_zero.mp (residual_zero hc (h.works.full _ hd)).1
    rw [advance, ← dx, Entropy.dx, ← map_smul]
    apply ((cd_cylC hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero]
    have dt : HasDerivAt (fun t => t ^ 2 * p.x) (2 * θ * p.x) θ := by
      simpa using ((hasDerivAt_id' θ).pow 2).mul_const p.x
    exact ((hasDerivAt_const ..).prodMk dt).prodMk (hasDerivAt_const ..)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (integrable hp (fun _ => rhs_cd h))]
  simp [step]

variable [Seeley.Theory]

lemma slope_cd' (hp : Wing.past.domain A p) : ContDiffAt ℝ ∞ (slope c) p :=
  slope_cd h.smooth (small_depth hp).2 hp.2.2

lemma rhsErr_cd (hp : Wing.past.domain A p) : ContDiffAt ℝ ∞ (rhsErr s c) p :=
  (rhs_cd h hp).sub ((cd_weight _ _).smul (slope_cd' h hp))

lemma err_eq (hp : Inside A p) :
    err s c p = scriErr a s c p + ∫ θ in (0 : ℝ)..1, advance (rhsErr s c) p θ := by
  have split (θ) : advance (rhsErr s c) p θ =
      advance (rhs s) p θ - weight 0 16 p • advance (slope c) p θ := by
    rw [advance, rhsErr, smul_sub, smul_comm (2 * θ * p.x)]; rfl
  have flat : (cyl (lk a) ((p.t, 0), p.q)).conn = mink := by
    rw [lk_cyl, approx]; exact (model_scri_data _ _ _ rfl).1
  have hi : IntervalIntegrable (fun θ => weight 0 16 p • advance (slope c) p θ)
      MeasureTheory.volume 0 1 :=
    (integrable hp (fun _ => slope_cd' h)).smul (weight 0 16 p)
  rw [funext split, intervalIntegral.integral_sub
      (integrable hp (fun _ => rhs_cd h)) hi,
    integrate h hp, intervalIntegral.integral_smul, err, leading, smul_add, scriErr,
    connErr, flat, weight_16]
  unfold cylC
  abel

end

open MeasureTheory in
lemma err_jet [Seeley.Theory] [KP.ModelTheory] (h : Sense A a s c)
    (k : ℕ) {p : Hy Pt} {z : Pt} (hp : Spot p z) :
    J k (σ p.t ^ 30) (err s c) p := by
  have j : J k (σ p.t ^ 30)
      (fun y => ∫ θ in (0 : ℝ)..1, advance (rhsErr s c) y θ) p := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have vol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
    have hc (θ : Hy ℝ) (ht : Ev (θ ∈ Icc (0 : ℝ) 1)) :
        Ev (ContDiffAt ℝ k (Function.uncurry (advance (rhsErr s c))) (p, θ)) :=
      ((hp.inside A).and ht).mono fun t =>
        contDiffAt_infty.mp (cd_advance (rhsErr_cd h (step_domain t.1.self_of_nhds t.2))) k
    simpa only [vol, mul_one] using JetAt.setIntegral_compact' (μ := volume)
      (.of_forall (by intro; exact isCompact_Icc)) hc (fun _ => hp.advance_jet h k)
  exact ((h.scri k p hp.far hp.reg).add j).congr
    ((hp.inside A).mono fun t => t.mono fun _ => err_eq h)

/-! ## Cylinder to AP -/

lemma translate (s : Raw) (c : Charge) {r : ℝ} (hr : 0 < r) {y : AP.Pt} (hy : 0 < y.v) :
    ((s (y.zoom r)).zoom r).conn - mink - r⁻¹ • echo c y =
      Conn.zoomL y.v⁻¹ (err s c (place r y)) := by
  rw [err, map_sub, map_sub, cylC, ← State.zoom_conn, cyl_place s hr hy,
    zoom_mink (inv_ne_zero hy.ne'),
    weight_16, Real.exp_neg, place_v hr hy, mul_inv, mul_smul, map_smul]; rfl

variable {r : Hy ℝ} {y₀ : AP.Pt} {y : Hy AP.Pt}
    (hr : Near atTop r) (h₀ : y₀ ∈ ADM.center) (hy : Near (𝓝 y₀) y)

include hr h₀ hy in
lemma raw_jet [Seeley.Theory] [KP.ModelTheory] (h : Sense A a s c) (k : ℕ) :
    J k (r ^ (-1.875 : ℝ))
      (fun z => ((s (z.zoom r)).zoom r).conn - mink - r⁻¹ • echo c z) y := by
  obtain ⟨hv, hx, hq⟩ := center_facts h₀
  have l := hy.map_nhds (continuousAt_fromAP hv)
  have spot : Spot (place r y) (seat (fromAP y₀)) :=
    ⟨(Real.tendsto_log_atTop.comp hr.tendsto).atTop_add l.fst.fst.tendsto,
      ((Near.const _).prodMk l.fst.snd).prodMk l.snd,
      hx, hq, (hy.snd.norm.ev (isOpen_Ioo.mem_nhds h₀.2.2)).mono fun h => Ioo_subset_Icc_self h⟩
  have decay : σ (place r y).t ^ 30 ≲ r ^ (-1.875 : ℝ) :=
    sigma_decay (hr.ev (eventually_ge_atTop 1)) l.fst.fst (by norm_num)
  have cd : ContDiffAt ℝ k (fun z : AP.Pt => Conn.zoomL z.v⁻¹) y₀ :=
    (Conn.contDiffAt_zoomL (inv_ne_zero hv.ne')).comp (f := fun z => z.v⁻¹) y₀
      (contDiffAt_fst.fst.inv hv.ne')
  have je := (err_jet h k spot).pre (r := place r)
    ⟨tick_jet r (.of_near (contDiffAt_fromAP hv) hy)⟩
  have jo := (JetAt.of_near cd hy).clm_apply je (.const k)
  simp only [one_mul] at jo
  apply (J.weaken jo decay).congr
  filter_upwards [hr.ev (eventually_gt_atTop 0), hy.fst.fst.ev (lt_mem_nhds hv)]
    with _ hp hq
  exact (continuousAt_fst.fst.eventually (lt_mem_nhds hq)).mono fun _ => translate s c hp

/-! ## Time offset -/

public def receiver [Seeley.Theory] : Echo where
  conn := echo
  ext := echo_ext
  sch := echo_sch
  smooth hc := echo_joint hc

public lemma hears [Seeley.Theory] [KP.ModelTheory] (h : Sense A a s c) (k : ℕ) (b : ℝ) :
    receiver.Hears k c (s ∘ AP.Pt.shift b) := by
  intro r hr y₀ h₀ y hy
  let d : AP.Pt := ((b, 0), 0)
  have ht : Near (𝓝 0) r⁻¹ := tendsto_inv_atTop_zero.comp hr.tendsto
  have hn : Near (𝓝 y₀) (r⁻¹ • d + y) := by
    simpa only [zero_smul, zero_add] using (ht.smul (Near.const d)).add hy
  have j := (raw_jet hr h₀ hn h k).comp_add_left (r⁻¹ • d)

  have jd : J k r⁻¹ (fun z => (r⁻¹ • d + z) - z) y := by
    simpa only [add_sub_cancel_right, mul_one] using
      (JetAt.const (.const ‖d‖)).const_smul (.refl r⁻¹)
  have hy' : Visible k (fun z => r⁻¹ • d + z) y y₀ :=
    ((Seam.Center.const _).add .id).visible hn
  have je := (hy'.mapSub (Seam.Center.id.visible hy) jd _
    (receiver.cd h.smooth h₀)).const_smul (.refl r⁻¹)
  apply (j.add (J.weaken je (inv_mul_inv_bound hr))).congr
  filter_upwards [hr.ev (eventually_gt_atTop 0)] with _ hp
  refine .of_forall fun z => ?_
  have e : (AP.Pt.zoom r z).shift b = AP.Pt.zoom r (r⁻¹ • d + z) := by
    simp [AP.Pt.zoom, AP.Pt.shift, AP.Pt.v, AP.Pt.w, d,
      mul_add, mul_inv_cancel_left₀ hp.ne', add_comm]
  simp only [Function.comp_apply, e, receiver, smul_sub, sub_add_sub_cancel]

end Radial

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
