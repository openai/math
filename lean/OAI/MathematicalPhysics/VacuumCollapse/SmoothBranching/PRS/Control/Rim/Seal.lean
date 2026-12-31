module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.RimSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Valve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Thin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CenteredProfile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Closing the gauge constraints

Gauge closure for the limiting exterior film. See
PRS III.E.

Part I (Station): chamber estimates and sampling.

Using `Rim.Thin` (oscillatory constraints). Here we make the passage
from a chamber profile, its trace data and a negligible Bianchi residual
to negligible gauge error in a collar of the interface.

In particular the spherical seam is timelike in the conormal direction,
the wave principal coefficient changed little there even after focusing,
and the actual metric normal can be frozen for the argument of the thin
slab lemma. We can work all the way out to a shifted interface (at radius
0.130 instead of 0.125), as used for response profiles.

Milestones:
* `Temp.out` applies Thin in a warmed chamber with spherical seam.
* `Temp.finish` allows recovering Cartesian jets.
* `Roll`, `Focus` and `Detector` for sampling arguments.
* `Roll.scan`: scanning on a thin halo to recover a profile
  from the evaluated field.
* `Detector.listen` and `detect` replace by the angular mean,
  e.g. for actuator sensors.
* `Temp.launch` converts Cartesian seam data to chamber data.
* `Calyx.close` is the nonlinear closing argument: after sensor
  acquisition, gauge error negligible, then Einstein residual negligible.
* `Calyx.free` is the one-sided tangent closing argument through
  negligible gauge error at the rim (not through the force region).
* `jnorm_cost` and `wing_cost` for transferring trace/phase information
  to the chamber.

Part II (Exposure): apply to the WKB scheme, proving `SealAPI`.

* `Recovery` is a transfer back to the profile.
* `Pose` sets the stage for the final exposure. In
  particular we show the phase satisfies a suitable null estimate
  after decoding.
* `Pose.focus`, `Pose.fire`: setting up the chamber profile.
* `Closed`: full closure consequences in nonlinear problem.
* `expose`: assembling; also includes free and peek.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Seal

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

/-! ## Part I: Station -/

section
open SmoothBranching.Extensions

open Ultra Stab.Laser _root_.Set _root_.Filter Cyl House Boiler WJ
open Render (VField divert)
open scoped Real Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "lv" => Budget.level 1

/-- Chamber locations of interest. -/
def Band (x : Hy X) : Prop := Ev (rad (sp x) ∈ Icc 0.120 0.132)

def Seam (r : ℝ) (x : Hy X) : Prop := Ev (rad (sp x) = r)

def Radius (r : ℝ) : Prop := r ∈ Icc 0.125 0.13

/-- Profile and interface conditions for a gauge error. -/
structure Launch (s : Scale) (b : Bool) (r : ℝ) (G : Hy Fabric) (c : Hy VField)
    (φ : Hy (X → ℝ)) (C : Hy (X × ℝ → X)) : Prop where
  phase {x : Hy X} : Band x → AllJetAt s.sub 1 φ x
  jet {x : Hy X} : Band x → ∀ θ : Hy ℝ, AllJetAt s.sub 1 C (x, θ)
  per {x : Hy X} : Band x →
    Ev (∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => C (y, θ)) (2*π))
  null {x : Hy X} : Band x →
    (1 ≲[s.sub] ‖grad φ x‖) ∧ (symb (outA b G x) (grad φ x) ≲[s.sub] s.K⁻¹) ∨
      Ev (∀ᶠ y in 𝓝 x, ∀ t u, C (y, t) = C (y, u))
  release {x : Hy X} : Band x →
    Ev (Thin.field s.K φ C =ᶠ[𝓝 x] lensCov (putAt b) c)
  trace {x : Hy X} : Seam r x → ∀ θ : Hy ℝ, ‖C (x, θ)‖ ≺[s.poly] 1
  trace_mean {x : Hy X} : Seam r x →
    ‖fderiv ℝ (fun y => circleMean (fun θ => C (y, θ))) x‖ ≺[s.poly] 1

/-- Wave property in halos of width `s.a`. -/
def Balance (s : Scale) (b : Bool) (r : ℝ) (d : Hy VField) (G : Hy Fabric) (c : Hy VField) :=
  ∀ {o x : Hy X}, Seam r o → ‖x-o‖ ≲[s.sub] s.a →
    ‖divert G (cut d G c) (putAt b x)‖ ≺[s.poly] 1

/-- Vanishing in thinner halos of width `s.a²`. -/
def Out (s : Scale) (b : Bool) (r : ℝ) (c : Hy VField) :=
  ∀ {o x : Hy X}, Seam r o → ‖x-o‖ ≲[s.sub] s.a^2 →
    ‖lensCov (putAt b) c x‖ ≺[s.poly] 1

local notation "Weights" => Bool → Hy (X → ℝ)

/-- Station and focused metric assumptions. -/
structure Temp (D : Desk) (G : Hy Fabric) (R : Weights) : Prop where
  report : D.Report
  stock : D.Stock
  weight : D.WeightOK R
  gust : D.Gust G R
  pantry : Pantry D
  sealed : Sealed D R G

variable {D : Desk} {G : Hy Fabric} {R : Weights}

lemma temp [WeatherAPI] [PlateAPI] [SnowAPI] (hr : D.RawOK) (hs : D.Stock)
    (hw : D.WeightOK R) (hg : D.Gust G R) : Temp D G R :=
  ⟨hr.report, hs, hw, hg, PlateAPI.pantry hr,
    (SnowAPI.winter hr hs).low hw hg.toGustLow ((hg.poly 500000).tiny_isCd)⟩

def Temp.scale (h : Temp D G R) : Scale where
  K := D.K
  huge := h.report.rawOK.huge.of_level (Nat.zero_le _)

lemma Temp.level (h : Temp D G R) : lv ≤ h.scale.sub :=
  (Budget.level_le_subpow 1 D.K).trans (h.report.rawOK.huge.subpow_anti (Nat.zero_le _))

lemma Temp.film (h : Temp D G R) : D.Film h.scale.poly G := h.report.gust h.gust

variable {s : Scale} {b : Bool} {r : ℝ} {x y o : Hy X}

lemma radius_run : Radius 0.125 := by norm_num [Radius, mem_Icc]
lemma radius_free : Radius 0.13 := by norm_num [Radius, mem_Icc]

lemma Radius.pos (h : Radius r) : 0 < r := lt_of_lt_of_le (by norm_num) h.1

lemma Seam.band (ho : Seam r o) (hr : Radius r) : Band o :=
  Ev.mono ho fun e => e.symm ▸
    (show r ∈ Icc 0.120 0.132 from ⟨le_trans (by norm_num) hr.1, hr.2.trans (by norm_num)⟩)

lemma rad_small (h : ‖x-y‖ ≺ 1) :
    rad (sp x) - rad (sp y) ≺ 1 := by
  have e : Ev (|rad (sp x) - rad (sp y)| ≤ Real.sqrt (3 : ℕ) * ‖x-y‖) :=
    .of_forall ((abs_rad_sub_rad_le ..).trans ((rad_le _).trans
      (mul_le_mul_of_nonneg_left (norm_sp_le (x-y)) (Real.sqrt_nonneg _))))
  ugrow [h, e]

lemma Seam.near (ho : Seam r o) (hr : Radius r) (hx : ‖x-o‖ ≲[s.sub] s.a) : Band x := by
  have h := rad_small (hx.trans_strict s.a_sub).strict
  filter_upwards [ho, h.lt_mul (by norm_num : (0 : ℝ) < 0.002)] with _ e d
  rw [e, abs_one, mul_one, abs_lt] at d
  constructor
  · linarith [d.1, hr.1]
  · linarith [d.2, hr.2]

lemma Band.disk (hx : Band x) : Ev (rad (sp x) ≤ 0.138) :=
  Ev.mono hx fun e => e.2.trans (by norm_num)

lemma Band.field (hx : Band x) : Desk.fieldOfView x :=
  hx.disk.mono fun e => e.trans (by norm_num)

lemma Band.floor (hx : Band x) (hw : D.WeightOK R) (b : Bool) : 1 ≲[lv] R b x :=
  hw.floor b x (Ev.mono hx fun e =>
    ⟨le_trans (by norm_num) e.1, (norm_le_rad _).trans (e.2.trans (by norm_num))⟩)

/-! ## Seam defining function and conormal -/

def level (r : ℝ) (x : X) := (2 : ℝ)⁻¹ * (r^2 - (sp x ⬝ᵥ sp x))

def con (x : X) := -(tx 0 (sp x))

lemma level_zero (hr : Radius r) (x : X) :
    level r x = 0 ↔ rad (sp x) = r := by
  rw [level, mul_eq_zero_iff_left (by norm_num), sub_eq_zero, ← rad_sq,
    sq_eq_sq₀ hr.pos.le (rad_nonneg _), eq_comm]

lemma d_level (r : ℝ) (x v : X) :
    fderiv ℝ (level r) x v = con x ⬝ᵥ v := by
  have d := spCLM 3 |>.hasFDerivAt (x := x)
  have h := (((isBoundedBilinearMap_dotProduct.hasFDerivAt _).comp x (d.prodMk d)).const_sub
    (r^2)).const_mul ((2 : ℝ)⁻¹)
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  change 2⁻¹ * (- ((sp x ⬝ᵥ sp v) + (sp v ⬝ᵥ sp x))) = _
  have e : tx 0 (sp x) ⬝ᵥ v = sp x ⬝ᵥ sp v := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [tx, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    rfl
  rw [dotProduct_comm (sp v), con, neg_dotProduct, e]
  ring

lemma Band.level (hx : Band x) (r : ℝ) {p : Budget} : AllJetAt p 1 (Seal.level r) x := by
  have h : AllJetAt p 1 sp x := .of_clm (L := spCLM 3) (.const _)
    (.of_le (.of_forall (norm_nonneg _))
      (Ev.mono hx fun e => (norm_le_rad _).trans (e.2.trans (by norm_num))))
  have hd : AllJetAt p 1 (fun y => sp y ⬝ᵥ sp y) x := by
    simpa only [one_mul] using! h.bilinear dotProductB h
  have ht := AllJetAt.const (c := r^2) (.const _) |>.sub hd
  simpa only [one_mul] using! (AllJetAt.const (c := (2 : ℝ)⁻¹) (.const _)).mul ht

lemma cont_con : Continuous con :=
  (continuous_const.tx continuous_sp).neg

lemma con_dist (x y : X) : ‖con x - con y‖ ≤ ‖x-y‖ := by
  rw [con, con, neg_sub_neg, norm_sub_rev, ← tx_sub, ← sp_sub, norm_tx]
  simpa using norm_sp_le (x-y)

/-! ## Timelike margin -/

/-- A principal matrix and conormal with margin for the wave equation. -/
def Sharp (A : Hy M) (n : Hy X) : Prop :=
  ∃ (A' : Hy M) (n' : Hy X), NearStd 1 A' A ∧ NearStd 1 n' n ∧
    Ev (Lorentz A' ∧ bil A' n' n' < 0)

open EAlg.Reduced in
lemma inward {g : Fabric} {x : X} (hs : Sliced (gout b g x))
    (hp : (Cone.ofSlice (gout b g x)).temporal (con x)) :
    Lorentz (outA b g x) ∧ bil (outA b g x) (con x) (con x) < 0 := by
  refine ⟨(good_encode hs).goodA.1, ?_⟩
  rw [outA, psym_decode, outU, decode_encode_sliced hs, smul_bil]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (neg_pos.mpr hs.inv_neg))
    (hs.good.temporal_bil_neg hp)

lemma Band.shadow (hx : Band x) (v : D.View x y) : Band y := by
  obtain ⟨j, m⟩ := v.phase
  have n := m.map_const (continuous_rad.comp continuous_sp)
  simp only [Function.comp_apply, sp_add, sp_tx, add_zero] at n
  by_contra h
  have k := n.ev (.const (· ∉ Icc 0.120 0.132))
    ((ev_not.mpr h).mono fun e => isClosed_Icc.isOpen_compl.mem_nhds e)
  exact ev_not.mp k hx

open EAlg.Reduced in
lemma Temp.sharp (h : Temp D G R) (b : Bool) (hx : Band x) :
    Sharp (outA b G x) (con x) := by
  obtain ⟨y, v⟩ := h.report.view hx.field
  have hy := hx.shadow v
  have hs : Ev (Sliced (gout b D.raw y)) :=
    filter_all _ => (¡h.report.rawOK.slice_raw) _ _ ¡v.hz
  refine ⟨outA b D.raw y, con y, (h.film.U v b).map (.const psym) ?_, ?_, ?_⟩
  · exact hs.mono fun e =>
      (psym_cd (n := 0) contDiffAt_id (good_encode e)).continuousAt
  · obtain ⟨j, m⟩ := v.phase
    simpa only [con, sp_add, sp_tx, add_zero] using m.map_const cont_con
  · filter_upwards [hs, hy, h.stock 0] with _ s y t
    exact inward s (t.inward b _ ⟨le_trans (by norm_num) y.1, y.2.trans (by norm_num)⟩)

open EAlg.Reduced in
lemma Temp.sym (h : Temp D G R) (b : Bool) (hx : Band x) : Ev (outA b G x).IsSymm :=
  filter_all _ => (good_encode ((¡h.film.slice) b _ ¡hx.field)).goodA.1.isSymm

lemma symb_bil (A : M) (v : X) : symb A v = bil A v v := by
  simp only [symb, boxJet, bil, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  simp only [mul_left_comm]

lemma near_bil {A B : Hy M} {a b c d : Hy X} (h : NearStd 1 A B)
    (i : NearStd 1 a b) (j : NearStd 1 c d) :
    NearStd 1 (bil A a c) (bil B b d) :=
  (h.prod (i.prod j)).map_const (continuous_fst.bil continuous_snd.fst continuous_snd.snd)

namespace Sharp

variable {A : Hy M} {n : Hy X} (h : Sharp A n)
include h

lemma mat : ‖A‖ ≲[lv] 1 := by
  obtain ⟨_, _, f, _⟩ := h
  exact f.bound_norm

lemma norm : ‖n‖ ≲[lv] 1 := by
  obtain ⟨_, _, -, g, _⟩ := h
  exact g.bound_norm

lemma width : 1 ≲[lv] bil A n n := by
  obtain ⟨_, _, f, g, t⟩ := h
  exact ((near_bil f g g).order_one (t.mono fun e => e.2.ne)).2

lemma transv {p : Budget} (l : lv ≤ p) {v : Hy X}
    (hv : 1 ≲[p] ‖v‖) (null : symb A v ≺[p] 1) :
    1 ≲[p] bil A v n := by
  let u : Hy X := ‖v‖⁻¹ • v
  have hz : Ev (u ∈ Metric.sphere (0 : X) 1) := by
    filter_upwards [hv.nz (.of_forall one_ne_zero)] with _ e
    rw [Metric.mem_sphere, dist_zero_right]
    simp [u, norm_smul, e]
  obtain ⟨B, m, f, g, t⟩ := h
  obtain ⟨q, sq, qr⟩ := NearStd.of_compact (k := 1) (.const _)
    (.of_forall (fun [_] => isCompact_sphere ..)) hz
  have hnull : Ev (bil B q q = 0) := by
    by_contra hn
    have neq : Ev (bil B q q ≠ 0) := ev_not.mpr hn
    have low := ((near_bil f qr qr).order_one neq).2.mono l
    simp only [u, bil_smul_smul] at low
    apply null
    simp only [symb_bil]
    ugrow [hv, low]
  have nz : Ev (bil B q m ≠ 0) := by
    filter_upwards [t, hnull, sq] with _ t e s
    rw [t.1.bil_comm]
    apply t.1.bil_ne t.2 e.le
    intro h
    rw [Metric.mem_sphere, h, dist_self] at s
    exact zero_ne_one s
  have low := ((near_bil f qr g).order_one nz).2.mono l
  simp only [u, bil_smul_left] at low
  ugrow [hv, low]

end Sharp

/-! ## Coefficient estimates -/

variable {p : Budget}

section Linear

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup J] [NormedSpace ℝ J]

-- As in `fder_est` in the laser energy method

lemma grad_cost (f : Hy (X → E)) (x : Hy X) : ‖grad f x‖ ≐[p] ‖fderiv ℝ f x‖ := by
  have e : Ev (‖fderiv ℝ f x‖ ≤ Fintype.card (Fin 4) * ‖grad f x‖) := by
    refine .of_forall ((norm_fderiv_le_sum_pd ..).trans ?_)
    simpa using! Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_le_pi_norm (grad f x) i
  exact ⟨.of_le (.of_forall (norm_nonneg _))
    (.of_forall (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun i => norm_pd_le i f x)),
    .norm_of_le e ((Budget.Bound.const _).mul_left .rfl)⟩

lemma bilinear_cost (L : E →L[ℝ] F →L[ℝ] J) (u : Hy E) (v : Hy F) :
    ‖L u v‖ ≲[p] ‖u‖ * ‖v‖ :=
  .norm_of_le (.of_forall (L.le_opNorm₂ ..)) (((Budget.Bound.const _).mul_left .rfl).mul .rfl)

lemma bill_jet {P : Hy ℕ} {f : Hy (X → E)} (h : Bill p P f) (x : Hy X) :
    AllJetAt p 1 f x :=
  fun k => ⟨(h.clear k).mono (fun e => e.cd.contDiffAt), h.jets k x⟩

end Linear

lemma mv_cost {m n : Type} [Fintype m] [Fintype n] (A : Hy (Matrix m n ℝ)) (v : Hy (n → ℝ)) :
    ‖A *ᵥ v‖ ≲[p] ‖A‖ * ‖v‖ :=
  bilinear_cost mulVecB A v

lemma snap {v w : Hy ℝ} (hw : 1 ≲[p] w) (close : ‖v-w‖ ≺[p] 1) : 1 ≲[p] v := by
  by_contra h
  simp only [Real.norm_eq_abs] at close
  have g : v - w ≺[p] 1 := by ugrow [close]
  have t : w ≺[p] 1 := by simpa using Budget.StrictBound.sub h g
  exact t hw

lemma Band.a_near (hx : Band x) (b : Bool) (G : Hy Fabric) :
    Ev (aof b G =ᶠ[𝓝 x] outA b G) :=
  hx.disk.mono fun e =>
    (torU_near b G (e.trans (by norm_num))).mono (fun _ he => congrArg EAlg.Reduced.psym he)

namespace Temp

variable (h : Temp D G R)
include h

lemma transfer {E : Type} [NormedAddCommGroup E] {f₀ f : Hy (X → E)}
    (m : Storm.Slips 1 D.K (R b) f₀ f)
    (hx : Band x) (bound : ‖f₀ x‖ ≲[lv] 1) : ‖f x‖ ≲[lv] 1 := by
  obtain ⟨g, t⟩ := m
  have d : ‖f x - g x‖ ≲[lv] 1 := by
    ugrow [((t x).2.antitone (Budget.level_le_subpow 1 _)).bound, hx.floor h.weight b]
  simpa only [sub_add_cancel] using d.norm_add ((t x).1.bound.norm_add bound)

open Storm in
lemma quad_grad (b : Bool) (hx : Band x) : ‖fderiv ℝ (outA b G) x‖ ≲[lv] 1 := by
  refine Thin.budget_eq ((hx.a_near b G).mono fun e => e.symm.fderiv_eq) ?_
  have m := (h.sealed.across b).a.grad
  unfold canyonA at m
  simp only [Ground.uncurry_curry, Cof_a] at m
  exact (grad_cost _ _).2.trans (h.transfer m hx ((grad_cost _ _).1.trans
    (bill_jet (h.pantry.raw.a b) x).fderiv.val))

lemma principal (b : Bool) (hr : Radius r) (ho : Seam r o) (hx : ‖x-o‖ ≲[h.scale.sub] h.scale.a) :
    ‖outA b G x - outA b G o‖ ≲[h.scale.sub] h.scale.a := by
  simpa only [one_mul] using move_cost hx fun _ z =>
    let t := ho.near hr z
    ⟨jet_diff (h.film.A b t.field), (h.quad_grad b t).mono h.level⟩

open Storm in
lemma lower_coeff (b : Bool) (hx : Band x) :
    (‖(Cof b G D.d x).b‖ ≲[lv] 1) ∧ (‖(Cof b G D.d x).c‖ ≲[lv] 1) := by
  have raw := (bill_jet (h.pantry.raw.c b) x).val
  have m := (h.sealed.across b).b
  have n := (h.sealed.across b).c
  unfold canyonB at m
  unfold canyonC at n
  simp only [Ground.uncurry_curry] at m n
  exact ⟨h.transfer m hx (.norm_of_le (.of_forall ((norm_fst_le _).trans (norm_snd_le _))) raw),
    h.transfer n hx (.norm_of_le (.of_forall ((norm_snd_le _).trans (norm_snd_le _))) raw)⟩

lemma lower_cost (b : Bool) (hx : Band x) (z : Hy (Jet1 X)) :
    ‖(Cof b G D.d x).lower z‖ ≲[lv] ‖z‖ := by
  obtain ⟨m, n⟩ := h.lower_coeff b hx
  refine .norm_add (Thin.sum_budget fun i => (mv_cost _ _).trans ?_) ((mv_cost _ _).trans ?_)
  · exact (Budget.Bound.norm_of_le (.of_forall (norm_le_pi_norm _ i)) m).mul_left
      (.of_le (.of_forall (norm_nonneg _))
        (.of_forall ((norm_le_pi_norm _ i).trans (norm_snd_le _))))
  · exact n.mul_left (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le _)))

/-- The wave inequality in Thin follows from Bianchi balance. -/
lemma wave [Brick.Valve] {c : Hy VField} (hc : CdPoly D.K c) (hx : Band x)
    (low : ‖divert G (cut D.d G c) (putAt b x)‖ ≺[h.scale.poly] 1)
    {f : Hy VField} (e : Ev (f =ᶠ[𝓝 x] lensCov (putAt b) c))
    {A : Hy ℝ} (lo : 1 ≲[h.scale.poly] A) (small : ‖j1 f x‖ ≲[h.scale.sub] A) :
    ‖boxJet (outA b G x) (hess f x)‖ ≲[h.scale.sub] A := by
  have Q := (Brick.Valve.Q_all h.report.rawOK h.film.level h.film.near h.film.cost b hx.field).1
  have rhs : ‖-(Brick.matrixQ b G x *ᵥ divert G (cut D.d G c) (putAt b x))‖ ≲[h.scale.sub] A := by
    simp only [norm_neg]
    apply test_of_negl _ lo
    exact (mv_cost _ _).trans_strict (by ugrow [Q.val, low])
  refine Thin.budget_eq ?_ (rhs.norm_sub (((h.lower_cost b hx _).mono h.level).trans small))
  filter_upwards [hx.disk, hx.a_near b G, e, hc.isCd 2, h.gust.poly.isCd 2, h.report.rawOK.cd_d,
    h.film.good, h.film.slice] with _ hx m e hc hg hd g s
  rw [Brick.Valve.map g s hg (hd.of_le (by decide)) hc b hx,
    ← j2_congr e, LC.resid, neg_neg, Cof_a, m.self_of_nhds]
  exact (add_sub_cancel_right ..).symm

end Temp

/-! ## Passage to the thin slab -/

def up (b : Bool) (g : Fabric) (x : X) := outA b g x *ᵥ con x

lemma move_dir {u v : Hy X} {L : Hy (X →L[ℝ] ℝ)} (close : ‖u-v‖ ≺[p] 1)
    (hL : ‖L‖ ≲[p] 1) (hu : 1 ≲[p] L u) : 1 ≲[p] L v := by
  apply snap hu
  simp only [← map_sub]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (ContinuousLinearMap.le_opNorm ..))).trans_strict
    (by ugrow [close.norm_gap_symm, hL])

namespace Temp

variable (h : Temp D G R)

lemma up_bound (b : Bool) (hx : Band x) :
    ‖up b G x‖ ≲[h.scale.sub] 1 :=
  let k := h.sharp b hx
  ((mv_cost _ _).trans (k.mat.mul_left k.norm)).mono h.level

lemma up_freeze (b : Bool) (hr : Radius r) (ho : Seam r o) (hx : ‖x-o‖ ≲[h.scale.sub] h.scale.a) :
    ‖up b G x - up b G o‖ ≲[h.scale.sub] h.scale.a := by
  have k := h.sharp b (ho.band hr)
  refine .norm_gap_trans (g := outA b G o *ᵥ con x) ?_ ?_
  · simp only [up, ← Matrix.sub_mulVec]
    exact (mv_cost _ _).trans ((h.principal b hr ho hx).mul_right
      ((h.sharp b (ho.near hr hx)).norm.mono h.level))
  · simp only [up, ← Matrix.mulVec_sub]
    exact (mv_cost _ _).trans ((k.mat.mono h.level).mul_left
      (.norm_of_le (.of_forall (con_dist ..)) hx))

variable {c : Hy VField} {φ : Hy (X → ℝ)} {C : Hy (X × ℝ → X)}

/-- Vanishing of gauge error in thin halos of the seam. -/
theorem out [Brick.Valve] (hr : Radius r) (hc : CdPoly D.K c)
    (w : Balance h.scale b r D.d G c) (l : Launch h.scale b r G c φ C) :
    Out h.scale b r c := by
  intro o z ho hz
  let s : Thin.Scene X :=
    { σ := Seal.level r
      o := o
      e := up b G o
      A := outA b G
      φ := φ
      C := C
      P := 1 }
  have band {x : Hy X} (hx : Thin.Halo h.scale s x) : Band x := ho.near hr hx
  have f {x : Hy X} (hx : Thin.Halo h.scale s x) :
      ‖up b G x - s.e‖ ≲[h.scale.sub] h.scale.a := h.up_freeze b hr ho hx
  have seam {x : Hy X} (e : Ev (s.σ x = 0)) : Seam r x :=
    e.mono fun k => (level_zero hr _).mp k
  have setting : Thin.Setting h.scale s :=
    { poor := Budget.Bound.rfl
      dir := h.up_bound b (ho.band hr)
      level := fun hx => (band hx).level r
      mat := fun hx => (h.sharp b (band hx)).mat.mono h.level
      sym := fun hx => h.sym b (band hx)
      normal := by
        intro x hx j
        refine .trans (.of_abs_le ?_) (f hx)
        filter_upwards [h.sym b (band hx)] with _ sym
        have eq : fderiv ℝ s.σ x (fun i => s.A x i j) = up b G x j := by
          change fderiv ℝ (Seal.level r) x (fun i => outA b G x i j) = _
          rw [d_level, dotProduct_comm]
          rw [show (fun i => outA b G x i j) = outA b G x j from funext fun i => sym.apply j i]
          rfl
        rw [eq, abs_of_nonneg (norm_nonneg _)]
        exact norm_le_pi_norm (up b G x - s.e) j
      crosses := by
        intro x hx
        refine move_dir ((f hx).trans_strict h.scale.a_sub) ((band hx).level r).fderiv.val ?_
        simp only [s, d_level]
        exact (h.sharp b (band hx)).width.mono h.level
      phase := fun hx => l.phase (band hx)
      jet := fun hx => l.jet (band hx)
      per := fun hx => l.per (band hx)
      activity := by
        intro x hx
        rcases l.null (band hx) with ⟨grad, null⟩ | quiet
        · refine .inl ⟨move_dir ((f hx).trans_strict h.scale.a_sub)
            (l.phase (band hx)).fderiv.val ?_, null⟩
          simp only [← grad_dot]
          exact (h.sharp b (band hx)).transv h.level grad
            (null.trans_strict (by ugrow [h.scale.K_sub]))
        · exact .inr quiet
      wave := fun hx => h.wave hc (band hx) (w ho hx) (l.release (band hx))
      trace := fun _ e => l.trace (seam e)
      trace_mean := fun _ e => l.trace_mean (seam e) }
  have origin : Thin.Slab h.scale s o :=
    ⟨Budget.Bound.norm_gap_self,
      (Budget.Bound.of_ev_eq (Ev.mono ho fun e => (level_zero hr _).mpr e)).trans .zero⟩
  have n := setting.move origin hz
  exact Budget.Bound.trans_strict
    (.norm_ev_eq ((l.release (band n.1)).mono fun e => e.self_of_nhds.symm))
    (setting.faint n (h.scale.K * φ z))

end Temp

/-! ## Sampling a chamber profile

The other local ingredient in the seam argument is replacement by angular
mean under a smooth detector test. This does not require solving any wave
equation.
-/

open MeasureTheory

section Sampling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local behavior of a chamber profile at any point of interest.
Notation: chamber error `e`, circle mean `m`, full chamber profile `C`.
Away from active rays, where the phase could degenerate, there are no
oscillations in `C`. -/
structure Roll (s : Scale) (φ : Hy (X → ℝ)) (e m : Hy (X → E))
    (C : Hy (X × ℝ → E)) (x : Hy X) : Prop where
  phase : AllJetAt s.sub 1 φ x
  fast : ∀ θ : Hy ℝ, AllJetAt s.sub 1 C (x, θ)
  slow : AllJetAt s.sub 1 m x
  read : Ev (e =ᶠ[𝓝 x] fun y => C (y, s.K * φ y))
  per : Ev (∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => C (y, θ)) (2*π))
  mean : Ev (m =ᶠ[𝓝 x] fun y => circleMean (fun θ => C (y, θ)))
  pulse : (1 ≲[s.sub] ‖grad φ x‖) ∨ Ev (∀ᶠ y in 𝓝 x, ∀ t u, C (y,t) = C (y,u))

variable {φ : Hy (X → ℝ)} {e m : Hy (X → E)} {C : Hy (X × ℝ → E)}

lemma Roll.scan (h : ∀ y : Hy X, ‖y-x‖ ≲[s.sub] s.a^2 →
    Roll s φ e m C y ∧ ‖e y‖ ≺[s.poly] 1) (θ : Hy ℝ) : ‖C (x, θ)‖ ≺[s.poly] 1 := by
  have k : Scannable s 1 (fun y => ‖y-x‖ ≲[s.sub] s.a^2) φ C :=
    { thick := fun a b => b.norm_gap_trans a
      phase := fun hy => (h _ hy).1.phase
      jet := fun _ hy => (h _ hy).1.fast _
      per := fun hy => (h _ hy).1.per.mono fun g => g.self_of_nhds
      either := by
        intro y hy
        have r := (h y hy).1
        rcases r.pulse with p | q
        · left
          refine ⟨grad φ y, (grad_cost _ _).1.trans r.phase.fderiv.val, ?_⟩
          have low := p.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _)))
          simp only [← grad_dot, ← rad_sq]
          ugrow [low]
        · exact .inr (q.mono fun f => f.self_of_nhds) }
  refine k.recover_negl (fun y hy => Budget.Bound.trans_strict (.norm_ev_eq ?_) (h y hy).2)
    Budget.Bound.rfl θ Budget.Bound.norm_gap_self
  exact (h _ hy).1.read.mono fun g => g.self_of_nhds.symm

lemma Roll.mean_faint (h : Roll s φ e m C x)
    (k : ∀ θ : Hy ℝ, ‖C (x, θ)‖ ≺[s.poly] 1) :
    ‖m x‖ ≺[s.poly] 1 :=
  negl_of_test fun _ lo =>
    Thin.budget_eq (h.mean.mono fun g => g.self_of_nhds)
      (Thin.circle_budget fun t _ => test_of_negl (k t) lo)

lemma Roll.shift {v : Hy X} (h : Roll s φ e m C (v+x)) :
    Roll s (fun y => φ (v+y)) (fun y => e (v+y)) (fun y => m (v+y))
      (fun y => C (v+y.1, y.2)) x := by
  have t : Ev (Tendsto (fun y => v+y) (𝓝 x) (𝓝 (v+x))) :=
    .of_forall fun [_] => (continuous_const.add continuous_id').continuousAt
  refine ⟨h.phase.comp_add_left v, fun θ => ?_, h.slow.comp_add_left v,
    filter_all _ => (¡t).eventually ¡h.read,
    filter_all _ => (¡t).eventually ¡h.per,
    filter_all _ => (¡t).eventually ¡h.mean, ?_⟩
  · have a : AllJetAt s.sub 1 C ((v, 0) + (x, θ)) := by
      simpa only [Prod.mk_add_mk, zero_add] using h.fast θ
    have eq (w : X) (y : X × ℝ) : (w,(0:ℝ)) + y = (w+y.1, y.2) :=
      Prod.ext rfl (zero_add _)
    simpa only [eq] using a.comp_add_left (v,0)
  · rcases h.pulse with p | q
    · left
      refine p.trans (.norm_ev_eq (.of_forall ?_))
      intro _
      funext i
      simp only [grad, pd, fderiv_comp_add_left]
    · exact .inr (filter_all _ => (¡t).eventually ¡q)

lemma Roll.angle (h : Roll s φ e m C x) : Ev (Continuous (fun θ => C (x, θ))) := by
  have k : Ev (∀ θ, ContinuousAt C (x, θ)) :=
    ev_forall.mpr fun θ => (jet_diff (h.fast θ)).mono fun d => d.continuousAt
  exact k.mono fun c => continuous_iff_continuousAt.mpr fun θ =>
    (c θ).comp (continuousAt_const.prodMk_nhds continuousAt_id)

/-- Smooth detector on a compact part of the chamber. -/
structure Detector (s : Scale) (φ : Hy (X → ℝ)) (e m : Hy (X → E))
    (C : Hy (X × ℝ → E)) (S : Hy (Set X)) (τ : Hy (X → E →L[ℝ] ℝ)) : Prop where
  compact : Ev (IsCompact S)
  vol : volume.real S ≲[s.sub] 1
  supp : Ev (Function.support τ ⊆ S)
  jet {x : Hy X} : Ev (x ∈ S) → AllJetAt s.sub 1 τ x
  roll {x : Hy X} : Ev (x ∈ S) → Roll s φ e m C x

lemma weaken (θ : Hy ℝ) (h : AllJetAt p 1 m x) :
    AllJetAt p 1 (fun y => m y.1) (x,θ) :=
  h.comp_centered (f := fun y : X × ℝ => y.1) ((center_jet p (x, θ)).fst)

namespace Detector

def screen (m : X → E) (C : X × ℝ → E) (τ : X → E →L[ℝ] ℝ) (x : X) (θ : ℝ) :=
  τ x (C (x, θ) - m x)

variable {S : Hy (Set X)} {τ : Hy (X → E →L[ℝ] ℝ)} (h : Detector s φ e m C S τ)
include h

lemma outside (hx : Ev (x ∉ S)) : Ev (τ x = 0) :=
  filter_all _ => by_contra fun a => (¡hx) ((¡h.supp) a)

lemma footprint : Ev (tsupport (screen m C τ) ⊆ S) := by
  filter_upwards [h.compact, h.supp] with _ c t
  exact closure_minimal (fun x hx => t (fun e => hx (funext fun θ => by
    rw [screen, e]; rfl))) c.isClosed

lemma smooth (hx : Ev (x ∈ S)) (θ : Hy ℝ) :
    AllJetAt s.sub 1 (Function.uncurry (screen m C τ)) (x, θ) := by
  have g := h.roll hx
  simpa only [one_mul] using! (weaken θ (h.jet hx)).clm_apply
    ((g.fast θ).sub (weaken θ g.slow))

lemma read : Ev (∀ x, τ x (e x - m x) = screen m C τ x (s.K * φ x)) := by
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Ev (x ∈ S)
  · exact filter_all _ => by rw [(¡(h.roll hx).read).self_of_nhds]; rfl
  exact filter_all _ => by rw [screen, ¡(h.outside (ev_not.mpr hx))]; rfl

lemma integrable : Ev (Integrable fun x => τ x (e x - m x)) := by
  have r : Ev (∀ x ∈ S, ContinuousAt (fun y => screen m C τ y (s.K * φ y)) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      filter_all _ =>
        (¡(jet_diff (h.smooth hx (s.K * φ x)))).continuousAt.comp
          (f := fun y => (y,s.K * φ y))
          (continuousAt_id.prodMk_nhds (continuousAt_const.mul
            (¡(jet_diff (h.roll hx).phase)).continuousAt))
  filter_upwards [r, h.read, h.compact, h.footprint] with _ r e c t
  simp only [e]
  have out (x : X) (hx : x ∉ S) : screen m C τ x (s.K * φ x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@t x) hx)]
    rfl
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x => ?_)
    (.of_support_subset_isCompact c fun x hx => by_contra fun g => hx (out x g))
  by_cases hx : x ∈ S
  · exact r x hx
  refine continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
  filter_upwards [c.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact out y hy

variable [CompleteSpace E]

lemma centered : Ev (CenteredProfile (tsupport (screen m C τ)) (screen m C τ)) := by
  have k : Ev (∀ x,
      Function.Periodic (screen m C τ x) (2*π) ∧ circleMean (screen m C τ x) = 0) := by
    refine ev_forall.mpr fun x => ?_
    by_cases hx : Ev (x ∈ S)
    · have g := h.roll hx
      filter_upwards [g.per, g.angle, g.mean] with _ p c a
      refine ⟨fun θ => ?_, ?_⟩
      · exact congrArg (fun v => τ x (v-m x)) (p.self_of_nhds θ)
      · have k := circleMean_sub c (continuous_const (y := m x))
        have z : circleMean (fun θ => C (x,θ) - m x) = 0 :=
          k.trans (sub_eq_zero.mpr (a.self_of_nhds.symm.trans (circleMean_const _).symm))
        refine (circleMean_clm (τ x) (f := fun θ => C (x,θ) - m x)
          (c.sub continuous_const)).trans ?_
        rw [z, map_zero]
    · filter_upwards [h.outside (ev_not.mpr hx)] with _ z
      rw [show screen m C τ x = fun _ => 0 from funext fun _ => by rw [screen, z]; rfl]
      exact ⟨fun _ => rfl, circleMean_zero⟩
  exact k.mono fun g => ⟨fun x => (g x).1, fun x => (g x).2,
    fun _ hx θ => congrFun (image_eq_zero_of_notMem_tsupport hx) θ⟩

lemma audible (hx : Ev (x ∈ tsupport (screen m C τ))) : 1 ≲[s.sub] ‖fderiv ℝ φ x‖ := by
  have g := h.roll (filter_all _ => (¡h.footprint) ¡hx)
  rcases g.pulse with a | q
  · exact a.trans (grad_cost _ _).1
  · exfalso
    refine ev_not.mp ?_ hx
    filter_upwards [q, g.mean] with _ q a
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [q, a] with y r e
    funext θ
    have f : m y = C (y, θ) :=
      e.trans ((circleMean_congr (fun t => r t θ)).trans (circleMean_const _))
    rw [screen, f, sub_self, map_zero]
    rfl

/-- Detector returns negligible error from replacing by angular mean. -/
theorem listen :
    (∫ x, τ x (e x - m x)) ≺[s.poly] 1 := by
  let T : Hy (Set X) := tsupport (screen m C τ)
  let I : Hy ℝ := ∫ x, screen m C τ x (s.K * φ x)
  have j : Ev ((∫ x, τ x (e x - m x)) = I) :=
    h.read.mono fun f => integral_congr_ae (.of_forall f)
  refine Budget.Bound.trans_strict (.of_ev_eq j) ?_
  have c : Ev (IsCompact T) :=
    filter_all _ => (¡h.compact).of_isClosed_subset (isClosed_tsupport _) ¡h.footprint
  have u : volume.real T ≲[s.sub] 1 :=
    Budget.Bound.trans (.of_le (.of_forall measureReal_nonneg)
      (filter_all _ => measureReal_mono ¡h.footprint (¡h.compact).measure_lt_top.ne)) h.vol
  have t {x : Hy X} (hx : Ev (x ∈ T)) : Ev (x ∈ S) :=
    filter_all _ => (¡h.footprint) ¡hx
  intro bad
  obtain ⟨n, hn⟩ := s.poly_iff.mp bad
  have g : |s.K| ^ (n+1) * ‖I‖ ≲[s.sub] 1 :=
    (CenteredProfile.nonstationary_grad _ _ c h.centered
      (fun _ hx θ => h.smooth (t hx) θ _) (fun _ hx =>
        ⟨(h.roll (t hx)).phase _, h.audible hx⟩)).trans (Budget.Bound.mul_left .rfl u)
  simp only [Real.norm_eq_abs, pow_succ, ← abs_pow] at g
  exact s.K_sub (by ugrow [hn, g])

end Detector
end Sampling

/-- Chamber representation of a Cartesian profile (no slot conversion). -/
def exposeAt {E : Type} (b : Bool) (C : X × ℝ → E) : X × ℝ → E :=
  fun z => C (putAt b z.1, z.2)

abbrev Focus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Scale) (b : Bool) (φ : Hy (X → ℝ)) (e m : Hy (X → E))
    (C : Hy (X × ℝ → E)) (x : Hy X) : Prop :=
  Roll s (φ ∘ putAt b) (e ∘ putAt b) (m ∘ putAt b) (exposeAt b C) x

lemma cell_of_disk {P : ℝ} {x : X}
    (hx : rad (sp x) ≤ 0.120) (ht : x 0 ∈ Icc 0 P) : x ∈ Storm.cell P :=
  ⟨ht, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (norm_le_rad _).trans (hx.trans (by norm_num)))⟩

lemma cell_vol {P : Hy ℝ} (hp : Std 1 P) {S : Hy (Set X)} (h : Ev (S ⊆ Storm.cell P)) :
    volume.real S ≲[lv] 1 :=
  Budget.Bound.trans (.of_le (.of_forall measureReal_nonneg)
      (filter_all _ => measureReal_mono ¡h (Storm.compact_cell P).measure_lt_top.ne))
    (hp.map (fun u => volume.real (Storm.cell u))).level_bound

variable {φ : Hy (X → ℝ)} {c m : Hy VField} {C : Hy (X × ℝ → X)}

/-- Applying angular averaging to the gauge sensor tests. -/
theorem detect [Brick.Sense] (hs : Huge 1 s.K)
    {P : Hy ℕ} {B : Hy House.Box} (hp : Std 1 P) (hb : Std 1 B) (h : Ev (B.Playing P))
    (hc : Ev (∀ b, ContinuousOn (c - m) (B.footprint b)))
    (k : ∀ (b : Bool) (x : Hy X), Ev (rad (sp x) ∈ Icc (2 * B.δ) 0.115) →
      Focus s b φ c m C x) :
    CdNegl s.K (B.act (c - m)) := by
  refine Brick.Sense.quiet hs hp hb h hc ?_
  intro b i τ ht w
  have l := (Budget.level_le_subpow 1 s.K).trans (hs.subpow_anti (Nat.zero_le _))
  let S : Hy (Set X) :=
    Storm.cell (shift P) ∩ {x | rad (sp x) ∈ Icc (2 * B.δ) 0.115}
  have sub : Ev (S ⊆ Storm.cell (shift P)) := .of_forall fun [_] => inter_subset_left
  have per := hp.map (fun p => shift p)
  let z : Hy X := tx (i * shift P) 0
  have g : Detector s (fun x => φ (putAt b (z+x))) (fun x => c (putAt b (z+x)))
      (fun x => m (putAt b (z+x))) (fun x => exposeAt b C (z+x.1,x.2))
      S (fun x => dotProductB (τ x)) :=
    { compact := .of_forall fun [_] =>
        (Storm.compact_cell _).inter_right
          (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))
      vol := (cell_vol per sub).mono l
      supp := by
        filter_upwards [w] with _ w
        intro x hx
        have a := w.2 (show τ x ≠ 0 from fun e => hx (by simp only [e, map_zero]))
        exact ⟨cell_of_disk (a.2.2.trans (by norm_num)) a.1, a.2⟩
      jet := by
        intro x hx
        obtain ⟨y, _, n⟩ := NearStd.of_compact (per.map Storm.cell)
          (.of_forall fun [_] => Storm.compact_cell _) (hx.mono fun e => e.1)
        refine AllJetAt.map _ fun j =>
          (n.nearJet (.const j) ht ?_).jet.mono_budget l
        exact w.mono fun g => g.1.contDiffAt.of_le
          (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ _))
      roll := fun hx => (k b (z+_) (by
        simp only [z, sp_add, sp_tx, zero_add]
        exact hx.mono fun a => a.2)).shift }
  refine .inr (Budget.Bound.trans_strict (.of_ev_eq (.of_forall ?_)) g.listen)
  intro _
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [add_comm x]
  rfl

/-! ## Preparing the chamber data for launch -/

def lens (b : Bool) (x : X) := (lensX (putAt b) x)ᵀ

def lift (b : Bool) (C : X × ℝ → X) (z : X × ℝ) :=
  lens b z.1 *ᵥ exposeAt b C z

lemma true_mean (k : Focus s b φ c m C x) :
    Ev (circleMean (fun θ => lift b C (x, θ)) = lensCov (putAt b) m x) := by
  filter_upwards [k.angle, k.mean] with _ a e
  exact (circleMean_clm (mulVecB (lens b x)) a).trans
    (congrArg (mulVecB (lens b x)) e.self_of_nhds.symm)

lemma whole_mean (hr : Radius r)
    (k : ∀ x : Hy X, Band x → Focus s b φ c m C x) (hx : Seam r x) :
    Ev ((fun y => circleMean (fun θ => lift b C (y, θ))) =ᶠ[𝓝 x] lensCov (putAt b) m) := by
  have g : Ev (∀ y, rad (sp y) ∈ Icc 0.120 0.132 →
      circleMean (fun θ => lift b C (y, θ)) = lensCov (putAt b) m y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => true_mean (k y hy)
  filter_upwards [g, hx] with _ g e
  have h₁ : 0.120 < rad (sp x) := e.symm ▸ lt_of_lt_of_le (by norm_num) hr.1
  have h₂ : rad (sp x) < 0.132 := e.symm ▸ lt_of_le_of_lt hr.2 (by norm_num)
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually (Icc_mem_nhds h₁ h₂)).mono g

namespace Temp

variable (h : Temp D G R)

lemma frame (b : Bool) (hx : Band x) :
    AllJetAt h.scale.sub 1 (lens b) x :=
  ((h.report.X b hx.field).mono_budget h.level).map transposeL

lemma launch (hr : Radius r)
    (focus : ∀ x : Hy X, Band x → Focus h.scale b φ c m C x)
    (null : ∀ x : Hy X, Band x →
      (symb (outA b G x) (grad (φ ∘ putAt b) x) ≲[h.scale.sub] h.scale.K⁻¹) ∨
      Ev (∀ᶠ y in 𝓝 x, ∀ t u, exposeAt b C (y, t) = exposeAt b C (y, u)))
    (trace : ∀ x : Hy X, Seam r x → ∀ θ : Hy ℝ,
      ‖C (putAt b x, θ)‖ ≺[h.scale.poly] 1)
    (mean : ∀ x : Hy X, Seam r x → jnorm 1 (m ∘ putAt b) x ≺[h.scale.poly] 1) :
    Launch h.scale b r G c (φ ∘ putAt b) (lift b C) where
  phase hx := (focus _ hx).phase
  jet hx θ := by
    simpa only [one_mul] using!
      (weaken θ (h.frame b hx)).bilinear mulVecB ((focus _ hx).fast θ)
  per hx := (focus _ hx).per.mono fun k => k.mono fun y g θ =>
    congrArg ((lens b y).mulVec ·) (g θ)
  null {x} hx := by
    by_cases q : Ev (∀ᶠ y in 𝓝 x, ∀ t u, exposeAt b C (y, t) = exposeAt b C (y, u))
    · exact .inr (q.mono fun f => f.mono fun y g t u =>
        congrArg ((lens b y).mulVec ·) (g t u))
    · exact .inl ⟨(focus x hx).pulse.resolve_right q, (null x hx).resolve_right q⟩
  release hx := (focus _ hx).read.mono fun f =>
    f.mono fun y e => congrArg ((lens b y).mulVec ·) e.symm
  trace {x} hx θ := negl_of_test fun _ lo =>
    (mv_cost _ _).trans ((h.frame b (hx.band hr)).val.mul_left (test_of_negl (trace x hx θ) lo))
  trace_mean {x} hx := by
    apply negl_of_test
    intro A lo
    have k := hx.band hr
    have m₀ : JetAt h.scale.sub 1 A (m ∘ putAt b) x :=
      ⟨((focus x k).slow 1).cd, test_of_negl (mean x hx) lo⟩
    have f : JetAt h.scale.sub 1 A (lensCov (putAt b) m) x := by
      simpa only [one_mul] using! (h.frame b k 1).bilinear mulVecB m₀ (.const _)
    exact JetAt.fderiv (k := 0) (f.congr (whole_mean hr focus hx)) |>.val

end Temp

/-! ## Upgrading the output -/

lemma interp_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (X → E)}
    (h : ∀ x : Hy X, ‖x-o‖ ≲[s.sub] s.a^2 →
      AllJetAt s.poly 1 u x ∧ ‖u x‖ ≺[s.poly] 1) : JetTinyAt s.poly u o := by
  let U : Hy (Set X) := {z | ‖z-o‖ ≤ s.a^2}
  have cone : InterpCone s.poly (fun z => Ev (z ∈ U)) o 1 :=
    InterpCone.halo.mono fun z hz => by
      change Ev (‖z-o‖ ≤ s.a^2)
      ugrow [hz, s.a_poly]
  have near {x : Hy X} (hx : Ev (x ∈ U)) : ‖x-o‖ ≲[s.sub] s.a^2 :=
    .of_le (.of_forall (norm_nonneg _)) hx
  exact fun j =>
    ⟨((h o .norm_gap_self).1 j).cd, Tiny.strict_one <| cone.jnorm_little (.const (j+1))
      (fun x hx => .inr (h x (near hx)).2)
      (fun x hx => (h x (near hx)).1 _) (.of_forall j.lt_succ_self)⟩

lemma Temp.finish (h : Temp D G R) (hr : Radius r) (w : Out h.scale b r c)
    (det : ∀ y : X, (lensX (putAt b) y).det ≠ 0)
    (poly : ∀ x : Hy X, Band x → AllJetAt h.scale.poly 1 (c ∘ putAt b) x)
    (ho : Seam r o) : JetTinyAt h.scale.poly (c ∘ putAt b) o := by
  refine interp_small (fun x hx => ?_)
  have q := ho.near hr (hx.trans (small_sq h.scale).bound)
  refine ⟨poly x q, negl_of_test fun _ lo => Thin.budget_eq ?_
    ((mv_cost _ _).trans
      ((((h.report.Xinv b q.field).map transposeL).val.mono h.level).mul_left
        (test_of_negl (w ho hx) lo)))⟩
  refine .of_forall fun [_] => ?_
  change c (putAt b x) = (lensX (putAt b) x)⁻¹ᵀ *ᵥ _
  rw [lensCov, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det _)), Matrix.transpose_one,
    Matrix.one_mulVec]

/-!
## Closing with Bianchi

We package the two applications of the thin-slab method (nonlinear metric
and tangent metric). Here we only need a phase and profile as in
`Launch`. The input for each application is a small reduced residual
and a sensor acquisition law, both negligible in cylinder jets. A
separate chart lemma can handle cylinder↔chamber jet comparisons for
internally smooth fields; we pass that as the hypothesis `Charts`.
-/

open Render (grav gravLin rj1 divertLin)
local notation "Box" => House.Box

/-- A smooth field with polynomial price. -/
structure Plaid (K : Hy ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (X → E)) : Prop where
  poly : CdPoly K f
  cd : Ev (IsCd ∞ f)

structure Charts : Prop where
  iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} (cd : Ev (IsCd ∞ f)) (b : Bool) {x : Hy X} (hx : Band x)
    {p : Budget} {A : Hy ℝ} :
    AllJetAt p A (f ∘ putAt b) x ↔ ∀ k : ℕ, cnorm k f (putAt b x) ≲[p] A

lemma cart_ne (b : Bool) (x : Hy X) : Ev (putAt b x ≠ 0) :=
  .of_forall fun [_] => putAt_ne b x

section Plaid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Hy ℝ} {f g : Hy (X → E)}

lemma Plaid.add (hf : Plaid K f) (hg : Plaid K g) : Plaid K (f + g) :=
  ⟨hf.poly.add hg.poly, filter_all _ => (¡hf.cd).add ¡hg.cd⟩

lemma Charts.jet (q : Charts) (hf : Plaid s.K f) (b : Bool) (hx : Band x) :
    AllJetAt s.poly 1 (f ∘ putAt b) x :=
  (q.iff hf.cd b hx).mpr fun k => (hf.poly k).tiny_cnorm (cart_ne b x)

lemma Charts.tiny (q : Charts) (hf : Plaid s.K f) (hx : Band x)
    (t : JetTinyAt s.poly (f ∘ putAt b) x) (k : ℕ) :
    cnorm k f (putAt b x) ≺[s.poly] 1 :=
  negl_of_test fun _ lo => (q.iff hf.cd b hx).mp
    (fun i => ⟨(t i).1, test_of_negl (t i).2 lo⟩) k

end Plaid

lemma Temp.rim [Brick.Valve] (h : Temp D G R) (q : Charts)
    (hr : Radius r) (hc : Plaid D.K c) (w : Balance h.scale b r D.d G c)
    (l : Launch h.scale b r G c φ C) :
    Brick.RimNegl D.K b r c := by
  intro k x hx
  obtain ⟨o, ho⟩ := ev_exists.mp hx
  have seam : Seam r o := ho.mono fun e => e.1
  exact .inr (Budget.Bound.trans_strict (.of_ev_eq (ho.mono fun e => congrArg _ e.2.symm))
    (q.tiny hc (seam.band hr) (h.finish hr (h.out hr hc.poly w l)
      (outX_det b) (fun _ => q.jet hc b) seam) k))

/-- A station with box and a smooth metric. -/
structure Calyx (D : Desk) (G : Hy Fabric) (R : Weights) (B : Hy Box) : Prop
    extends Temp D G R where
  boxed : D.Boxed B
  cuff : Brick.Cuff B R
  cd : Ev (IsCd ∞ G)

lemma no_act {B : Box} {P : ℕ} (h : B.Playing P)
    (b : Bool) {x : X} (hx : rad (sp x) ∈ Icc 0.120 0.132) (c : VField) :
    B.act c =ᶠ[𝓝 (putAt b x)] 0 := by
  have k : ∀ᶠ y in 𝓝 (putAt b x), ∀ b', y ∉ zone b' 0.115 := by
    refine eventually_all.mpr fun b' => ?_
    refine Eventually.mono ((isOpen_diff_zone b' 0.115).mem_nhds ⟨putAt_ne b x, ?_⟩)
      fun _ hy => hy.2
    rcases (show b' = b ∨ b' = !b by cases b <;> cases b' <;> decide) with rfl|rfl
    · exact mt putAt_mem_zone.mp (not_le_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
    · exact mt (zone_other (by norm_num [mem_Icc])).mp
        (not_le_of_gt (lt_of_le_of_lt hx.2 (by norm_num)))
  filter_upwards [k] with y hy
  by_contra ny
  obtain ⟨b', z, hz, rfl⟩ := mem_iUnion.mp (h.supp c ny)
  exact hy b' (putAt_mem_zone.mpr hz.2)

namespace Calyx

variable {B : Hy Box} (h : Calyx D G R B) {j : Hy Fabric}
include h

lemma uncover (b : Bool) (c : Hy VField) (hx : Band x) :
    Ev (divert G (cut D.d G c) (putAt b x) = divert G (B.addCut D.d G c) (putAt b x)) := by
  filter_upwards [h.boxed.playing, hx] with _ g hx
  refine Render.divert_congr .rfl ?_
  exact (no_act g b hx c).mono fun _ e => by
    rw [House.Box.addCut, Pi.add_apply, e, Pi.zero_apply, add_zero]

lemma fade : D.Fade h.scale.poly G G :=
  h.report.fade h.film (CdNegl.refl D.K G)

lemma negl_div (hj : CdNegl D.K j) : CdNegl D.K (divert G j) := by
  have g := h.fade.divert (CdPoly.zero D.K) (t := j) (by simpa only [sub_zero])
  simpa only [(Render.divert_linear _).zero, sub_zero] using! g

lemma negl_cut (hc : CdNegl D.K c) : CdNegl D.K (cut D.d G c) := by
  have g := h.fade.cut h.film.d (CdNegl.refl D.K D.d) (CdPoly.zero D.K) (c' := c)
    (by simpa only [sub_zero])
  simpa only [(cut_linear _ _).zero, sub_zero] using! g

lemma addCut [Brick.Sense] (hc : Plaid D.K c) : Plaid D.K (B.addCut D.d G c) :=
  Plaid.add
    ⟨h.film.cut h.film.d hc.poly,
      filter_all _ => cut_isCd ¡h.film.good ¡h.report.rawOK.cd_d ¡h.cd (by simpa using ¡hc.cd)⟩
    ⟨Brick.Sense.price h.report.rawOK.p_std h.boxed.std h.boxed.playing h.film.level (hc.poly 0),
      h.boxed.playing.mono fun e => e.smooth _⟩

lemma acquire (m : Hy VField) [Brick.Sense]
    (t : CdNegl D.K (j - B.act m))
    (hc : Ev (∀ b, ContinuousOn (c - m) (B.footprint b)))
    (k : ∀ (b : Bool) (x : Hy X), Ev (rad (sp x) ∈ Icc (2 * B.δ) 0.115) →
      Focus h.scale b φ c m C x) :
    CdNegl D.K (j - B.act c) := by
  refine t.trans (CdNegl.symm ?_)
  simpa only [map_sub] using!
    detect h.report.rawOK.huge h.report.rawOK.p_std h.boxed.std h.boxed.playing hc k

variable [Brick.Sense] [Brick.Valve] [Render.Gravity.API]

/-- Nonlinear closing argument after sensor acquisition. -/
theorem close (q : Charts)
    (hc : Plaid D.K c) (he : Ev (Echo D.p c))
    (res : CdNegl D.K (grav G + cut D.d G c + j))
    (adj : CdNegl D.K (j - B.act c))
    (l : Launch h.scale false 0.125 G c φ C) :
    CdNegl D.K c ∧ CdNegl D.K j ∧ CdNegl D.K (grav G) := by
  have small : CdNegl D.K (grav G + B.addCut D.d G c) :=
    (res.sub adj).congr (.of_forall fun [_] => by
      rw [add_sub_assoc, sub_sub_cancel, add_assoc]; rfl)
  have div : CdNegl D.K (divert G (B.addCut D.d G c)) := by
    refine (h.negl_div small).congr ?_
    filter_upwards [(h.film.grav 1).tiny_isCd, (h.addCut hc).poly.isCd 1, h.film.good,
      h.gust.poly.isCd 3] with _ m n g p
    rw [(Render.divert_linear _).add m n, Render.Gravity.API.bianchi g p, zero_add]
  have rim := h.toTemp.rim q radius_run hc (fun ho hx =>
    Budget.Bound.trans_strict (.norm_ev_eq (h.uncover false c (ho.near radius_run hx)))
      (div.eval _)) l
  have z := h.boxed.shut h.gust h.weight h.cuff c he hc.poly rim div
  have a : CdNegl D.K (B.act c) :=
    Brick.Sense.price_little h.report.rawOK.p_std h.boxed.std h.boxed.playing h.film.level (z 0)
  exact ⟨z, (adj.add a).congr (.of_forall (sub_add_cancel ..)),
    (small.sub ((h.negl_cut z).add a)).congr (.of_forall (add_sub_cancel_right ..))⟩

end Calyx

/-! ## Tangent closing: forcing supported on one side -/

section Flat

lemma fall (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (X → E)}
    (h : ∀ x : Hy X, ‖x-o‖ ≲[s.sub] s.a → AllJetAt s.sub 1 f x)
    (z : Ev (f =ᶠ[𝓝 o] 0))
    (hx : ‖x-o‖ ≲[s.sub] s.a) :
    ‖f x‖ ≲[s.sub] s.a ^ n := by
  induction n generalizing E x with
  | zero => simpa only [pow_zero] using (h x hx).val
  | succ n ih =>
    simp only [pow_succ]
    refine Thin.budget_eq (z.mono fun e =>
      (show f x = f x - f o by rw [e.self_of_nhds, Pi.zero_apply, sub_zero]))
      (move_cost hx fun y hy =>
        ⟨jet_diff (h y hy), ih (fun x g => (h x g).fderiv) ?_ hy⟩)
    exact z.mono fun e => by simpa using e.fderiv (𝕜 := ℝ)

lemma Seam.yonder (s : Scale) (hr : Radius r) (ho : Seam r o) :
    ∃ y : Hy X, (‖y-o‖ ≲[s.sub] s.a) ∧ Ev (r < rad (sp y)) := by
  refine ⟨o + s.a • tx 0 (sp o), ?_, ?_⟩
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have k : Ev (‖tx 0 (sp o)‖ ≤ 1) := by
      filter_upwards [ho] with _ e
      rw [norm_tx]
      exact max_le (by simp) ((norm_le_rad _).trans (e.symm ▸ hr.2.trans (by norm_num)))
    ugrow [k]
  · filter_upwards [s.a_pos, ho] with _ p e
    rw [sp_add, sp_smul, sp_tx,
      show sp o + s.a • sp o = (1 + s.a) • sp o by rw [add_smul, one_smul]]
    rw [rad_smul, e, abs_of_pos (by linarith)]
    nlinarith [hr.pos]

/-- Loose price/multiplier allowed; only the underlying force is slow. -/
structure Dry (s : Scale) (b : Bool) (r : ℝ) (f : Hy Fabric) : Prop where
  support : Ev (Function.support f ⊆ zone b r)
  slow {x : Hy X} : Band x → AllJetAt s.sub 1 (f ∘ putAt b) x

lemma Dry.flat {f : Hy Fabric} (h : Dry s b r f) (hr : Radius r) (ho : Seam r o)
    (hx : ‖x-o‖ ≲[s.sub] s.a) :
    ‖f (putAt b x)‖ ≺[s.poly] 1 := by
  obtain ⟨y, hy, gt⟩ := ho.yonder s hr
  refine negl_of_test fun A lo => ?_
  obtain ⟨n, k⟩ := power_save lo
  simp only [one_mul] at k
  refine (fall n (fun _ g => h.slow (ho.near hr (g.norm_gap_trans hy))) ?_
    (hx.norm_gap_trans hy.norm_gap_symm)).trans k
  filter_upwards [gt, h.support] with _ g hf
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds g)] with z hz
  exact by_contra fun e => (not_le_of_gt hz) (putAt_mem_zone.mp (hf e))

end Flat

namespace Temp

open Render.Gravity

local notation "Ten" => EAlg.Ten ℝ

variable (h : Temp D G R)
include h

lemma soft (b : Bool) (hx : Band x) :
    ∃ t : Hy (Jet1 Ten), NearStd 1 t (rj1 G (putAt b x)) ∧ Ev ((EAlg.mat t.1).det ≠ 0) := by
  obtain ⟨y, v⟩ := h.report.view hx.field
  refine ⟨_, (v.rj1 b).of_close ?_,
    h.report.rawOK.good_raw.mono fun e => Render.det_ne_of_good e (putAt_ne _ _)⟩
  simp only [dist_eq_norm]
  exact h.report.rj1_raw h.gust.toGustLow b hx.field (hx.floor h.weight b)

omit h in
lemma linear_cost {P E F : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (linear : ∀ p, IsLinearMap ℝ (f p))
    {a b : Hy P} (n : NearStd 1 a b)
    (c : Ev (∀ v, ContinuousAt (Function.uncurry f) (a, v)))
    (z : Hy E) : ‖f b z‖ ≲[lv] ‖z‖ := by
  let u : Hy E := ‖z‖⁻¹ • z
  have e : Ev (‖z‖ • u = z) := .of_forall fun [_] => by
    by_cases hz : z = 0
    · simp [hz]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
  have hu : ‖u‖ ≲[lv] 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    ugrow []
  obtain ⟨v, hv⟩ := NearStd.of_bounded hu
  have k := (n.prod hv).map (.const (Function.uncurry f)) (c.mono fun r => r v)
  refine Budget.Bound.trans (.of_ev_eq ?_) (Budget.Bound.mul_right .rfl k.bound_norm)
  filter_upwards [e] with _ e
  change ‖f b z‖ = ‖z‖ * ‖f b u‖
  rw [← norm_norm (z), ← norm_smul, ← (linear _).map_smul, e]

lemma d_cost (b : Bool) (hx : Band x) (z : Hy (Jet1 Ten)) :
    ‖dJet (dir (putAt b x)) (rj1 G (putAt b x)) z‖ ≲[lv] ‖z‖ := by
  obtain ⟨t, m, d⟩ := h.soft b hx
  have hn : ‖dir (putAt b x)‖ ≲[lv] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((norm_le_rad _).trans (rad_dir (putAt_ne _ _)).le))
  obtain ⟨n, hn⟩ := NearStd.of_bounded hn
  refine linear_cost (fun p : X × Jet1 Ten => dJet p.1 p.2) (fun _ => dJet_linear _ _)
    (hn.prod m) ?_ z
  filter_upwards [d] with _ g v
  exact (dJet_cd (k := 0) (x := ((n,t),v)) contDiffAt_fst.fst
    contDiffAt_fst.snd contDiffAt_snd g).continuousAt

lemma lin_small [API] (b : Bool) (hx : Band x) (vac : CdNegl D.K (grav G))
    {H : Hy Fabric} (hp : CdPoly D.K H) :
    ‖divert G (gravLin G H) (putAt b x)‖ ≺[h.scale.poly] 1 := by
  have eq : Ev (divert G (gravLin G H) (putAt b x) =
      -(fderiv ℝ EAlg.chr (rj1 G (putAt b x)) (rj1 H (putAt b x)) *ᵥ grav G (putAt b x))) := by
    filter_upwards [h.film.good, h.gust.poly.isCd 3, hp.isCd 3] with _ a g j
    rw [eq_neg_of_add_eq_zero_left (API.bianchi_lin a g j),
      Pi.neg_apply, divertLin, puncture_eq _ (putAt_ne _ _)]
  obtain ⟨t, m, d⟩ := h.soft b hx
  have k := m.map (.const (fderiv ℝ EAlg.chr)) (d.mono fun g =>
    (chr_fderiv_cd (k := 0) contDiffAt_id g).continuousAt)
  have i : ‖rj1 H (putAt b x)‖ ≲[h.scale.poly] 1 :=
    .norm_of_le (.of_forall (norm_rj1_le_cnorm ..)) ((hp 1).tiny_cnorm (cart_ne b x))
  have j : ‖fderiv ℝ EAlg.chr (rj1 G (putAt b x)) (rj1 H (putAt b x))‖ ≲[h.scale.poly] 1 :=
    .norm_of_le (.of_forall (ContinuousLinearMap.le_opNorm ..))
      ((k.bound_norm.mono h.film.level).mul_left i)
  refine Budget.Bound.trans_strict (.norm_ev_eq eq) ?_
  simp only [norm_neg]
  exact (mv_cost _ _).trans_strict ((j.mul_left .rfl).trans_strict (vac.eval _))

/-- Interpolate on a halo to get the necessary first jet. -/
lemma balance_price (q : Charts) (b : Bool) (hr : Radius r)
    {F : Hy Fabric} (hp : Plaid D.K F)
    (ho : Seam r o) (hx : ‖x-o‖ ≲[h.scale.sub] h.scale.a)
    (v : ∀ y : Hy X, ‖y-o‖ ≲[h.scale.sub] h.scale.a →
      ‖F (putAt b y)‖ ≺[h.scale.poly] 1) :
    ‖divert G F (putAt b x)‖ ≺[h.scale.poly] 1 := by
  have t : JetTinyAt h.scale.poly (F ∘ putAt b) x := by
    refine interp_small (fun y g => ?_)
    have i := (g.trans (small_sq h.scale).bound).norm_gap_trans hx
    exact ⟨q.jet hp b (ho.near hr i), v y i⟩
  have a := ho.near hr hx
  simp only [divert, puncture_eq _ (putAt_ne _ _)]
  exact ((h.d_cost b a _).mono h.film.level).trans_strict
    (Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_rj1_le_cnorm ..))) (q.tiny hp a t 1))

end Temp

/-- Tangent closing argument after sensor acquisition. -/
theorem Calyx.free [Brick.Sense] [Brick.Valve] [Render.Gravity.API]
    {B : Hy Box} (h : Calyx D G R B) (q : Charts)
    (vac : CdNegl D.K (grav G)) {H j : Hy Fabric} (hp : Plaid D.K H)
    (hr : Radius r) {f : Hy Fabric} (dry : Dry h.scale b r f)
    {L : Hy (X → Mat 10 10)} (hL : CdPoly D.K L)
    (hc : Plaid D.K c)
    (res : CdNegl D.K (gravLin G H + cut D.d G c + j - fun x => L x *ᵥ f x))
    (adj : CdNegl D.K (j - B.act c))
    (l : Launch h.scale b r G c φ C) :
    Brick.RimNegl D.K b r c := by
  refine h.toTemp.rim q hr hc ?_ l
  intro o x ho hx
  have i : Plaid D.K (gravLin G H) :=
    ⟨h.film.gravLin hp.poly, filter_all _ =>
      Render.gravLin_isCd ¡h.film.good ¡h.cd ¡hp.cd⟩
  have a := h.addCut hc
  let F : Hy Fabric := gravLin G H + B.addCut D.d G c
  have fwd : CdNegl D.K (F - fun y => L y *ᵥ f y) :=
    (res.sub adj).congr (.of_forall fun [_] => by
      rw [sub_right_comm, add_sub_assoc, sub_sub_cancel, add_assoc]; rfl)
  have cost : ‖divert G F (putAt b x)‖ ≺[h.scale.poly] 1 := by
    refine h.toTemp.balance_price q b hr (i.add a) ho hx ?_
    intro y hy
    have e := (mv_cost _ _).trans_strict (((hL.eval (putAt b y)).mul_left .rfl).trans_strict
      (dry.flat hr ho hy))
    simpa only [Pi.sub_apply, sub_add_cancel] using!
      (fwd.eval (putAt b y)).norm_add e
  have band := ho.near hr hx
  have neg : ‖-divert G (gravLin G H) (putAt b x)‖ ≺[h.scale.poly] 1 := by
    simpa only [norm_neg] using h.toTemp.lin_small b band vac hp.poly
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (cost.norm_add neg)
  filter_upwards [h.uncover b c band, i.poly.isCd 1, a.poly.isCd 1] with _ u e t
  rw [u, show divert G F = _ from (Render.divert_linear _).add e t,
    Pi.add_apply, ← sub_eq_add_neg, add_sub_cancel_left]

/-! ## First-jet frame costs -/

section Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dr (f : X → E) (x : X) := rad x • fderiv ℝ f x

lemma chain {f : X → E} {x : X} (d : DifferentiableAt ℝ f (putAt b x)) :
    fderiv ℝ (f ∘ putAt b) x =
      (dr f (putAt b x)).comp (matCL _ _ (lensX (putAt b) x)) := by
  rw [fderiv_comp x d ((contDiff_putAt b).differentiable (by decide) x),
    lensX, map_smul, matCL_jacmat, dr]
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_apply, map_smul,
    smul_inv_smul₀ (rad_pos_iff.mpr (putAt_ne b x)).ne']

lemma unchain {f : X → E} {x : X} (d : DifferentiableAt ℝ f (putAt b x)) :
    dr f (putAt b x) =
      (fderiv ℝ (f ∘ putAt b) x).comp (matCL _ _ (lensX (putAt b) x)⁻¹) := by
  rw [chain d]
  ext v
  have matCL_apply (A : M) (v : X) : matCL 4 4 A v = A *ᵥ v := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    matCL_apply, matCL_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (outX_det b x)), Matrix.one_mulVec]

lemma dr_cost (f : Hy (X → E)) (x : Hy X) :
    ‖(rj1 f x).2‖ ≐[p] ‖dr f x‖ := by
  change ‖rad x • grad f x‖ ≐[p] ‖rad x • _‖
  simp only [norm_smul]
  exact ⟨Budget.Bound.mul .rfl (grad_cost f x).1, Budget.Bound.mul .rfl (grad_cost f x).2⟩

lemma comp_cost (L : Hy (X →L[ℝ] E)) {A : Hy M} (h : ‖matCL 4 4 A‖ ≲[p] 1) :
    ‖L.comp (matCL 4 4 A)‖ ≲[p] ‖L‖ :=
  .norm_of_le (.of_forall (ContinuousLinearMap.opNorm_comp_le ..))
    (Budget.Bound.mul_right .rfl h)

variable {f : Hy (X → E)} (q : Desk.FrameReport)
  (hx : Desk.fieldOfView x) (d : Ev (DifferentiableAt ℝ f (putAt b x)))
include q hx d

lemma jnorm_cost :
    jnorm 1 (f ∘ putAt b) x ≲[lv] ‖rj1 f (putAt b x)‖ := by
  have one (g : X → E) (y : X) : jnorm 1 g y = max ‖g y‖ ‖fderiv ℝ g y‖ := by
    rw [jnorm_succ, jnorm_zero]
    exact congrArg _ (norm_iteratedFDeriv_one _)
  simp only [one]
  refine Budget.Bound.max
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (rj1 f (putAt b x))))) ?_
  refine Thin.budget_eq (d.mono fun e => chain e)
    ((comp_cost _ ((q.X b hx).map (matCL _ _).toContinuousLinearMap).val).trans ?_)
  exact (dr_cost _ _).2.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_snd_le _)))

lemma wing_cost :
    ‖(rj1 f (putAt b x)).2‖ ≲[lv] ‖grad (f ∘ putAt b) x‖ :=
  (dr_cost _ _).1.trans <| Thin.budget_eq (d.mono fun e => unchain e)
    ((comp_cost _ ((q.Xinv b hx).map (matCL _ _).toContinuousLinearMap).val).trans
     (grad_cost _ _).2)

end Frame

end

/-! ## Part II: Exposure -/

section

open Ultra Stab.Laser Set Filter Cyl House Boiler WJ Optic
open Render (grav gravLin rj1)
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "T10" => EAlg.Ten ℝ
local notation "M" => Mat 4 4
local notation "lv" => Budget.level 1

variable {w : Theater} {b : Bool} {x : Hy X}

/-! ## Geometry -/

/-- In the chamber and exterior. -/
structure Clear (w : Theater) (b : Bool) (x : Hy X) : Prop where
  field : Ev (x ∈ Way.field)
  ext : Ev (putAt b x ∈ w.site.exterior)

lemma Clear.view (h : Clear w b x) : Desk.fieldOfView x :=
  h.field.mono fun e => (show rad (sp x) < 0.138 from e).le.trans (by norm_num)

lemma outer (hw : w.Online) (b : Bool) (hx : Ev (x ∈ Way.field))
    (rx : Ev (w.box.δ ≤ rad (sp x))) : Clear w b x :=
  ⟨hx, filter_all _ =>
    ⟨b, x, ⟨¡hx, fun i hi _ e =>
      (¡rx).not_gt ((¡hw.clear) i hi x ((¡hw.climate.rig.good).hole_tile hi e))⟩, rfl⟩⟩

lemma clear_band (hw : w.Online) (b : Bool) (hx : Band x) : Clear w b x :=
  outer hw b (Ev.mono hx fun e => lt_of_le_of_lt e.2 (by norm_num))
    (filter_all _ => (¡hw.cert.playing).small.trans (le_trans (by norm_num) (¡hx).1))

lemma clear_foot (hw : w.Online) (b : Bool)
    (hx : Ev (rad (sp x) ∈ Icc (2 * w.box.δ) 0.115)) : Clear w b x := by
  refine outer hw b (hx.mono fun e => lt_of_le_of_lt e.2 (by norm_num)) ?_
  filter_upwards [hw.cert.playing, hx] with _ h e
  linarith [h.pos, e.1]

lemma feet (hw : w.Online) : Ev (∀ b, w.box.footprint b ⊆ w.site.exterior) := by
  have k (b : Bool) : Ev (∀ x, rad (sp x) ∈ Icc (2 * w.box.δ) 0.115 →
      putAt b x ∈ w.site.exterior) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (clear_foot hw b hx).ext
  filter_upwards [k false, k true] with _ l r
  rintro (_|_) _ ⟨x, hx, rfl⟩
  · exact l x hx
  · exact r x hx

/-! ## Principal symbol comparison

We can work entirely in chamber variables. In the deleted eikonal
residual, a ratio accounts for the use of a global acceleration
normalization. It respects the margin of the decoder. For use in the
thin slab we need the symbol estimate at the actual metric (without
the normalization).
-/

/-- Chamber principal coefficient with the ratio put in. -/
def A (s : Site) (b : Bool) (x : X) (u : T10) : M := Bank.qform.a (s.mint.par b x, u)

lemma eik_phase (s : Site) (b : Bool) (x : X)
    (p : ℝ) (u : Fabric) (φ : X → ℝ) (v : X × ℝ → T10) (β : Cmd) (τ : Fabric) :
    Bank.Eik (s.mint.args b p u φ v β τ (x,0)) =
      symb (A s b x (u (putAt b x))) (grad (φ ∘ putAt b) x) :=
  congrArg (fun M' => symb M' (grad (φ ∘ putAt b) x))
    (s.mint.a_param b β τ x (u (putAt b x)))

lemma ratio_a (s : Site) (b : Bool) (x : X) (G u : Fabric)
    (h : G (putAt b x) = s.mint.metric u (putAt b x)) :
    A s b x (u (putAt b x)) =
      Bank.ratio (s.mint.par b x) (u (putAt b x)) • outA b G x := by
  rw [Bank.Mint.metric, puncture_eq _ (putAt_ne b x)] at h
  unfold outA outU gout met
  rw [h]
  rfl

structure Margin (w : Theater) (b : Bool) (x : Hy X) : Prop where
  smooth {u : Hy T10} : ‖u‖ ≺[w.scale.sub] 1 → AllJetAt w.scale.sub 1 (A w.site b x) u
  low {u : Hy T10} : ‖u‖ ≺[w.scale.sub] 1 →
    1 ≲[w.scale.sub] Bank.ratio (w.site.mint.par b x) u

lemma cost_symb {p : Budget} {u v : Hy M} {e : Hy X} (he : ‖e‖ ≲[p] 1) :
    symb u e - symb v e ≲[p] ‖u-v‖ := by
  simp only [symb_bil, bil, ← dotProduct_sub, ← Matrix.sub_mulVec]
  have j : ‖e ⬝ᵥ ((u-v) *ᵥ e)‖ ≲[p] ‖u-v‖ :=
    (bilinear_cost dotProductB _ _).trans (he.mul_left
      ((mv_cost _ _).trans (Budget.Bound.mul_right .rfl he)))
  simp only [Real.norm_eq_abs] at j
  ugrow [j]

lemma Margin.null (h : Margin w b x)
    {u : Hy T10} {G v : Hy Fabric} {e : Hy X}
    (hu : ‖u‖ ≺[w.scale.sub] 1)
    (near : ‖v (putAt b x)-u‖ ≲[w.scale.sub] w.scale.K⁻¹)
    (image : Ev (G (putAt b x) = w.site.mint.metric v (putAt b x)))
    (he : ‖e‖ ≲[w.scale.sub] 1)
    (eik : symb (A w.site b x u) e ≲[w.scale.sub] w.scale.K⁻¹) :
    symb (outA b G x) e ≲[w.scale.sub] w.scale.K⁻¹ := by
  have k {z : Hy T10} (hz : ‖z-u‖ ≲[w.scale.sub] w.scale.K⁻¹) : ‖z‖ ≺[w.scale.sub] 1 := by
    simpa only [sub_add_cancel] using
      (hz.trans_strict (by ugrow [w.scale.K_sub])).norm_add hu
  let a : Hy ℝ := Bank.ratio (w.site.mint.par b x) (v (putAt b x))
  have n : 1 ≲[w.scale.sub] a := h.low (k near)
  have shift := move_one near (fun _ g => h.smooth (k g))
  have eval : symb (A w.site b x (v (putAt b x))) e ≲[w.scale.sub] w.scale.K⁻¹ := by
    simpa only [sub_add_cancel] using ((cost_symb he).trans shift).add eik
  have eval' : a * symb (outA b G x) e ≲[w.scale.sub] w.scale.K⁻¹ := by
    refine Budget.Bound.trans (.of_ev_eq ?_) eval
    filter_upwards [image] with _ m
    rw [ratio_a _ b _ G v m, symb_bil, symb_bil, smul_bil]
  ugrow [eval', n]

/-! ## Chart and detector facts -/

lemma open_ext (hw : w.Online) : Ev (IsOpen w.site.exterior) := by
  filter_upwards [hw.climate.rig.good] with _ g
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨b, hy⟩
  exact mem_of_superset ((isOpenMap_putAt b _ (g.exterior_open b)).mem_nhds hy)
    (fun _ hz => ⟨b, hz⟩)

lemma ext_ne {s : Site} {y : X} (hy : y ∈ s.exterior) : y ≠ 0 := by
  obtain ⟨b, z, _, rfl⟩ := hy
  exact putAt_ne b z

lemma patch_span {p : ℝ} {f : Replay.Wave} (h : Replay.Band.Patch p f) :
    tsupport f ⊆ {y | rad (sp y) ≤ 0.12} ∩ {y | y 0 ∈ Icc 0 p} :=
  closure_minimal (fun y e => ⟨h.support y e, Ioo_subset_Icc_self (h.span y e)⟩)
    ((isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter
      (isClosed_Icc.preimage (continuous_apply 0)))

/-- Border functional detector. -/
def feel (s : Site) (b : Bool) (j : Replay.Band) (x : X) : T10 →L[ℝ] ℝ :=
  (dotProductB (j.sense x)).comp (mulVecB (s.mint.T b x))

lemma feel_support (s : Site) (b : Bool) (j : Replay.Band) :
    Function.support (feel s b j) ⊆ tsupport j.sense := by
  refine subset_trans ?_ (subset_tsupport _)
  intro x h e
  apply h
  simp [feel, e]

lemma feel_jet {j : Hy Replay.Band} (r : w.desk.Report)
    (hx : Clear w b x) (h : AllJetAt w.scale.sub 1 j.sense x) :
    AllJetAt w.scale.sub 1 (feel w.site b j) x := by
  have f := ((r.base.L b hx.view).mono_budget w.level_le_sub).map mulVecB
  simpa only [one_mul] using!
    (h.map dotProductB).bilinear (ContinuousLinearMap.compL ..) f

lemma echo_run {s : Site} {f : Duo Cmd} (h : Twist s 1 Cyl.X f) :
    Echo s.ticks (f false) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, dy]
  simpa [rotate, Replay.probe] using h x hx false

/-! ## Consequences after closure -/

lemma radius (r : Ask) : Radius r.cue.size := by
  unfold Cue.size
  split
  · exact radius_free
  · exact radius_run

/-- Completed transfer of negligible actual gauge error back to its profile. -/
structure Recovery (w : Theater) (m : Hy Cmd) (C : Hy (X × ℝ → X)) : Prop where
  hw : w.Online
  localize (b : Bool) (x : Hy X) :
    (∀ y : Hy X, ‖y-x‖ ≲[w.scale.sub] w.scale.a^2 → Clear w b y) →
    (∀ θ : Hy ℝ, ‖C (putAt b x, θ)‖ ≺[w.scale.poly] 1) ∧
      ‖m (putAt b x)‖ ≺[w.scale.poly] 1

variable {c m : Hy Cmd} {C : Hy (X × ℝ → X)}

lemma recovery {φ : Hy (X → ℝ)} (hw : w.Online)
    (hc : CdNegl w.site.K c)
    (k : ∀ (b : Bool) (x : Hy X), Clear w b x → Focus w.scale b φ c m C x) :
    Recovery w m C := by
  refine ⟨hw, fun b x hx => ?_⟩
  have negl := Roll.scan (fun y hy => ⟨k b y (hx y hy), hc.eval _⟩)
  exact ⟨negl, (k b x (hx x .norm_gap_self)).mean_faint negl⟩

lemma Recovery.trace (g : Recovery w m C) (r : Ask)
    (z : Hy X) (hz : Ev (z ∈ r.cue.brim)) (θ : Hy ℝ) :
    ‖C (z,θ)‖ ≺[w.scale.poly] 1 := by
  obtain ⟨x, hx⟩ := ev_exists.mp hz
  have s : Seam r.cue.size x := hx.mono fun e => e.1
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) ((g.localize r.side x fun y hy =>
    clear_band g.hw r.side (s.near (radius r) (hy.trans (small_sq w.scale).bound))).1 θ)
  exact hx.mono fun e => congrArg (fun x => C (x,θ)) e.2.symm

lemma bool_witness {p : Hy (Bool → Prop)} (h : Ev (∃ b, p b)) :
    ∃ b : Bool, Ev (p b) := by
  simpa only [Bool.exists_bool, ev_or] using h

lemma Recovery.mean (g : Recovery w m C) (z : Hy X) (hz : Ev (z ∈ Range w)) :
    ‖m z‖ ≺[w.scale.poly] 1 := by
  obtain ⟨b, h⟩ := bool_witness hz
  obtain ⟨x, hx⟩ := ev_exists.mp h
  refine Budget.Bound.trans_strict (.norm_ev_eq (hx.mono fun e => congrArg m e.2.1))
    (g.localize b x ?_).2
  intro y hy
  constructor
  · have t := rad_small ((hy.trans (small_sq w.scale).bound).trans_strict w.scale.a_sub).strict
    filter_upwards [hx, t.lt_mul (by norm_num : (0:ℝ) < 0.004)] with _ hx i
    rw [abs_one, mul_one, abs_lt] at i
    change rad (sp y) < 0.138
    linarith [i.2, hx.1]
  · have near : Ev (‖y-x‖ ≤ w.scale.a) := by ugrow [hy, w.scale.a_sub, w.scale.a_pos]
    filter_upwards [near, hx] with _ e hx
    exact hx.2.2 y (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))

lemma many (w : Theater) (n : ℕ) : 1 ≲[w.scale.poly] w.scale.a ^ n := by
  simpa only [one_pow] using w.scale.a_poly.2.pow n

lemma tape_many {j : Hy Fabric} (h : CdNegl w.site.K j) (n k : ℕ) :
    j ≲g[w.scale.sub, cdGauge k] w.scale.a ^ n := by
  obtain ⟨r, b, lo⟩ := h k
  exact ⟨r, b, test_of_negl (Tiny.strict_one lo) (many w n)⟩

/-! ## Costs in chamber variables -/

lemma view_disk (hx : Desk.fieldOfView x) : Ev (rad (sp x) ≤ 0.14) :=
  hx.mono fun e => e.trans (by norm_num)

lemma charts [FieldAPI] : Charts where
  iff cd b x hx := by
    intro p t
    have ca := cd.mono fun e => e.contDiffAt (putAt_ne b x)
    refine Iff.trans ?_ (and_iff_right ca)
    rw [← cj_iff (cart_ne b x), cj_put (view_disk hx.field)]
    exact ⟨fun h => ⟨h, fun _ => ca.mono fun e =>
      e.comp x (contDiff_putAt b).contDiffAt⟩, fun h => h.jet⟩

lemma cj_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Budget} {t : Hy ℝ} {f : Hy (X → E)}
    (h : CJ p t f x) (hx : Ev (x ≠ 0)) : Ev (DifferentiableAt ℝ f x) :=
  (h.cd hx).mono fun e => e.differentiableAt (by decide)

lemma square (w : Theater) : w.scale.a ^ 2 ≺[w.scale.sub] 1 := by
  ugrow [w.scale.a_sub]

lemma run_unit : Ev (‖Ask.run.z‖ = 1) := .of_forall (norm_one (α := ℂ))

lemma margin [Bank.SafeAPI] (hw : w.Online) (hx : Clear w b x) :
    Margin w b x := by
  have q : Bank.Quote w.site.mint b x :=
    hw.cert.toRawOK.safe.chamber b hx.view
  refine ⟨fun {u} hu => ?_, fun hu =>
    (q.margin (hu.antitone w.level_le_sub)).ratio_lb.mono w.level_le_sub⟩
  have low := hu.antitone w.level_le_sub
  refine AllJetAt.mono_budget ?_ w.level_le_sub
  have id : AllJetAt lv 1 (fun v => (w.site.mint.par b x, v)) u :=
    (AllJetAt.const q.par.val).prodMk (.id low.bound)
  exact id.comp_left (q.margin low).a.jet

variable {r : Ask}

lemma light (hz : Ev (‖r.z‖ = 1)) (x : Hy X) :
    w.site.weight r.z x ≲[w.scale.sub] 1 :=
  .of_ev_eq (hz.mono fun e => w.site.weight_unit e x)

lemma absorb (hz : Ev (‖r.z‖ = 1)) (x : Hy X) (t : Hy ℝ) :
    t * w.site.weight r.z x ≲[w.scale.sub] t :=
  Budget.Bound.mul_right .rfl (light hz x)

lemma wide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hz : Ev (‖r.z‖ = 1)) {f : Hy (Duo (X → E))} (h : Wide w r f) (i : Bool) :
    Plaid w.site.K (f i) := by
  have cd : Ev (IsCd ∞ (f i)) :=
    filter_all _ => ⟨(¡h.puncture) i, fun hx => (¡h.sm) _ hx hx i⟩
  exact ⟨fun k => (GBound.tiny_of_cnorm
    (cd.mono fun e => e.of_le (by exact_mod_cast le_top))
    (fun x hx => (((cj_iff hx).mp (h.jets i x hx)).2 k).trans
      (light hz x))).mono w.scale.sub_le, cd⟩

/-! ## Exposure settings -/

local notation "Weights" => Bool → Hy (X → ℝ)

variable {d : Hy Games.Gain} {G : Hy Fabric} {R : Weights} {u : Hy Film}
  {v : Hy (Duo Film)} {j : Job}

structure Pose (w : Theater) (d : Hy Games.Gain) (G : Hy Fabric) (R : Weights) (u : Hy Film) : Prop
    extends Last w d G u, Calyx w.desk G R w.box

lemma pose [WeatherAPI] [PlateAPI] [SnowAPI] (g : Last w d G u) :
    ∃ R, Pose w d G R u := by
  obtain ⟨R, m, c, k⟩ := g.weather
  have i := g.proper.online.cert
  exact ⟨R, g, temp i.toRawOK i.stock m k, i.toBoxed, c, g.smooth⟩

def φ (s : Site) (u : Film) := s.carrier + u.p

namespace Pose

variable (h : Pose w d G R u)
include h

lemma online : w.Online := h.proper.online

lemma size : Level w .run (w.site.lantern d) (fun _ => u) :=
  (h.rate 0).level

lemma tiny (hx : Ev (x ∈ w.site.exterior)) :
    ‖u.g x‖ ≺[w.scale.sub] 1 := by
  have k := h.size
  exact ((k.slow.g false x hx).value.trans (absorb run_unit x _)).trans_strict (square w)

lemma cam_shift (hx : Ev (x ∈ w.site.exterior)) :
    ‖cam w.site u x - u.g x‖ ≲[w.scale.sub] w.site.K⁻¹ := by
  have k := h.size
  simp only [cam, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact Budget.Bound.mul_right (.abs .rfl)
    ((k.roll.jets false x _ hx).value.trans (light run_unit x))

variable [FieldAPI]

lemma delay (hx : Clear w b x) :
    AllJetAt w.scale.sub (w.scale.a^2) (u.p ∘ putAt b) x := by
  have k := h.size
  exact ((cj_put (view_disk hx.view)).mp
    ((k.slow.p false _ hx.ext).mono (absorb run_unit _ _))).jet

variable [SightAPI]

lemma background (hx : Clear w b x) :
    AllJetAt w.scale.sub 1 (w.site.carrier ∘ putAt b) x :=
  ((cj_put (view_disk hx.view)).mp (SightAPI.carrier_cj h.online hx.ext)).jet

lemma phase (hx : Clear w b x) :
    AllJetAt w.scale.sub 1 (φ w.site u ∘ putAt b) x :=
  (h.background hx).add ((h.delay hx).mono (square w).bound)

lemma pulse (hx : Clear w b x) (ha : Ev (putAt b x ∈ w.site.aperture)) :
    1 ≲[w.scale.sub] ‖grad (φ w.site u ∘ putAt b) x‖ := by
  have m := (SightAPI.carrier_lo h.online ha).trans
    ((wing_cost h.report.toFrameReport hx.view
      (cj_diff (SightAPI.carrier_cj h.online hx.ext) (cart_ne b x))).mono w.level_le_sub)
  refine snap m ?_
  simp only [Real.norm_eq_abs]
  refine (Budget.Bound.of_le (.of_forall (abs_nonneg _))
    (.of_forall (abs_norm_sub_norm_le ..))).trans_strict
    ((Thin.budget_eq ?_ ((grad_cost _ _).1.trans (h.delay hx).fderiv.val)).trans_strict (square w))
  filter_upwards [jet_diff (h.background hx), jet_diff (h.delay hx)] with _ f g
  change grad (w.site.carrier ∘ putAt b + u.p ∘ putAt b) x - _ = _
  funext i
  rw [Pi.sub_apply]
  simp only [grad, pd, fderiv_add f g, add_apply, add_sub_cancel_left]

variable [Bank.SafeAPI]

lemma null (hx : Clear w b x) (ha : Ev (putAt b x ∈ w.site.aperture)) :
    symb (outA b G x) (grad (φ w.site u ∘ putAt b) x) ≲[w.scale.sub] w.scale.K⁻¹ := by
  refine (margin h.online hx).null (h.tiny hx.ext) (h.cam_shift hx.ext)
    (filter_all _ => (¡h.image) ¡hx.ext)
    ((grad_cost _ _).1.trans (h.phase hx).fderiv.val) ?_
  have v := ((h.rate 4).accuracy.phase b false x (hx.field.and ha)).val
  have j := v.trans ((absorb run_unit _ _).trans (.of_ev_eq w.scale.a_pow))
  refine .trans (.of_abs_le (.of_forall fun [_] => ?_)) j
  change _ ≤ |‖Bank.Eik (u.args w.site b w.scale.a (x,0))‖|
  rw [Film.args, eik_phase, Real.norm_eq_abs, abs_abs]; exact le_rfl

end Pose

/-! ## Cartesian profiles into chambers -/

lemma Clear.near (hx : Clear w b x) (hw : w.Online) :
    Ev (∀ᶠ y in 𝓝 x, putAt b y ∈ w.site.exterior) :=
  filter_all _ =>
    (contDiff_putAt b).continuous.continuousAt ((¡(open_ext hw)).mem_nhds ¡hx.ext)

section Display

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (X → ℝ)} {z z' : Hy (X → E)} {Z : Hy (X × ℝ → E)}

lemma quiet (k : Display w u a z z' Z) (hx : Clear w b x)
    (n : ¬Ev (putAt b x ∈ w.site.aperture)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ s t, exposeAt b Z (y,s) = exposeAt b Z (y,t)) :=
  filter_all _ =>
    (contDiff_putAt b).continuous.continuousAt.eventually
      ((¡k.quiet) _ ¡hx.ext ¡(ev_not.mpr n))

lemma Pose.focus [FieldAPI] [SightAPI] (h : Pose w d G R u)
    (k : Display w u a z z' Z) (hx : Clear w b x)
    (low : a (putAt b x) ≲[w.scale.sub] 1) :
    Focus w.scale b (φ w.site u) z z' Z x where
  phase := h.phase hx
  fast θ := ((cjfast_put (view_disk hx.view)).mp ((k.jet hx.ext θ).mono low)).jet
  slow := ((cj_put (view_disk hx.view)).mp ((k.slow hx.ext).mono low)).jet
  read := filter_all _ => (¡(hx.near h.online)).mono fun _ hy => (¡k.eval) _ hy
  per := filter_all _ => (¡(hx.near h.online)).mono fun _ hy => (¡k.per) _ hy
  mean := filter_all _ => (¡(hx.near h.online)).mono fun _ hy => ((¡k.mean) _ hy).symm
  pulse := by
    by_cases n : Ev (putAt b x ∈ w.site.aperture)
    · exact .inl (h.pulse hx n)
    · exact .inr (quiet k hx n)

end Display

namespace Pose

variable (h : Pose w d G R u) {f : Hy Fabric}
include h

section Exposure

variable [FieldAPI] [SightAPI] (k : Negative w r u f c m C)
include k

lemma roll (b : Bool) (x : Hy X) (hx : Clear w b x) :
    Focus w.scale b (φ w.site u) c m C x :=
  h.focus k.toDisplay hx .rfl

lemma fire [Bank.SafeAPI] :
    Launch w.scale r.side r.cue.size G c
      (φ w.site u ∘ putAt r.side) (lift r.side C) := by
  have seam {x : Hy X} (hx : Seam r.cue.size x) :
      Ev (putAt r.side x ∈ r.cue.brim) :=
    Ev.mono hx fun e => ⟨x, e, rfl⟩
  refine h.toTemp.launch (radius r)
    (fun _ hx => h.roll k _ _ (clear_band h.online _ hx)) ?_
    (fun _ hx => k.trace (seam hx)) ?_
  · intro x hx
    have t := clear_band h.online r.side hx
    by_cases n : Ev (putAt r.side x ∈ w.site.aperture)
    · exact .inl (h.null t n)
    · exact .inr (quiet k.toDisplay t n)
  · intro x hx
    have t := clear_band h.online r.side (hx.band (radius r))
    have g := jnorm_cost h.report.toFrameReport t.view
      (cj_diff (k.slow t.ext) (cart_ne r.side x))
    exact (g.mono w.level_le_poly).trans_strict (k.trace_mean (seam hx))

lemma sensor [Brick.Sense] (hc : Plaid w.site.K c) :
    CdNegl w.site.K (f - w.box.act c) := by
  refine h.toCalyx.acquire m k.tape ?_
    (fun b x hx => h.roll k b x (clear_foot h.online b hx))
  have mc : Ev (∀ x ∈ w.site.exterior, ContinuousAt m x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (cj_diff (k.slow hx) (hx.mono fun e => ext_ne e)).mono fun g => g.continuousAt
  filter_upwards [mc, hc.cd, feet h.online] with _ mc cc t b x hx
  exact ((cc.contDiffAt (ext_ne (t b hx))).continuousAt.sub
    (mc x (t b hx))).continuousWithinAt

end Exposure

/-! ## Gauge costs -/

lemma gauge : Plaid w.site.K (gau w.site.T G) :=
  ⟨h.film.gau h.film.d,
    filter_all _ => gau_isCd ¡h.film.good ¡h.report.rawOK.cd_d (by simpa using ¡h.cd)⟩

lemma calib : Plaid w.site.K w.site.mint.calib :=
  let t := h.report.base
  ⟨CdPoly.neg (fun k => (t.gau t.d k).mono w.level_le_poly),
    filter_all _ => (gau_isCd ¡t.good ¡h.report.rawOK.cd_d
      (by simpa using ¡h.report.rawOK.cd_base)).neg⟩

lemma target : Plaid w.site.K (actual w.site G u) := by
  have k := h.size
  exact h.gauge.add (h.calib.add (wide run_unit k.β.toWide false))

lemma echoed : Ev (Echo w.site.ticks (actual w.site G u)) := by
  have k := h.size
  have g := h.report.rawOK
  filter_upwards [h.gust.echo, g.echo_d, g.echo_base, k.β.twist] with _ e t b i
  intro x
  exact congrArg₂ (· + ·) (gau_echo t e x) (congrArg₂ (· + ·)
    (congrArg Neg.neg (gau_echo t b x)) (echo_run (s := w.site) i x))

lemma beta : u.β ≺₀g[w.scale.sub, cdGauge 1] 1 := by
  have k := h.size
  refine .tiny_of_cnorm ((wide run_unit k.β.toWide false).poly.isCd 1) fun x hx => ?_
  have z := ((cj_iff hx).mp (k.slow.β false x hx)).2 1
  exact .inr ((z.trans (absorb run_unit x _)).trans_strict (square w))

lemma dew (negl : CdNegl w.site.K (actual w.site G u)) : w.desk.Dew G := by
  refine ((Tiny.cdn 1).sub ((negl 1).little_mono w.scale.sub_le) h.beta).congr ?_
  exact .of_forall fun [_] => by
    rw [actual, Bank.Mint.calib, add_sub_assoc, add_sub_cancel_right, sub_eq_add_neg]
    rfl

lemma reply_cost {H : Hy Fabric} (hz : Ev (‖j.z‖ = 1))
    (hr : Optic.Rate w (.reply j) d 0 u v)
    (p : Plaid w.site.K H) (i : Bool) : Plaid w.site.K (reply w.site G H (v i)) := by
  have k := hr.level
  exact .add
    ⟨h.film.lin h.film.d p.poly, filter_all _ =>
      lin_isCd ¡h.film.good ¡h.report.rawOK.cd_d (by simpa using ¡h.cd)
        (by simpa using ¡p.cd)⟩
    (wide (r := .reply j) hz k.β.toWide i)

end Pose

/-! ## Closure -/

lemma dry [FieldAPI] (hj : j.Valid w d) (hp : ¬j.pin) (i : Bool) :
    Dry w.scale j.side 0.13 (j.f i) := by
  have hz : Ev (‖(Ask.reply j).z‖ = 1) := (hj.ctrl hp).mono fun e => e.1
  constructor
  · filter_upwards [hj.support] with _ s x hx
    simpa only [ite_eq_right hp, show (0.130 : ℝ) = 0.13 by norm_num] using s i x hx
  · intro x hx
    exact ((cj_put (view_disk hx.field)).mp
      ((hj.wide.jets i _ (cart_ne j.side x)).mono (light hz _))).jet

structure Closed (w : Theater) (G : Hy Fabric) (u : Hy Film) : Prop where
  error : CdNegl w.site.K (actual w.site G u)
  tape : CdNegl w.site.K u.j
  vacuum : CdNegl w.site.K (grav G)
  dew : w.desk.Dew G
  recovered : Recovery w (tone w.site u) (reel w.site w.site.K⁻¹ u)

lemma Closed.muffled (z : Closed w G u) (n : ℕ) : Muffled w n u :=
  ⟨tape_many z.tape _, fun _ hx => test_of_negl (z.recovered.mean _ hx) (many w _)⟩

section Closure

variable [FieldAPI] [SightAPI]
variable [Bank.SafeAPI] [Brick.Valve] [Brick.Sense] [Render.Gravity.API] [ProjectionAPI]

lemma Pose.finish (h : Pose w d G R u) : Closed w G u := by
  have k := ProjectionAPI.negative h.toLast
  obtain ⟨e, t, g⟩ := h.toCalyx.close charts h.target h.echoed h.residual
    (h.sensor k h.target) (h.fire k)
  exact ⟨e, t, g, h.dew e, recovery h.online e (h.roll k)⟩

end Closure

/-! ## Border listening -/

open MeasureTheory

lemma listened {s : Site} {B : Replay.Band} (g : Replay.Band.Patch s.period B.sense)
    (b : Bool) (f : Fabric)
    (int : Integrable fun x => feel s b B x (f (putAt b x))) :
    s.listen b B f = ∫ x, feel s b B x (f (putAt b x)) := by
  have e : (fun x => feel s b B x (f (putAt b x))) =
      (fun x => B.sense x ⬝ᵥ s.ch b f x) := by
    funext x
    change B.sense x ⬝ᵥ s.mint.T b x *ᵥ f (putAt b x) = _
    by_cases n : B.sense x = 0
    · simp only [n, zero_dotProduct]
    · rw [Site.ch_apply, ite_eq_left ((g.support x n).trans (by norm_num))]
  rw [e] at int ⊢
  exact B.peek_eq int

abbrev SiteOf (j : Job) : Hy (Set X) := tsupport j.band.sense

section Patch

variable (g : w.Challenge w.anchor.toll d j.side j.z j.band j.defect)
include g

lemma patch : Ev (Replay.Band.Patch w.site.period j.band.sense) :=
  g.replay.guardBand.mono fun e => e.sense

lemma patch_cell : Ev (SiteOf j ⊆ Storm.cell w.site.period) :=
  (patch g).mono fun e x hx =>
    cell_of_disk ((patch_span e hx).1.trans (by norm_num)) (patch_span e hx).2

lemma patch_clear (hx : Ev (x ∈ SiteOf j)) : Clear w j.side x := by
  have f : Ev (x ∈ Way.field) :=
    filter_all _ => lt_of_le_of_lt (patch_span ¡(patch g) ¡hx).1 (by norm_num : (0.12 : ℝ) < 0.138)
  refine ⟨f, ?_⟩
  filter_upwards [f, g.replay.guardBand, hx] with _ f guard hx
  exact ⟨j.side, x, ⟨f, fun i hi e a =>
    (guard.avoids i hi e x (w.site.way.diamond_mono i (by norm_num [Way.L])
      (w.site.way.hole_diamond i a))).2 hx⟩, rfl⟩

lemma wind (hw : w.Online) : Wind w (.reply j) :=
  ⟨hw.climate.toFair, filter_all _ =>
      (Real.one_le_exp (mul_nonneg (zero_le_one.trans ¡hw.cert.one_le_toll)
        (zero_le_one.trans (¡hw.climate.regular).one_le_period))).trans ¡g.lower,
    g.upper⟩

end Patch

lemma Pose.peek [FieldAPI] [SightAPI] (h : Pose w d G R u)
    (g : w.Challenge w.anchor.toll d j.side j.z j.band j.defect)
    {f n : Hy Fabric} {Z : Hy (X × ℝ → T10)} (k : Display w u (w.site.weight j.z) f n Z) :
    w.site.listen j.side j.band f - w.site.listen j.side j.band n ≺[w.scale.poly] 1 := by
  have det : Detector w.scale (φ w.site u ∘ putAt j.side) (f ∘ putAt j.side)
      (n ∘ putAt j.side) (exposeAt j.side Z) (SiteOf j) (feel w.site j.side j.band) := {
    compact := (patch g).mono fun e => e.compact
    vol := (cell_vol (h.online.climate.ticks.map fun p => shift p) (patch_cell g)).mono
      w.level_le_sub
    supp := .of_forall fun [_] => feel_support _ _ _
    jet := fun hx => feel_jet h.report (patch_clear g hx) (g.replay.sense.jets _)
    roll := fun hx =>
      let t := patch_clear g hx
      h.focus k t ((wind g h.online).weight_tile (view_disk t.view)
        (filter_all _ => ((¡(patch_cell g)) ¡hx).1)).1 }
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) det.listen
  filter_upwards [patch g, det.integrable] with _ p i
  rw [← map_sub]
  exact listened p _ _ i

/-! ## Assembling -/

public theorem expose [ProjectionAPI] [FieldAPI] [SightAPI]
    [WeatherAPI] [PlateAPI] [SnowAPI]
    [Bank.SafeAPI] [Brick.Valve] [Brick.Sense] [Render.Gravity.API] :
    SealAPI where
  close g := by
    obtain ⟨R, h⟩ := pose g
    have z := h.finish
    exact ⟨z.error, z.tape, z.vacuum, z.dew, z.muffled⟩
  free j v i H L g hj hp hr poly cd image hL res := by
    obtain ⟨R, h⟩ := pose g
    have z := h.finish
    obtain ⟨_, _, k⟩ := ProjectionAPI.free j v i H g hj hp hr image (z.recovered.trace _)
    have sen := h.reply_cost ((hj.ctrl hp).mono fun e => e.1) (hr 0) ⟨poly, cd⟩ i
    have adj := h.sensor k sen
    have l := h.fire k
    have m : (Ask.reply j).cue.size = 0.13 := by simp [Ask.cue, Cue.size, hp]
    rw [m] at l
    exact ⟨sen.poly, h.toCalyx.free charts z.vacuum ⟨poly, cd⟩ radius_free (dry hj hp i)
      hL sen res adj l, adj⟩
  peek j v i H g hj hp hr image := by
    obtain ⟨R, h⟩ := pose g
    obtain ⟨_, k⟩ := ProjectionAPI.pin j v i H g hj hp hr image
    refine Budget.Bound.trans_strict (.of_ev_eq ?_) (h.peek (hj.challenge hp) k)
    exact ((hr 0).border j rfl hp).listen.mono fun e => by rw [e i]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rim.Seal.expose

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Seal
