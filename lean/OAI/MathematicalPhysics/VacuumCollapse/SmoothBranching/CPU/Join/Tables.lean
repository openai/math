module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Join.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.JoinAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.JoinExecAPI

/-!
# Join tables and corrections

The projection method (`Desk`) gives both columns for the servo matching
error and the corrections actually used to bridge the replay interval.
Everything works on a written stack at its destination origin.

We assemble this at arbitrary indices, estimate the ingredients at a live
write, prove the analytical tests on the tables, and verify the promised
correction equations. The same estimates will be available to the proof of
computability; we are not asserting any accuracy on hypothetical inputs,
for instance on unresolved very high frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped FilterAll RealArith Ultra.UPar

section
open scoped Extensions.Matrix

open Ultra Param Weyl Cal Bridge Low
open Hamel Filter Set
open scoped FastPath FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

local notation "X" => EAlg.SymIx

/-! ## Construction

In the conventions of `Desk`, we need nominal and first variation paths
to generate the tests and the patch.
* For transmission these inputs are raw pulses `nom` and `var`.
* For reception we start from `hub` (nominal playing amplitude) and
  `leaf` (indirect change); we need to source the commutator with the
  desk step. Its nominal value is `inbound` and its linearization is
  `returnMap`. This last linearization, and also the desk solutions
  themselves, involve `slope`, the change of operator due to the field.
-/

variable {n : Type}

section
variable [Device] [Playback] [RedRead] [Motor]

section
variable [UIdx]

section
omit [Device] [Playback] [RedRead] [Motor] [UIdx]

def plate (i : ℤ) := cal.labelStack i

/-- Clip by depth as well as gain on the variable inputs. Then the
constructions in the join can work easily under a depth bound for *all*
times (while needing smoothness only on the band). -/
def clip (i : ℤ) (b : ℝ) : Word n →ₗ[ℝ] Word n :=
  WOp.cut fun z => z.depth ≤ ellDepth ∧ high (plate i) b z

def desk (i : ℤ) : Desk X TT where
  start := start i
  stop := stop i
  A := Motor.conn (plate i)
  K := Motor.flow (plate i)
  proj := proj (plate i) (origin i)
  inj := inj (plate i) (origin i)
  noise j t :=
    (principal (plate i) j t - Motor.base (plate i) j t).scale
      (Bridge.shift (plate i) (origin i - t))

def hub (i : ℤ) : Path X TT :=
  fun t => cam (plate i) (origin i - t) (Motor.center (plate i) t)

irreducible_def leaf (i : ℤ) : Pair →ₗ[ℝ] Path X TT :=
  LinearMap.pi fun t =>
    (rates (plate i)).moveIn (origin i - t) ∘ₗ clip i (-1.1) ∘ₗ
    LinearMap.proj t ∘ₗ LinearMap.snd ℝ Fld (Path X TT)

irreducible_def slope (i : ℤ) : Fld →ₗ[ℝ] Op X :=
  LinearMap.pi fun j => LinearMap.pi fun t =>
    WOp.scaleₗ (Bridge.shift (plate i) (origin i - t)) ∘ₗ clip i (-1) ∘ₗ
    LinearMap.proj t ∘ₗ LinearMap.proj j ∘ₗ Motor.slope (plate i)

end

omit [RedRead] [Motor] in
lemma leaf_eval (i) (v) (t) : leaf i v t =
    cam (plate i) (origin i - t) (clip i (-1.1) (v.2 t)) := by
  rw [leaf]; rfl

omit [RedRead] in
lemma slope_eval (i) (m) (j) (t) : slope i m j t =
    (clip i (-1) (Motor.slope (plate i) m j t)).scale
      (Bridge.shift (plate i) (origin i - t)) := by
  rw [slope]; rfl

def pairSlope (i : ℤ) : Pair →ₗ[ℝ] Op X :=
  slope i ∘ₗ LinearMap.fst ℝ Fld (Path X TT)

def inbound (i : ℤ) := (desk i).ask (hub i)

def returnMap (i : ℤ) :=
  (desk i).inquire (hub i) (leaf i) (pairSlope i)

lemma return_apply (i) (v) : returnMap i v =
    (desk i).ask (leaf i v) + brkt (desk i).step (slope i v.1) (hub i) :=
  (desk i).inquire_apply (hub i) (leaf i) (pairSlope i) v

def coupons [Pulse] (i : ℤ) : Coupons where
  ramp := (desk i).step
  defect := (desk i).H
  sale l m := (desk i).patch rounds (Pulse.nom i l) (Pulse.var i l m) (slope i m)
  grab v := (desk i).patch rounds (inbound i) (returnMap i v) (slope i v.1)

end

/-- Run both sources at the desk to form all four tables. -/
@[instance_reducible] public def tables [Pulse] : Tables where
  send0 i l := (desk i).obs rounds (Pulse.nom i l)
  send1 i l := (desk i).entry rounds (Pulse.nom i l) (Pulse.var i l) (slope i)
  recv0 i := (desk i).obs rounds (inbound i)
  recv1 i := (desk i).entry rounds (inbound i) (returnMap i) (pairSlope i)

attribute [local instance] tables

section
variable [Pulse] [UIdx]

def outAdj (i) (l) (m) :=
  (desk i).adjust rounds (Pulse.nom i l) (Pulse.var i l m) (slope i m)

def inAdj (i) (v) :=
  (desk i).adjust rounds (inbound i) (returnMap i v) (slope i v.1)

lemma send_eq (i) (l) (m) :
    send1 i l m = (desk i).obs rounds (outAdj i l m) :=
  (desk i).entry_apply rounds _ _ _ _

lemma recv_eq (i) (v) :
    recv1 i v = (desk i).obs rounds (inAdj i v) :=
  (desk i).entry_apply rounds (inbound i) (returnMap i) (pairSlope i) v

lemma clipped_coupons (i) : clipped i (coupons i) :=
  ⟨fun _ ht => (desk i).step_zero
      (ht.trans (sub_le_sub_left (by norm_num) _)),
    fun _ ht => (desk i).step_one ht,
    fun _ ht => ⟨fun _ _ => (desk i).patch_zero _ _ _ _ ht,
      fun _ => (desk i).patch_zero _ _ _ _ ht⟩⟩

end

end

attribute [local instance] tables
variable {i : Hy ℤ} {l : Hy Lane}
variable {a b c t u : Hy ℝ}

/-! ## Timing, motion and the nominal equation -/

section
variable [Device] [Playback] [RedRead] [Motor] [Scale]

/-- Facts in use at a live write. -/
structure Live (i : Hy ℤ) : Prop where
  alive : AliveStack i
  device : DeviceOK
  dates : Dates i
  valid : Ev ((rates (plate i)).Valid invHalf)
  bound : ‖rates (plate i)‖ ≲[sub] 1
  flight : Flight (plate i)
  motor : MotorOK

lemma live [DeviceOK] [DatesOk] [RatesOk] [FlightOk] [MotorOK] (h : AliveStack i) :
    Live i :=
  ⟨h, inferInstance, DatesOk.dates h,
    RatesOk.valid h.plate, (RatesOk.bound h.plate).mono level_le_sub,
    FlightOk.at_plate h.plate, inferInstance⟩

namespace Live
variable (h : Live i)
include h

lemma run : RunsMotor (plate i) :=
  have := h.motor
  MotorOK.run h.alive.plate

lemma calibrated : Calibrated (plate i) :=
  have := h.motor
  MotorOK.calibrated h.alive.plate

lemma sep : Ev (start i + 1 ≤ stop i) := by
  have hA : Ev (1 ≤ 100000 * (A : ℝ)) := by upar
  exact filter_all _ =>
    le_sub_iff_add_le'.mp ((one_le_mul_of_one_le_of_one_le ¡hA
      (¡(h.alive.ok.hugeL _ (.const 1))).le).trans ¡h.dates.long)

lemma band_thick (ht : Ev (t ∈ (desk i).band)) (hu : Lim (u-t)) :
    Ev (u ∈ shortBand i) := by
  obtain ⟨C, hC, e⟩ := (Budget.level YY).bound_one.mp hu
  have big := h.alive.ok.hugeL _ (hC.map (fun c => ((4 + c) / 10)^2))
  exact filter_all _ => by
    have b := Real.le_sqrt_of_sq_le (¡big).le
    have v : t ∈ Ioo (start i - 4) (stop i + 2) := ¡ht
    constructor
    · rarith [b, (abs_le.mp ¡e).1, v.1]
    · rarith [b, (abs_le.mp ¡e).2, v.2]

lemma band (ht : Ev (t ∈ (desk i).band)) : Ev (t ∈ shortBand i) :=
  h.band_thick ht (by simp only [sub_self]; exact .zero)

lemma near (ht : Ev (t ∈ (desk i).band)) : NearTime (start i) t :=
  h.dates.short _ (h.band ht)

lemma ready : Ev (desk i).Ready :=
  filter_all _ =>
    ⟨¡h.sep, fun t => by
      simp only [desk, proj, inj]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (RedRead.slow _ _), (¡h.run.left) t,
        Matrix.mul_one, ← Frame.Rates.rot_add, sub_add_sub_cancel, sub_self, Frame.Rates.rot_zero],
      ¡h.run.identity, ¡h.run.cocycle, ¡h.run.deriv,
      fun _ => (¡h.run.continuous).comp (continuous_const.prodMk continuous_id)⟩

lemma fade (e : Ev (u ≤ t)) :
    ‖(desk i).fast t u‖ ≲[sub] Real.exp (-(t-u)) := by
  refine Budget.Bound.trans (.of_ev_eq ?_) ((h.run.fast e).trans (.of_le ?_ ?_))
  · exact .of_forall (by
      intro
      simp only [Desk.fast, desk, proj, inj]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (Motor.lift _ _), ← Frame.Rates.rot_add,
        sub_add_sub_cancel])
  · exact .of_forall (Real.exp_pos _).le
  · exact e.mono fun v => Real.exp_le_exp.mpr (by rarith [v])

end Live
end

lemma cap_std : Std YY cap := by upar
lemma le_order : Ev (cap ≤ pulseJets + 100) := by upar
lemma ell_std : Std 1255 ellDepth := by upar

lemma col_big {d : Hy ℕ} (hd : Std 1255 d) : Ev (d ≤ colDepth) :=
  (hd.lt_giant (l := 1259) (by decide)).mono le_of_lt

lemma Slim.col {x : Hy (Path X n)} (h : Slim x) : Ev (Fits colDepth x) := by
  obtain ⟨_, hd, e⟩ := h
  exact filter_all _ => (¡e).mono ¡(col_big hd)

section
variable [Scale] [Fact Scale.Ok]

lemma motion : Jet cap 0 0 (fun v => (u - v) - (u - t)) t :=
  Jet.id_sub.neg.congr (.of_forall (.of_forall fun _ => by rarith))

variable [Device] [Playback] [RedRead] [Motor]

namespace Live
variable (h : Live i)
include h

omit [Fact Scale.Ok] in
lemma freq : (rates (plate i)).ω ≲[sub] 1 :=
  (Budget.Bound.trans (.of_abs_le (.of_forall (le_abs_self _))) (bound_rate_ω _)).trans h.bound

lemma project (t : Hy ℝ) : Jet cap ρ 0 (desk i).proj t :=
  (jet_matrix_mul (jet_rot h.freq motion cap_std)
    ((h.run.slow_jet t).of_le le_order) cap_std).mono rho_nonneg (.of_forall (zero_add _).ge)

lemma inject (t : Hy ℝ) : Jet cap ρ 0 (desk i).inj t :=
  (jet_matrix_mul ((h.run.lift_jet t).of_le le_order)
    (jet_rot h.freq (Jet.id_sub.congr (.of_forall (.of_forall fun _ => by rarith))) cap_std)
    cap_std).mono rho_nonneg (.of_forall (zero_add _).ge)

end Live
end

/-! ### Motion prices -/

/-- A uniform lower price b for motion to the destination at gain c or up. -/
def Profit (c b : Hy ℝ) : Prop :=
  Ev (∀ q ∈ Icc (1 - 1.03 * δ) (1 - 0.97 * δ), b ≤ q * c)

lemma profit_nom : Profit (0.01 * α) (2*β) := by
  have lo : Ev (2*β ≤ (1 - 1.03 * δ) * (0.01 * α)) := by upar
  have z : Ev (0 ≤ 0.01 * α) := by upar
  exact filter_all _ => fun _ w =>
    (¡lo).trans (mul_le_mul_of_nonneg_right w.1 ¡z)

lemma profit_slope : Profit (-1) (-1 + 0.97 * δ) :=
  .of_forall fun _ w => by rarith [w.2]

lemma profit_leaf : Profit (-1.1) (-1.1) := by
  have up : Ev (1 - 0.97 * δ ≤ 1) := by upar
  exact up.mono fun v _ w =>
    le_trans (one_mul _).ge
      (mul_le_mul_of_nonpos_right (w.2.trans v) (by show (-1.1 : ℝ) ≤ 0; norm_num))

section
variable [Device] [Playback] [RedRead] [Motor] [Scale]

structure Aimed [Fintype n] (i : Hy ℤ) (c a : Hy ℝ) (x : Hy (Path X n)) : Prop where
  depth : Ev (Fits ellDepth x)
  high : Ev (∀ t, (x t).On (Bridge.high (plate i) c))
  jet {t : Hy ℝ} : Ev (t ∈ (desk i).band) → Jet cap 0 a x t

namespace Aimed
variable [Fact Scale.Ok]

lemma price [Fintype n] {x : Hy (Path X n)}
    (hx : Aimed i c a x) (h : Live i) (p : Profit c b) (ht : Ev (t ∈ (desk i).band)) :
    ScalePrice b (Bridge.shift (plate i) (origin i - t)) x t := by
  obtain ⟨_, _, w, e⟩ := h.flight.stack h.alive t (h.band ht)
  have z : Ev (0 ≤ 1 - 1.03 * δ) := by upar
  exact (ScalePrice.gain scaleOk h.valid e
    (filter_all _ => (¡z).trans (¡w).1)
    (hx.high.mono fun y => .of_forall y)).mono scaleOk
    (filter_all _ => (¡p) _ ¡w)

omit [Fact Scale.Ok] in
lemma shallow [Fintype n] {x : Hy (Path X n)} (hx : Aimed i c a x) :
    Shallow x t :=
  Slim.shallow ⟨_, ell_std, hx.depth⟩

lemma scale {x : Hy (Path X X)} (hx : Aimed i c a x) (h : Live i) (p : Profit c b) :
    Track (desk i) false (a+b)
      (fun u => (x u).scale (Bridge.shift (plate i) (origin i - u))) :=
  ⟨⟨_, ell_std,
      hx.depth.mono fun w u => (WOp.depth_scale ..).le.trans (w u)⟩, by simp,
    fun v hk =>
      (((hx.jet v).word_scale_speed hx.shallow cap_std h.bound motion
        (hx.price h p v)).mono_p rho_nonneg).of_le (le_cap hk)⟩

lemma move {x : Hy (Path X TT)} (hx : Aimed i c a x) (h : Live i) (p : Profit c b) :
    Track (desk i) false (a+b)
      (fun u => cam (plate i) (origin i - u) (x u)) :=
  ⟨⟨_, ell_std,
      hx.depth.mono fun w u => (Frame.Rates.depth_moveIn ..).le.trans (w u)⟩, by simp,
    fun v hk =>
      (((hx.jet v).word_moveIn hx.shallow cap_std h.bound motion
        (hx.price h p v)).mono_p rho_nonneg).of_le (le_cap hk)⟩

end Aimed
end

section
variable [UIdx] [Motor]

lemma principal_depth (s) (j) (t) :
    (Bridge.principal s j t).depth = 0 := by
  unfold Bridge.principal
  split
  · rw [WOp.depth_neg, WOp.depth_C]
  · split
    · exact WOp.depth_one
    · exact WOp.depth_zero

lemma principal_scale (s) (j) (t) (v) :
    (Bridge.principal s j t).scale v = Bridge.principal s j t := by
  unfold Bridge.principal
  split
  · rw [WOp.scale_neg, WOp.scale_C]
  · split
    · rw [WOp.scale_one]
    · rw [WOp.scale_zero]

variable [Device] [Playback] [RedRead]

lemma hub_residual (i) (t) :
    (hub i - (desk i).lift) t =
      cam (plate i) (origin i - t)
        (Motor.center (plate i) t - WOp.C (Motor.lift (plate i) t)) := by
  unfold cam
  rw [Pi.sub_apply, map_sub, Frame.Rates.moveIn_def _ _ (WOp.C _), WOp.scale_C, neg_sub,
    ← WOp.C_mul]
  rfl

end

variable [Device] [Playback]

lemma clip_plain [UIdx] {x : Word n} {i : ℤ} {b : ℝ}
    (d : x.depth ≤ ellDepth) (o : x.On (Bridge.high (plate i) b)) :
    clip i b x = x :=
  ((WOp.depth_le.mp d).and o).cut_eq

variable [RedRead] [Motor]

section
variable [Scale] [Fact Scale.Ok]

lemma aimed_clip [Fintype n] {x : Hy (Path X n)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ (desk i).band) → Jet cap 0 a x t) :
    Aimed i b a (fun t => clip i b (x t)) :=
  ⟨.of_forall (fun _ => WOp.depth_le.mpr ((WOp.on_cut _ _).mono fun _ => And.left)),
    .of_forall (fun _ => (WOp.on_cut _ _).mono fun _ => And.right),
    fun v => (h _ v).word_cut _⟩

namespace Live
variable (h : Live i)
include h

lemma principal_jet (j : Fin 3) :
    Jet cap 0 0 (Bridge.principal (plate i) j) t := by
  unfold Bridge.principal
  by_cases e : j = 0
  · simp only [e, ↓reduceIte]
    exact ((h.run.conn_jet t).of_le le_order).word_C.neg
  simp only [e, ↓reduceIte]
  exact Jet.const (Cost.const _)

lemma aimed_noise (j : Fin 3) :
    Aimed i (0.01 * α) 0
      (fun u => Bridge.principal (plate i) j u - Motor.base (plate i) j u) :=
  ⟨h.calibrated.base_depth.mono (fun v _ =>
      WOp.depth_sub_le ((principal_depth ..).le.trans (Nat.zero_le _)) (v _ _)),
    h.calibrated.base_high.mono (fun v u => by simpa only [neg_sub] using (v j u).neg),
    fun _ => (h.principal_jet j).sub ((h.calibrated.base_jet ..).of_le le_order)⟩

lemma good : Good (desk i) where
  ready := h.ready
  short := Cost.of_real_one (h.dates.stop_near.bound scaleOk)
  long := filter_all _ =>
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (¡scaleOk.L_pos).le)
      ¡h.dates.long
  proj := h.project
  inj := h.inject
  conn t := ((h.run.conn_jet t).of_le le_order).mono_p rho_nonneg
  fast := h.fade
  flow := h.run.flow_jet
  noise j :=
    ((h.aimed_noise j).scale h profit_nom).mono (.of_forall (zero_add _).ge)

omit [Fact Scale.Ok] in
lemma noise_fits : Ev (∀ j, Fits ellDepth ((desk i).noise j)) :=
  h.calibrated.base_depth.mono fun v j t =>
    (WOp.depth_scale ..).le.trans (WOp.depth_sub_le
      ((principal_depth ..).le.trans (Nat.zero_le _)) (v j t))

/-! ## Reception -/

lemma aimed_center :
    Aimed i (0.01 * α) 0
      (fun u => Motor.center (plate i) u - WOp.C (Motor.lift (plate i) u)) :=
  ⟨h.calibrated.center_depth.mono (fun v _ =>
      WOp.depth_sub_le (v _) ((WOp.depth_C _).le.trans (Nat.zero_le _))),
    h.calibrated.center_high,
    fun _ =>
      ((h.calibrated.center_jet _).sub (h.run.lift_jet _).word_C).of_le le_order⟩

lemma raised : Track (desk i) false (2 * β) (hub i - (desk i).lift) :=
  ((h.aimed_center.move h profit_nom).of_eq
    (.of_forall (funext (hub_residual i)))).mono (.of_forall (zero_add _).ge)

lemma center : Track (desk i) false 0 (hub i) :=
  ((h.raised.mono (by upar)).add h.good.lift).of_eq (.of_forall (sub_add_cancel ..).symm)

lemma incoming : Track (desk i) true 0 (inbound i) := h.good.ask h.center

lemma incoming_diff : Track (desk i) true β (inbound i - (desk i).H) := by
  refine Track.of_eq
    ((h.raised.bump.mono (by upar)).sub
      ((h.good.noise.bracket h.center).mono (by upar))) ?_
  exact .of_forall (by
    intro
    rw [inbound, Desk.ask_apply, Desk.H, map_sub, sub_right_comm])

lemma received [Pulse] : Bill 0 (recv0 i) :=
  h.good.obs h.incoming

lemma received_diff [Pulse] : Cost β (recv0 i - 1) := by
  refine (((h.good.obs_sub_test h.incoming).cost.mono (.of_forall (zero_add _).ge)).add
    (h.good.test h.incoming_diff).cost).of_eq ?_
  exact h.ready.mono fun g => by
    rw [map_sub, sub_add_sub_cancel, ← Desk.mark_one, g.test_mark]
    rfl

end Live

/-- Read only in the short band of the matching argument itself. -/
def Lab (i : Hy ℤ) (a : Hy ℝ) (m : Hy Fld) :=
  Std YY a ∧ ∀ t : Hy ℝ, Ev (t ∈ shortBand i) → FldRead t a m

def Incoming (i : Hy ℤ) (a : Hy ℝ) (v : Hy Pair) :=
  Std YY a ∧ ReadsHere i a v

variable {m : Hy Fld} {v : Hy Pair}

omit [Playback] [RedRead] [Motor] [Fact Scale.Ok] in
lemma Incoming.lab (w : Incoming i a v) : Lab i a v.1 :=
  ⟨w.1, fun t e => (w.2 t e).1⟩

omit [Playback] [RedRead] [Motor] [Fact Scale.Ok] in
lemma lab_of_reads (ha : Std YY a) (w : Reads i l a m) : Lab i a m :=
  ⟨ha, fun t e => w t (filter_all _ =>
    Icc_subset_Icc (sub_le_sub ((¡ear_le) i l) le_rfl) le_rfl ¡e)⟩

namespace Live
variable (h : Live i)
include h

omit [Fact Scale.Ok] in
lemma varies (w : Lab i a m) (ht : Ev (t ∈ (desk i).band)) :
    VariesAt (plate i) m a t := by
  have := h.device
  have := h.motor
  exact MotorOK.varies h.alive.plate
    ⟨w.1, (h.near ht).alive h.dates.start_alive,
      fun u hu => w.2 _ (h.band_thick ht hu)⟩

omit [Fact Scale.Ok] in
lemma slope_eq (w : Lab i a m) (ht : Ev (t ∈ (desk i).band)) :
    Ev (∀ j, slope i m j t = (Motor.slope (plate i) m j t).scale
      (Bridge.shift (plate i) (origin i - t))) :=
  filter_all _ => fun j => by
    rw [slope_eval, clip_plain ((¡(h.varies w ht).depth) j) ((¡(h.varies w ht).on) j)]

lemma slope_run (w : Lab i a m) :
    Runs (desk i) (a + (-1 + 0.97 * δ)) (slope i m) :=
  fun j =>
    ((aimed_clip (fun _ ht => ((h.varies w ht).jet j).of_le le_order)).scale h
      profit_slope).of_eq (.of_forall (funext (slope_eval i m j)))

lemma leaf_track (w : Incoming i a v) :
    Track (desk i) false (a + -1.1) (leaf i v) :=
  ((aimed_clip
      (fun _ ht => (w.2 _ (h.band ht)).2.1.of_le (by upar))).move h profit_leaf).of_eq
    (.of_forall (funext (leaf_eval i v)))

lemma replying (w : Incoming i a v) :
    Track (desk i) true (a-2) (returnMap i v) :=
  (((h.good.ask (h.leaf_track w)).mono (by upar)).add
    (((h.slope_run w.lab).bracket h.center).mono (by upar))).of_eq
      (.of_forall (return_apply i v))

lemma in_adj (w : Incoming i a v) :
    Track (desk i) true (a-2) (inAdj i v) :=
  h.good.adjust h.incoming (h.replying w) (h.slope_run w.lab) (by upar)

lemma reply [Pulse] (w : ReadsHere i 0 v) : Bill (-2) (recv1 i v) :=
  ((h.good.obs (h.in_adj ⟨.const 0, w⟩)).mono (by upar)).of_eq (.of_forall (recv_eq i v))

end Live
end

/-! ### The pure-word test -/

/-- The covariance and cancellation on a pure variation. It is enough
that paths have some depth bound and that the field variation vanishes.
The leaf path, through the abstract report, receives the same right
action as the hub. -/
lemma pure_sum [Pulse] [UIdx] (i : ℤ) {v : Pair} (e : v.1 = 0)
    {d d' d''} (hd : Fits d (hub i)) (hd' : Fits d' (inbound i))
    (hd'' : ∀ j, Fits d'' ((desk i).noise j)) (Z : EndW) :
    recv1 i v + recv0 i * Z =
      (desk i).obs rounds ((desk i).ask (leaf i v + post Z (hub i))) := by
  rw [recv_eq, inAdj, Desk.adjust, return_apply, e]
  rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    add_zero, sub_zero, map_add, Desk.ask_post _ hd, map_add]
  exact congrArg (_ + ·) ((desk i).obs_post hd'' rounds hd' Z).symm

variable {m : Hy Fld} {v : Hy Pair}

omit [RedRead] [Motor] in
lemma slim_leaf : Slim (leaf i v) :=
  ⟨_, ell_std, .of_forall fun t => by
    change (leaf i v t).depth ≤ _
    rw [leaf_eval, cam, Frame.Rates.depth_moveIn]
    exact WOp.depth_le.mpr ((WOp.on_cut _ _).mono fun _ => And.left)⟩

def Clear (i : Hy ℤ) (v : Hy Pair) :=
  ∀ t : Hy ℝ, Ev (t ∈ (desk i).band) →
    Ev ((v.2 t).depth ≤ ellDepth ∧ (v.2 t).On (Bridge.high (plate i) (-1.1)))

lemma Clear.clean (w : Clear i v) :
    Ev (∀ t ∈ (desk i).band, leaf i v t = cam (plate i) (origin i - t) (v.2 t)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e =>
    (w _ e).mono fun d => by rw [leaf_eval, clip_plain d.1 d.2]

omit [Device] [RedRead] [Motor] in
lemma high_weaken [UIdx] (s : Plate) {x : Word n} (e : x.On (Bridge.high s (-1))) :
    x.On (Bridge.high s (-1.1)) :=
  e.mono fun _ v => le_trans (by norm_num) v

namespace Live
variable [Scale] [Fact Scale.Ok] (h : Live i)
include h

lemma pure_track {Z : Hy EndW} (hz : Glint Z) (hc : Cost (-10) Z) :
    Track (desk i) false (10000 * (A : ℝ))
      (leaf i (shadow (plate i) (origin i) Z) + post Z (hub i)) := by
  have := h.motor
  have ward {t : Hy ℝ} (e : Ev (t ∈ (desk i).band)) :=
    MotorOK.ward h.alive hz hc (e.mono fun v => Ioo_subset_Icc_self v)
  have cl : Clear i (shadow (plate i) (origin i) Z) :=
    fun _ e => (ward e).depth.and ((ward e).on.mono (high_weaken _))
  have slim : Slim (fun _ : ℝ => Z) := by
    have big : Ev (1 ≤ invHalf) := by upar
    exact ⟨invHalf + 1, by upar, filter_all _ => fun _ =>
      le_trans (congrArg _ (¡hz)).ge (WOp.depth_glint_le _ _ ¡big)⟩
  refine ⟨slim_leaf.add ?_, by simp, fun e hk => ?_⟩
  · exact (h.center.slim.mul slim).congr
      (.of_forall (funext fun _ => by rw [post_eval, mulPath_eval]))
  · have v := ((ward e).match_jet.mono_p rho_nonneg).of_le
      ((le_cap hk).mono (le_trans · (Nat.le_add_right _ 10)))
    exact v.congr (filter_all _ =>
      ((desk i).open_band.eventually_mem ¡e).mono fun u eu => by
        rw [Pi.add_apply, (¡cl.clean) u eu, post_eval]
        rfl)

/-- The pure test. Waking a glint, the field component is exactly
zero. That removes the slope *everywhere*, not just to low order. The
indirect change that remains then fights a right action by that glint;
their cancellation is through `MotorOK.ward`. -/
lemma pure_cost [Pulse] [WakeOk] {Z : Hy EndW} (hz : Glint Z) (hc : Cost (-10) Z) :
    Cost (10000 * (A : ℝ))
      (recv1 i (shadow (plate i) (origin i) Z) + recv0 i * Z) :=
  (h.good.obs (h.good.ask (h.pure_track hz hc))).cost.of_eq
    (filter_all _ =>
      pure_sum i ¡(WakeOk.pure h.alive.plate (origin i) _ hz)
        ¡h.center.slim.col ¡h.incoming.slim.col ¡h.noise_fits Z)

lemma reception [Pulse] [WakeOk] : Reception i where
  depth0 := col_big h.received.depth
  depth1 w := col_big (h.reply w).depth
  nom := h.received_diff.mono (by upar)
  cost w := (h.reply w).cost
  pure hz hc := (h.pure_cost hz hc).mono (by upar)

end Live

/-! ## Transmission

At nominal scale the report has an easy comparison to the raw test.
For the variation there is a second effect, as `slope` acts on the
solution for the nominal pulse. Even with a fast time scale in that
pulse this effect is higher-priced than the budget for variations.
-/

section
omit [Device] [Playback] [RedRead] [Motor]

/-! Sending-price arithmetic. In particular the variation budget is at
least one unit cheaper than nominal; even a slope term acting on
a pulse-height solution still comes out within that budget. -/

lemma nom_nonneg (l : Hy Lane) : Ev (0 ≤ nomPrice l) := by
  have z : Ev (0 ≤ 1 + 10 * q0) := by upar
  exact z.mono fun e => by unfold nomPrice; split; exact le_rfl; exact e

lemma var_gap (l : Hy Lane) : Ev (varPrice l + 1 ≤ nomPrice l) := by
  have n : Ev (-1 - q0 / 10 + 1 ≤ 0) := by upar
  have d : Ev (0 + 1 ≤ 1 + 10 * q0) := by upar
  exact filter_all _ => by unfold varPrice nomPrice; split; exact ¡n; exact ¡d

lemma var_min (l : Hy Lane) : Ev (-1 - q0 ≤ varPrice l) := by
  have n : Ev (-1 - q0 ≤ -1 - q0 / 10) := by upar
  have d : Ev (-1 - q0 ≤ 0) := by upar
  exact filter_all _ => by unfold varPrice; split; exact ¡n; exact ¡d

lemma dark_price (e : Ev (l.2 ≠ none)) :
    Ev (nomPrice l = 1 + 10 * q0 ∧ varPrice l = 0) :=
  e.mono fun v => ⟨ite_eq_right v, ite_eq_right v⟩

end

section
variable [Scale] [Fact Scale.Ok] [Pulse] [Meter] [PulseOk]

omit [Motor] in
lemma variation (hl : Job i l) (w : Reads i l a m) :
    Fires i l (a + varPrice l) (Pulse.var i l m) := by
  have v : Reads i l 0 (hh ^ (-a) • m) := fun _ e _ p q =>
    ((Jet.const (Cost.of_real (.refl _))).smul (w _ e _ p q) (by upar)).congr_cost
      (.of_forall (neg_add_cancel _))
  have f := PulseOk.var hl _ v
  have eq : Ev (Pulse.var i l m = hh ^ a • Pulse.var i l (hh ^ (-a) • m)) :=
    scaleOk.pos.mono fun pos => by
      rw [map_smul, smul_smul, ← Real.rpow_add pos, add_neg_cancel, Real.rpow_zero, one_smul]
  exact ⟨fun t => filter_all _ => by
      rw [¡eq, Pi.smul_apply]
      exact (WOp.depth_smul ..).trans ¡(f.depth t),
    fun t =>
      (((Jet.const (Cost.of_real (.refl _))).smul (f.jet t) cap_std).congr_cost
        (.of_forall (add_sub_assoc ..).symm)).congr
          (eq.mono fun e => .of_forall (congrFun e)),
    fun e => f.pin (filter_all _ => fun d => (¡e) (by
      rw [¡eq, Pi.smul_apply, d, smul_zero]))⟩

namespace Live
variable (h : Live i) (hl : Job i l)
include h hl

lemma zone (w : Mic ρ (Pulse.mark i l 0) t) :
    Ev (t ∈ Icc (start i) (stop i)) ∧ Lim (t - start i) := by
  have := h.device
  have v := PulseOk.cycle hl t (w.mono rho_nonneg)
  refine ⟨v.mono (fun e => ?_),
    Budget.Bound.trans (.of_ev_eq ?_) (cycle_delay t)⟩
  · unfold start stop
    refine ⟨e ▸ cal.time_le t, (cal.lt_time_add_one t).le.trans
      (cal.time_strictMono.monotone ?_)⟩
    rw [e]
    exact Int.add_one_le_of_lt (cal.write_lt_check _)
  · exact v.mono fun e => by rw [e, start]

lemma flash {x : Hy (Path X Unit)} (w : Fires i l a x) : Flash (desk i) a x :=
  .pack
    ⟨⟨pulseDepth, by upar, ev_forall.mpr w.depth⟩, by simp,
      fun _ hk => (w.jet _).of_le (le_cap hk)⟩
    (fun _ => h.zone hl)
    (fun _ => w.pin)

lemma sent : Flash (desk i) (nomPrice l) (Pulse.nom i l) :=
  h.flash hl (PulseOk.nom hl)

lemma sent_var (w : Reads i l a m) : Flash (desk i) (a + varPrice l) (Pulse.var i l m) :=
  h.flash hl (variation hl w)

lemma nominal_track : Track (desk i) true (-ρ) (Pulse.nom i l) :=
  (h.sent hl).track.mono ((nom_nonneg l).mono fun e => by rarith [e])

lemma var_track (w : Reads i l a m) :
    Track (desk i) true (a-2) (Pulse.var i l m) := by
  have z : Ev (-2 ≤ -1 - q0 - ρ) := by upar
  exact (h.sent_var hl w).track.mono
    (filter_all _ => by rarith [¡z, ¡(var_min l)])

lemma sloping (ha : Std YY a) (w : Reads i l a m) :
    Track (desk i) true (a + varPrice l + β)
      (act (slope i m) ((desk i).solve rounds (Pulse.nom i l))) := by
  have z : Ev (1 + β ≤ 1 + 0.97 * δ - ρ - 2 * ρ) := by upar
  exact ((h.slope_run (lab_of_reads ha w)).action (h.good.solve (h.sent hl).track)).mono
    (filter_all _ => by rarith [¡z, ¡(var_gap l)])

lemma out_adj (ha : Std YY a) (w : Reads i l a m) :
    Track (desk i) true (a + varPrice l - ρ) (outAdj i l m) :=
  (h.sent_var hl w).track.sub ((h.sloping hl ha w).mono (by upar))

lemma sent_bill : Bill (nomPrice l) (send0 i l) :=
  ⟨h.good.obs_flash (h.sent hl), (h.good.obs (h.sent hl).track).depth⟩

lemma sent_diff : Cost (10 * q0)
    (send0 i l - (desk i).test (Pulse.nom i l)) :=
  (h.good.obs_sub_test (h.nominal_track hl)).cost.mono (by upar)

lemma sent_var_diff (ha : Std YY a) (w : Reads i l a m) :
    Cost (a + varPrice l - ρ + β)
      (send1 i l m - (desk i).test (Pulse.var i l m)) :=
  ((h.good.obs_sub_test (h.sent_var hl w).track).cost.sub
    ((h.good.obs (h.sloping hl ha w)).cost.mono (by upar))).of_eq
    (.of_forall (by
      intro
      rw [send_eq, outAdj, Desk.adjust, map_sub, sub_right_comm]))

lemma sent_var_bill (w : Reads i l 0 m) :
    Bill (varPrice l) (send1 i l m) :=
  ⟨(((h.sent_var_diff hl (.const 0) w).mono (by upar)).add
      (h.good.test_flash (h.sent_var hl w))).congr (.of_forall (sub_add_cancel ..))
      |>.mono (.of_forall (zero_add _).ge),
    ((h.good.obs (h.out_adj hl (.const 0) w)).of_eq (.of_forall (send_eq ..))).depth⟩

variable {U : Hy (Matrix TT TT ℝ)} (d : Directed i U)
include d

lemma ordinary (e : Ev (l.2 = none)) :
    Cost (10 * q0) (send0 i l - axis U l) := by
  refine ((h.sent_diff hl).add ?_).congr (.of_forall (sub_add_sub_cancel ..))
  exact cost_word_iff_coeff.mpr fun z =>
    Budget.Bound.trans (.of_ev_eq ((h.good.test_coeff (h.sent hl)).mono fun v => by
      rw [WOp.coeff_sub, v]; rfl)) (d.ordinary hl e z)

/-- The crucial dark-lane estimate at *enhanced* signal scale.
The input may be a little more expensive than usual here. -/
lemma sensor (e : Ev (l.2 ≠ none)) (w : Reads i l (-q0) m) :
    Cost (10 * q0) (send1 i l m - hear i l m • axis U l) := by
  have z : Ev (10 * q0 ≤ -q0 + 0 - ρ + β) := by upar
  have a := (h.sent_var_diff hl (by upar) w).mono (b := 10 * q0)
    (filter_all _ => by rw [(¡(dark_price e)).2]; exact ¡z)
  refine (a.add ?_).congr (.of_forall (sub_add_sub_cancel ..))
  exact cost_word_iff_coeff.mpr fun r =>
    Budget.Bound.trans (.of_ev_eq ((h.good.test_coeff (h.sent_var hl w)).mono fun v => by
      rw [WOp.coeff_sub, v, WOp.coeff_smul]; rfl)) (d.dark hl e m w r)

lemma transmission : Transmission i l U where
  depth0 := col_big (h.sent_bill hl).depth
  depth1 w := col_big (h.sent_var_bill hl w).depth
  nom e := (h.ordinary hl d e).mono (by upar)
  cost w := (h.sent_var_bill hl w).cost.mono (var_min l)
  dark e := by
    have z : Ev (1 + 4 * q0 ≤ 1 + 10 * q0) := by upar
    exact (h.sent_bill hl).cost.mono
      (filter_all _ => le_trans ¡z (¡(dark_price e)).1.ge)
  darkCost e w := by
    have z : Ev (-q0 ≤ 0) := by upar
    exact (h.sent_var_bill hl w).cost.mono
      (filter_all _ => le_trans ¡z (¡(dark_price e)).2.ge)
  sensor e w := (h.sensor hl d e w).mono (by upar)

end Live
end

public theorem tablesOk [Pulse] [Meter] [DeviceOK] [DatesOk] [RatesOk]
    [FlightOk] [MotorOK] [PulseOk] [WakeOk] : TablesOk where
  recv h :=
    have : Fact Scale.Ok := ⟨h.ok⟩
    (live h).reception
  send h := by
    have : Fact Scale.Ok := ⟨h.ok⟩
    obtain ⟨U, V, a, b, c, d⟩ := PulseOk.axes h
    exact ⟨U, V, a, b, c, fun _ w => (live h).transmission ⟨h, w⟩ d⟩

/-! ## Correction equations -/

variable [Fintype n]

section
variable [UIdx] {x y : Path X n} {i : ℤ} {m : Fld} {t : ℝ}

def Synced (i) (m) (t) :=
  ∀ j, slope i m j t = (Motor.slope (plate i) m j t).scale
    (Bridge.shift (plate i) (origin i - t))

lemma wave_eq (s : Synced i m t) (j) :
    (desk i).wave (slope i m) j t =
    (symbols (plate i) m j t).scale (Bridge.shift (plate i) (origin i - t)) := by
  change Bridge.principal _ j t - (Bridge.principal _ j t - Motor.base _ j t).scale _
      + slope i m j t = (Motor.base _ j t + Motor.slope _ m j t).scale _
  rw [s j, WOp.scale_add, WOp.scale_sub, principal_scale, sub_sub_cancel]

lemma join_eq (s : Synced i m t)
    {d} (hd : Fits d x) (hc : ContDiffAt ℝ 2 x t) (e : x =ᶠ[𝓝 t] y) :
    joinOp i m y t = act ((desk i).wave (slope i m)) x t := by
  rw [act_eq _ hd hc]
  unfold joinOp induce
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [wave_eq s, e.iteratedDeriv_eq]
  rfl

def quad (i : ℤ) (v : Pair) : Path X TT :=
  brkt (desk i).step (slope i v.1) (leaf i v)

lemma comm_eq {v : Pair} (s : Synced i v.1 t) (ht : t ∈ (desk i).band)
    {d} (hd : Fits d (hub i + leaf i v)) (hc : ContDiffAt ℝ 2 (hub i + leaf i v) t)
    (clean : ∀ u ∈ (desk i).band, leaf i v u =
      cam (plate i) (origin i - u) (v.2 u)) :
    joinComm i v (desk i).step t =
      inbound i t + returnMap i v t + quad i v t := by
  let D := desk i
  have e : hub i + leaf i v =ᶠ[𝓝 t] Bridge.head (plate i) (origin i) v :=
    (D.open_band.eventually_mem ht).mono fun u hu => by
      rw [Pi.add_apply, clean _ hu]
      exact (map_add ((rates (plate i)).moveIn (origin i - u)) _ _).symm
  have c : ContDiffAt ℝ 2 (wt D.step (hub i + leaf i v)) t :=
    ((D.step_smooth.of_le (by decide)).contDiffAt.smul hc).congr_of_eventuallyEq
      (.of_forall (wt_eval _ _))
  rw [return_apply]
  refine Eq.trans ?_
    (D.receive_source (hub i) (leaf i v) (slope i v.1) hd
      (hc.differentiableAt (by simp)))
  rw [brkt_apply, Pi.sub_apply, wt_eval]
  exact congrArg₂ (· - ·)
    (join_eq s (hd.weight _) c (e.mono fun u h =>
      (wt_eval ..).trans (congrArg (D.step u • ·) h)))
    (congrArg (D.step t • ·) (join_eq s hd hc e))

end

omit [Device] [Playback] [RedRead] [Motor] in
lemma replay_std : Std YY ((A : ℝ) - 100) := by upar

namespace Live
variable [Scale] [Fact Scale.Ok] (h : Live i)
include h

lemma correct (w : Lab i ((A : ℝ)-100) m)
    {x y src : Hy (Path X n)} {Z : Hy (WOp TT n)}
    (hx : Track (desk i) true (-4) x)
    (hy : Track (desk i) true ((A : ℝ)-200) y)
    (hz : Ev (Z = (desk i).obs rounds x +
      (desk i).obs rounds ((desk i).adjust rounds x y (slope i m))))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ (desk i).band) →
      Cost (1.98 * (A : ℝ)) (src t - (x t + y t))) :
    Patch i m ((desk i).patch rounds x y (slope i m))
      (fun t => src t - (desk i).H t * Z) := by
  have hb : Runs (desk i) ((A : ℝ)-200) (slope i m) :=
    (h.slope_run w).mono (by upar)
  have d := (h.good.patch hx hy hb).slim.col
  refine ⟨d, fun _ => h.good.patch_jet hx hy hb, fun t ht => ?_⟩
  have ht' : Ev (t ∈ (desk i).band) :=
    ht.mono fun v =>
      ⟨lt_of_lt_of_le (sub_lt_sub_left (by norm_num) _) v.1,
        lt_of_le_of_lt v.2 (by change stop i + 1 < stop i + 2; rarith)⟩
  refine (((h.good.patch_error hx hy hb ht').sub (hs t ht')).mono (by upar)).of_eq ?_
  exact filter_all _ => by
    have c := ¡(h.good.patch_jet (t := t) hx hy hb).cd
    rw [Nat.cast_ofNat] at c
    rw [join_eq ¡(h.slope_eq w ht') ¡d c (Filter.EventuallyEq.refl ..), ¡hz]
    rw [sub_sub, add_comm (_ - _) (src t - _), sub_add_sub_cancel]

lemma comm_src (w : Incoming i ((A : ℝ)-100) v) (cl : Clear i v)
    (ht : Ev (t ∈ (desk i).band)) :
    Cost (1.98 * (A : ℝ))
      (joinComm i v (desk i).step t - (inbound i t + returnMap i v t)) := by
  have f := h.leaf_track w
  have g := h.center.add (f.mono (by upar))
  have c : Cost (1.98 * (A : ℝ)) (quad i v t) :=
    (((h.slope_run w.lab).bracket f).val ht).mono (by upar)
  exact c.of_eq (filter_all _ => by
    have d := ¡(g.jet ht (.const 2)).cd
    rw [Nat.cast_ofNat] at d
    rw [comm_eq ¡(h.slope_eq w.lab ht) ¡ht ¡g.slim.col d ¡cl.clean, add_sub_cancel_left])

lemma satisfies [Pulse] [Meter] [PulseOk] : CouponsOk i (coupons i) where
  ramp _ := jet_step_zero (.const 2)
  defect _ := h.good.H_jet
  depth := .of_forall fun _ => Nat.eq_zero_of_le_zero ((desk i).H_fits _)
  sale l m hl w := by
    refine h.correct (src := fun t => Pulse.nom i l t + Pulse.var i l m t)
      (Z := send0 i l + send1 i l m)
      (lab_of_reads replay_std w)
      ((h.nominal_track hl).mono (by upar)) ((h.var_track hl w).mono (by upar))
      (.of_forall (by intro; rw [send_eq]; rfl))
      (fun _ _ => Cost.of_zero (.of_forall (sub_self _)))
  grab v w hg := by
    have u : Incoming i ((A : ℝ)-100) v := ⟨replay_std, w⟩
    have cl : Clear i v := fun _ ht =>
      (w _ (h.band ht)).2.2.and (filter_all _ => (¡hg) _ (Ioo_subset_Icc_self ¡ht))
    exact h.correct (Z := recv0 i + recv1 i v) u.lab
      (h.incoming.mono (by upar)) ((h.replying u).mono (by upar))
      (.of_forall (by intro; rw [recv_eq]; rfl))
      (fun _ => h.comm_src u cl)

end Live

public theorem joined [Pulse] [Meter] [DeviceOK] [DatesOk] [RatesOk]
    [FlightOk] [MotorOK] [PulseOk] : Joined where
  existsCoupons := ⟨coupons, .of_forall clipped_coupons, fun _ h =>
    have : Fact Scale.Ok := ⟨h.ok⟩
    (live h).satisfies⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Join.tables SmoothBranching.CPU.Join.tablesOk SmoothBranching.CPU.Join.joined

/-!
## Sampling and computing the tables

On each desk we do not need all-time access to functions, but sample
access on an interval a little larger to the right of the test window,
using only *forward* evolution there. We integrate on closed intervals
and differentiate by right-hand stencils. The computation is exact in
the sense of `Comp` throughout (we needn't design a discrete approximation
to a solve and propagate its error).

For the Picard iteration with sample access we can do a local induction
at a level where the round count is standard. We use moderate path prices,
drawing directly on the analytical bounds as needed.
-/

section
open scoped Ultra.Grow Ultra.LocalTactic

open Ultra Param Weyl Cal Bridge Low Feas
open Hamel Filter Set
open scoped FastPath FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Matrix.Norms.Elementwise Topology ContDiff
attribute [local instance] tables

local notation "X" => EAlg.SymIx
local notation "Board" => Desk X TT
local notation "P" => plan Precision.low

/-- The test with a halo of extra time to the right. -/
def Day (D : Hy Board) (t : Hy ℝ) :=
  Ev (D.lo ≤ t) ∧
    ∃ u : Hy ℝ, u ≺[Budget.level TicketLvl] 1 ∧ Ev (t ≤ D.stop + u)

lemma Day.mem {D : Hy Board} {t : Hy ℝ} (h : Day D t) : Ev (t ∈ D.band) := by
  obtain ⟨l, _, p, r⟩ := h
  exact filter_all _ =>
    ⟨lt_of_lt_of_le (sub_lt_sub_left (by norm_num) _) ¡l,
      lt_of_le_of_lt ¡r (add_lt_add_right
        ((abs_lt.mp ¡p.strict.lt).2.trans (by norm_num)) _)⟩

lemma Day.step {D : Hy Board} {t y : Hy ℝ} (h : Day D t)
    (a : y ≺[Budget.level TicketLvl] 1) (b : Ev (0 ≤ y)) :
    Day D (t+y) := by
  obtain ⟨l, u, p, r⟩ := h
  exact ⟨filter_all _ => le_trans ¡l (le_add_of_nonneg_right ¡b), u+y, by ugrow [p,a],
    r.mono fun h => by rarith [h]⟩

lemma Day.down {D : Hy Board} {t y : Hy ℝ} (h : Day D t)
    (e : Ev (y ∈ Icc D.lo t)) : Day D y :=
  let ⟨_, _, p, r⟩ := h
  ⟨e.mono (fun w => w.1), _, p, filter_all _ => (¡e).2.trans ¡r⟩

variable [Session]
variable {D : Var Board} {U W : Work} {t : Var ℝ} {m n r : Type}

@[mk_iff] structure Slot (D : Var Board) (W : Work) (t : Var ℝ) : Prop where
  day : ∀ [Point], Active W → Day D t
  comp : Comp P W (t - D.start)

lemma Slot.mono (ht : Slot D W t) (e : U ⊒[P] W) : Slot D U t :=
  ⟨fun a => ht.day (a.up e), ht.comp.mono e⟩

variable [Fintype m] [Fintype n] [Fintype r]

def Sample (D : Var Board) (W : Work) (x : Var (Path m n)) :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, Slot D U t → CompW P U (x t)

lemma local_sample :
    Local 1205 (Sample D W (m := m) (n := n)) := by
  unfold Sample
  simp only [slot_iff]
  unfold Day
  show_local <;>
    first
    | exact (show 1205 ≤ TicketLvl from by decide)
    | exact (show 1205 ≤ ReaderLvl from by decide)

variable {x y : Var (Path m n)}

lemma Sample.of_eq (h : Sample D W x)
    (e : ∀ [i : UIdx] [Query i], y = x) :
    Sample D W y :=
  fun _ u _ ht => (h u _ ht).congr (here_all congrFun (Eq.symm e) _)

lemma Sample.add (h : Sample D W x) (g : Sample D W y) : Sample D W (x+y) :=
  fun _ u _ ht => (h u _ ht).add (g u _ ht)

lemma Sample.sub (h : Sample D W x) (g : Sample D W y) : Sample D W (x-y) :=
  fun _ u _ ht => (h u _ ht).sub (g u _ ht)

lemma Sample.mul {z : Var (Path n r)} (h : Sample D W x) (g : Sample D W z) :
    Sample D W (mulPath x z) :=
  fun _ u _ ht => ((h u _ ht).mul (g u _ ht)).congr (here_all (mulPath_eval ..).symm)

local instance [Point] : Fact Scale.Ok := ⟨session_ok⟩

/-- Moderate mountains for sampling at low precision. -/
def Cheap [Point] (D : Hy Board) (x : Hy (Path m n)) :=
  ∃ a : Hy ℝ, Std ReaderLvl a ∧ Track D false a x

def Flashing [Point] (D : Hy Board) (x : Hy (Path m n)) :=
  ∃ a : Hy ℝ, Std ReaderLvl a ∧ Track D true a x

section
variable [Point]
variable {D : Hy Board} {x : Hy (Path m n)} {t : Hy ℝ}

lemma Flashing.cheap (h : Flashing D x) : Cheap D x :=
  let ⟨_, ha, g⟩ := h
  ⟨_, ha, g.slow⟩

lemma Cheap.deriv (h : Cheap D x) : Cheap D (diff x) :=
  let ⟨_, ha, g⟩ := h
  have hr : Std ReaderLvl ρ := by upar
  ⟨_, ha.map₂ hr (·-·), g.diffOp⟩

lemma Cheap.step (h : Cheap D x) : Cheap D (wt D.step x) :=
  let ⟨_, ha, g⟩ := h
  ⟨_, ha, g.weight jet_step_fn⟩

lemma Cheap.slim (h : Cheap D x) : Slim x := let ⟨_, _, g⟩ := h; g.slim

lemma Cheap.cont (h : Cheap D x) : Ev (ContinuousOn x D.band) :=
  let ⟨_, _, g⟩ := h
  g.cont

lemma moderate_path {a : Hy ℝ} {k : Hy ℕ} (ha : Std ReaderLvl a) (hk : Std ReaderLvl k)
    (h : Jet k ρ a x t) (z : Hy Mono) :
    JetAt (P).poly k 1 (fun u => (x u).coeff z) t := by
  have g := h.word_coeff z
  refine JetAt.of_iter g.cd fun j hj =>
    Precision.moderate_iff _ |>.mpr ⟨_, ?_, g.iter hj⟩
  have sj := hk.of_le hj
  have hr : Std ReaderLvl ρ := by upar
  exact ha.map₂ (sj.map₂ hr (fun j q => j * q)) (·-·)

lemma Cheap.moderate (h : Cheap D x) (v : Ev (t ∈ D.band)) (z : Hy Mono) :
    JetAt (P).poly 2 1 (fun u => (x u).coeff z) t :=
  let ⟨_, ha, g⟩ := h
  moderate_path ha (.const 2) (g.jet v (.const 2)) z

lemma Cheap.coeff_diff (h : Cheap D x) (v : Ev (t ∈ D.band)) (z : Hy Mono) :
    Ev ((diff x t).coeff z = iteratedDeriv 1 (fun u => (x u).coeff z) t) := by
  obtain ⟨_, _, d⟩ := h.slim
  exact filter_all _ => by
    rw [iteratedDeriv_one]
    exact (diff_map (¡d).small (WOp.coeffₗ z) t).symm.trans
      (diff_eq ((¡(h.moderate v z).cd).differentiableAt (by simp)))

end

lemma Sample.deriv (h : Sample D W x)
    (cheap : ∀ [Point], Active W → Cheap D x) :
    Sample D W (diff x) := by
  intro U e t ht
  refine ⟨fun a =>
    ((cheap (a.up e)).deriv.slim.depth t).mono (show 1255 ≤ ReaderLvl by decide),
    fun z _ => ?_⟩
  have eq : Here U (iteratedDeriv 1 (fun v => (x v).coeff z) t = (diff x t).coeff z) :=
    .of fun a => ((cheap (a.up e)).coeff_diff (ht.day a).mem z).mono Eq.symm
  refine (Comp.iteratedDeriv_gap _ (.const 1) (.const 1)
    ⟨1, .const 1, .of_forall le_rfl⟩ ?_ ?_).congr eq
  · intro _ a y s p
    have g := (cheap (a.up e)).moderate ((ht.day a).step s p).mem z
    refine ⟨g.cd, ?_⟩
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using g.iter (.of_forall le_rfl)
  · intro y cy s
    refine (h e _ ⟨fun a => (ht.day a).step (s a).1 (s a).2, ?_⟩).coeff z
    exact (ht.comp.add cy).congr (here_all (by rarith))

lemma Sample.bump (h : Sample D W x) : Sample D W (wt D.bump x) := by
  intro U e t ht
  have b : Comp P U (D.bump t) :=
    (ht.comp.add .one).deriv_transition.congr (here_all Eq.symm <|
      (deriv_comp_sub_const (fun z => Real.smoothTransition (z+1)) _ _).trans
      (deriv_comp_add_const _ _ _))
  exact ((h e t ht).smul b).congr (here_all (wt_eval ..).symm)

lemma Sample.step (h : Sample D W x) : Sample D W (wt D.step x) :=
  fun _ e t ht =>
    ((h e t ht).smul (ht.comp.add .one).smoothTransition).congr (here_all (wt_eval D.step x t).symm)

lemma Sample.action (h : Sample D W x)
    (cheap : ∀ [Point], Active W → Cheap D x)
    {I : Var (Op m)} (g : ∀ j : Fin 3, Sample D W (I j)) :
    Sample D W (act I x) :=
  let d := h.deriv cheap
  (((g 0).mul h).add ((g 1).mul d) |>.add
      ((g 2).mul (d.deriv fun a => (cheap a).deriv))).of_eq (act_apply ..)

lemma Sample.bracket (h : Sample D W x)
    (cheap : ∀ [Point], Active W → Cheap D x)
    {I : Var (Op m)} (g : ∀ j : Fin 3, Sample D W (I j)) :
    Sample D W (brkt D.step I x) :=
  ((h.step.action (fun a => (cheap a).step) g).sub
    (h.action cheap g).step).of_eq (brkt_apply ..)

/-! ### Sampling the desk integrals -/

section
variable [Point] {D : Hy Board} {x : Hy (Path m n)} {t : Hy ℝ}
  {M : Hy (ℝ → Matrix r m ℝ)}

lemma Cheap.row (h : Cheap D x) (d : Day D t) (g : Jet 1 ρ 0 M t) :
    ∃ a : Hy ℝ, Std ReaderLvl a ∧
      Jet 1 ρ a (fun u => WOp.C (M u) * x u) t :=
  let ⟨_, ha, k⟩ := h
  ⟨_, ha, (g.word_C.word_mul (k.jet d.mem (.const 1)) (.const 1)
    (.C _ _) k.slim.shallow).congr_cost (.of_forall (zero_add _))⟩

lemma Cheap.depth_int (h : Cheap D x) :
    Std ReaderLvl (integrate D.lo t (fun u => WOp.C (M u) * x u)).depth := by
  obtain ⟨_, hd, v⟩ := h.slim
  exact (hd.mono (by decide)).of_le (v.mono fun w => (w.left_C _).depth_integrate)

lemma Cheap.int_eq (h : Cheap D x) (d : Day D t)
    (g : ∀ u : Hy ℝ, Ev (u ∈ Icc D.lo t) → Jet 1 ρ 0 M u) (z : Hy Mono) :
    Ev ((∫ u in (0:ℝ)..(t - D.lo), (WOp.C (M (D.lo+u)) * x (D.lo+u)).coeff z)
      = (integrate D.lo t (fun u => WOp.C (M u) * x u)).coeff z) := by
  have c : Ev (ContinuousOn (fun u => WOp.C (M u) * x u) (Icc D.lo t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun e =>
      let ⟨_, _, f⟩ := h.row (d.down e) (g _ e)
      f.cd.mono fun w => w.continuousAt.continuousWithinAt
  obtain ⟨_, _, v⟩ := h.slim
  exact filter_all _ => by
    rw [intervalIntegral.integral_comp_add_left (fun u => (WOp.C (M u) * x u).coeff z),
      add_zero, add_sub_cancel, ((¡v).left_C M).coeff_integrate]
    rw [uIcc_of_le ¡d.left]
    exact ¡c

omit [Session] [Point] in
lemma Day.has (d : Day D t) (u : Hy ℝ) (e : Ev (u ∈ uIcc 0 (t-D.lo))) :
    Ev (D.lo+u ∈ Icc D.lo t) :=
  filter_all _ => by
    have w := ¡e
    rw [uIcc_of_le (sub_nonneg.mpr ¡d.left)] at w
    exact ⟨by rarith [w.1], by rarith [w.2]⟩

end

lemma Sample.int (h : Sample D W x) (cheap : ∀ [Point], Active W → Cheap D x)
    (d : Slot D W t)
    {M : Var (ℝ → Matrix r m ℝ)}
    (g : ∀ [Point], Active W → ∀ u : Hy ℝ, Ev (u ∈ Icc D.lo t) → Jet 1 ρ 0 M u)
    (s : ∀ ⦃U⦄, U ⊒[P] W → ∀ u : Var ℝ, Slot D U u → Here U (u ≤ t) → Comp P U (M u)) :
    CompW P W (integrate D.lo t (fun u => WOp.C (M u) * x u)) := by
  refine ⟨fun a => (cheap a).depth_int, fun z _ => ?_⟩
  have len : Comp P W (t-D.lo) :=
    (d.comp.add .ofNat).congr (here_all (sub_add _ _ (2:ℝ)))
  refine (Comp.intervalIntegral_jet .zero len
    (fun u => (WOp.C (M (D.lo+u)) * x (D.lo+u)).coeff z) ?_ ?_).congr
    (.of (fun a => (cheap a).int_eq (d.day a) (g a) z))
  · intro _ a u e
    have v := d.day a
    have f := v.has u e
    obtain ⟨_, hb, k⟩ := (cheap a).row (v.down f) (g a _ f)
    refine moderate_path hb (.const 1) ?_ z
    exact k.comp_centered
      (Jet.id_sub.congr (.of_forall (.of_forall fun _ => by rarith))) (.const 1)
  · intro U e u cu hu
    have v := d.mono e
    have q : Here U (D.lo+u ∈ Icc D.lo t) :=
      .of fun a => (v.day a).has u (hu.ev a)
    have two : Comp P U (E := ℝ) 2 := .ofNat
    have p : Slot D U (D.lo+u) :=
      ⟨fun a => (v.day a).down (q.ev a),
        (cu.sub two).congr
          (here_all (by unfold Desk.lo; rarith))⟩
    exact ((CompW.C (s e _ p (here_all (¿q).2))).mul (h e _ p)).coeff z

/-! ### Computing the report -/

structure Open (D : Var Board) (W : Work) : Prop where
  good : ∀ [Point], Active W → Good D
  stop : Comp P W (D.stop - D.start)
  lift : Sample D W D.lift
  noise (j : Fin 3) : Sample D W (D.noise j)
  proj : ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, Slot D U t → Comp P U (D.proj t)
  flow : ∀ ⦃U⦄, U ⊒[P] W → ∀ t u : Var ℝ, Slot D U t → Slot D U u →
    Here U (u ≤ t) → Comp P U (D.K t u)

lemma Sample.mono (h : Sample D W x) (e : U ⊒[P] W) : Sample D U x :=
  fun _ v => h (v.trans e)

namespace Open
variable (g : Open D W)
include g

lemma close : Slot D W D.stop where
  day a := by
    have h := g.good a
    refine ⟨h.ready.mono (fun w => ?_), 0, by ugrow [], .of_forall (add_zero _).ge⟩
    change D.start - 2 ≤ D.stop
    rarith [w.sep]
  comp := g.stop

lemma mark {z : Var (WOp TT n)} (h : CompW P W z) :
    Sample D W (D.mark z) :=
  fun _ e t d => ((g.lift.bump e t d).mul (h.mono e)).congr (here_all (D.mark_eval _ _).symm)

variable {x : Var (Path X n)}
  (h : Sample D W x) (c : ∀ [Point], Active W → Flashing D x)
include h c

lemma test : CompW P W (D.test x) :=
  (h.int (fun a => (c a).cheap) g.close
    (fun a u _ => ((g.good a).proj u).of_le (le_cap (.const 1)))
    (fun _ e u d _ => g.proj e u d)).congr
      (here_all (D.test_apply _).symm)

lemma center : Sample D W (D.center x) :=
  (h.sub (g.mark (g.test h c))).of_eq (D.center_apply _)

lemma ret : Sample D W (D.ret x) := by
  intro U e t d
  refine ((h.mono e).int (M := D.K t) (fun a => (c (a.up e)).cheap) d ?_
    (fun _ r u v => g.flow (r.trans e) t u (d.mono r) v)).congr
      (here_all (D.ret_eval ..).symm)
  intro _ a u hu
  have f := (g.good (a.up e)).flow (hu.mono fun v => v.2)
  refine (f.comp_centered (f := fun w => (t,w)) ?_ (.const 1)).mono_p rho_nonneg
  exact (Jet.zero.prodMk Jet.id_sub).congr (.of_forall (.of_forall fun w =>
    Prod.ext (sub_self t) rfl))

lemma advance : Sample D W (D.R x) :=
  (g.ret (g.center h c) (fun a =>
    let ⟨_, hp, k⟩ := c a
    ⟨_, hp, (g.good a).center k⟩)).of_eq (D.R_apply _)

omit h in
lemma flashing_drive {j : Hy ℕ} (hj : Std 1205 j) [Point] (a : Active W) :
    Flashing D (D.drive j x) :=
  let ⟨_, hp, k⟩ := c a
  ⟨_, hp, (g.good a).drive k hj⟩

lemma drive : Sample D W (D.drive rounds x) := by
  have loc : Local 1205 (fun j : Hy ℕ => Sample D W (D.drive j x)) := by
    refine local_sample.comp (t := fun j => D.drive j x) ?_
    show_local
  refine loc.induction (h.of_eq (D.drive_zero _)) (fun j hj ih => ?_) _ rounds_std
  have v := g.advance ih (g.flashing_drive c hj)
  refine (h.add (v.action ?_ g.noise)).of_eq (D.drive_succ j _)
  intro _ a
  obtain ⟨_, hp, k⟩ := g.flashing_drive c hj a
  exact ⟨_, hp, ((g.good a).R k).slow⟩

lemma solve : Sample D W (D.solve rounds x) :=
  (g.advance (g.drive h c) (g.flashing_drive c rounds_std)).of_eq (D.solve_apply ..)

lemma obs : CompW P W (D.obs rounds x) :=
  (g.test (g.drive h c) (g.flashing_drive c rounds_std)).congr
    (here_all (D.obs_apply ..).symm)

lemma adjust {y : Var (Path X n)} (k : Sample D W y)
    {I : Var (Op X)} (s : ∀ j : Fin 3, Sample D W (I j)) :
    Sample D W (D.adjust rounds x y I) :=
  k.sub ((g.solve h c).action (fun a =>
    let ⟨_, hp, v⟩ := c a
    ⟨_, hp, ((g.good a).solve v).slow⟩) s)

omit c in
lemma ask (cheap : ∀ [Point], Active W → Cheap D x) :
    Sample D W (D.ask x) :=
  (h.bump.sub (h.bracket cheap g.noise)).of_eq (D.ask_apply _)

end Open

/-! ### Sampling on a write workload -/

omit [Session] in
lemma shifted {r : Frame.Rates} {k : ℕ} (h : r.Valid k) (d : ℝ) :
    Real.exp ‖d • r.speed‖ ≤ Real.exp (d*r.κ) + (Real.exp (d*r.κ))⁻¹ := by
  have e : ‖d • r.speed‖ ≤ |d*r.κ| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
      change |d * r.speed j| ≤ _
      rw [← h.κ_mul_weight, ← mul_assoc, abs_mul, abs_of_pos (h.weight_pos j)]
      exact mul_le_of_le_one_right (abs_nonneg _) (h.weight_le_one j)
  refine (Real.exp_le_exp.mpr e).trans ?_
  rw [abs_eq_max_neg, ← Real.exp_neg, Real.exp_monotone.map_max]
  exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
    (le_add_of_nonneg_left (Real.exp_pos _).le)

variable [Device] [Playback] [RedRead] [Motor]

lemma Live.travel [Point] {i : Hy ℤ} (h : Live i) {t : Hy ℝ} (d : Day (desk i) t) :
    Real.exp ‖Bridge.shift (plate i) (origin i - t)‖ ≲[(P).poly] 1 := by
  obtain ⟨q, _, e, f⟩ := h.flight.stack h.alive _ (h.band d.mem)
  have lo : Cost (-2) (hh ^ (-q)) :=
    Cost.mono (Cost.of_real (.refl _)) <| by
      have z : Ev (1 - 0.97 * δ ≤ 2) := by upar
      exact filter_all _ => neg_le_neg ((¡e).2.trans ¡z)
  have hi : Cost (-q) (1:Hy ℝ) :=
    Cost.mono (Cost.const _) <| by
      have z : Ev (0 ≤ 1 - 1.03 * δ) := by upar
      exact filter_all _ => neg_nonpos.mpr ((¡z).trans (¡e).1)
  have g : Real.exp ((origin i - t) * (rates (plate i)).κ) ≐[(P).poly] 1 :=
    ⟨Precision.moderate_iff _ |>.mpr ⟨_, .const _, f.1.trans lo.real⟩,
      (hi.real.trans f.2).mono (Precision.sub_le _)⟩
  refine Budget.Bound.trans (.of_le (.of_forall (Real.exp_pos _).le)
    (h.valid.mono fun w => shifted w _)) ?_
  ugrow [g]

structure Press (W : Work) (i : Var ℤ) : Prop where
  live : ∀ [Point], Active W → Live i
  stop : Comp P W (stop i - start i)
  origin : Comp P W (origin i - start i)
  rates : Comp P W (Playback.rates (plate i))
  drive : ∀ ⦃U⦄, U ⊒[P] W → ∀ t : Var ℝ, ValidTime U (start i) t →
    MotorReady U (plate i) (start i) t

variable {i : Var ℤ}

namespace Press
variable (p : Press W i)
include p

lemma mono (e : U ⊒[P] W) : Press U i :=
  ⟨fun a => p.live (a.up e), p.stop.mono e, p.origin.mono e, p.rates.mono e,
    fun _ v => p.drive (v.trans e)⟩

lemma valid (d : Slot (desk i) W t) : ValidTime W (start i) t :=
  ⟨fun a => (p.live a).near (d.day a).mem, d.comp⟩

lemma offer (d : Slot (desk i) W t) : MotorReady W (plate i) (start i) t :=
  p.drive .rfl _ (p.valid d)

lemma delta (d : Slot (desk i) W t) : Comp P W (Low.origin i - t) :=
  (p.origin.sub d.comp).congr (here_all (sub_sub_sub_cancel_right ..))

lemma zoom {x : Var (WOp m n)} (d : Slot (desk i) W t) (h : CompW P W x) :
    CompW P W (x.scale (Bridge.shift (plate i) (Low.origin i - t))) :=
  h.scale ((p.delta d).smul p.rates.speed)
    (fun a => (p.live a).travel (d.day a))

lemma roll {x : Var Shell} (d : Slot (desk i) W t) (h : CompW P W x) :
    CompW P W (cam (plate i) (Low.origin i - t) x) :=
  h.moveIn p.rates (p.delta d) (fun a => (p.live a).travel (d.day a))

lemma principal_comp (d : Slot (desk i) W t) (j : Fin 3) :
    CompW P W (Bridge.principal (plate i) j t) := by
  unfold Bridge.principal
  by_cases e : j = 0
  · simp only [e, ↓reduceIte]
    exact (CompW.C (p.offer d).conn).neg
  simp only [e, ↓reduceIte]
  by_cases f : j = 1
  · simp only [f, ↓reduceIte]
    exact CompW.one
  · simp only [f, ↓reduceIte]
    exact CompW.zero

lemma desk_open : Open (desk i) W where
  good a := (p.live a).good
  stop := p.stop
  lift _ e _ d :=
    let q := p.mono e
    .C ((q.offer d).lift.mat_mul
      (q.rates.rot ((q.delta d).neg.congr (here_all (neg_sub ..)))))
  noise j _ e _ d :=
    let q := p.mono e
    q.zoom d ((q.principal_comp d j).sub ((q.offer d).base j))
  proj _ e _ d :=
    let q := p.mono e
    (q.rates.rot (q.delta d)).mat_mul (q.offer d).slow
  flow _ e _ _ d d' :=
    let q := p.mono e
    (q.offer d).flow _ (q.valid d')

lemma center_sample : Sample (desk i) W (hub i) :=
  fun _ e _ d => (p.mono e).roll d ((p.mono e).offer d).center

variable {μ : Var Fld} {v : Var Pair}

lemma lab [Point] (a : Active W) (h : FieldExec W (start i) μ) : Lab i 0 μ :=
  ⟨.const 0, fun _ e => h.read a _ ((p.live a).dates.short _ e)⟩

lemma slope_sample (h : FieldExec W (start i) μ) (j : Fin 3) :
    Sample (desk i) W (slope i μ j) :=
  fun _ e _ d =>
    let q := p.mono e
    (q.zoom d ((q.offer d).slope _ (h.mono e) j)).congr (.of fun a =>
      ((q.live a).slope_eq (q.lab a (h.mono e)) (d.day a).mem).mono fun z => (z j).symm)

lemma core [Point] (a : Active W) : Cheap (desk i) (hub i) :=
  ⟨_, .const 0, (p.live a).center⟩

lemma inbound_sample : Sample (desk i) W (inbound i) :=
  p.desk_open.ask p.center_sample p.core

lemma inbound_flash [Point] (a : Active W) : Flashing (desk i) (inbound i) :=
  ⟨_, .const 0, (p.live a).incoming⟩

section
variable (h : PairExec W (start i) (plate i) v)
include h

lemma incoming [Point] (a : Active W) : Incoming i 0 v :=
  ⟨.const 0, fun _ e => h.read a _ ((p.live a).dates.short _ e)⟩

lemma clear [Point] (a : Active W) : Clear i v :=
  fun _ e =>
    let z := (p.live a).near e
    (h.read a _ z).2.2.and ((h.on a _ z).mono (high_weaken _))

lemma leaf_sample : Sample (desk i) W (leaf i v) :=
  fun _ e _ d =>
    let q := p.mono e
    (q.roll d (h.comp e _ (q.valid d))).congr (.of fun a =>
      filter_all _ => ((¡(p.clear h (a.up e)).clean) _ ¡(d.day a).mem).symm)

lemma reply_sample : Sample (desk i) W (returnMap i v) :=
  ((p.desk_open.ask (p.leaf_sample h) (fun a =>
      ⟨_, .const _, (p.live a).leaf_track (p.incoming h a)⟩)).add
    (p.center_sample.bracket p.core (p.slope_sample h.field))).of_eq (return_apply i v)

lemma receive [Pulse] : CompW P W (recv1 i v) :=
  (p.desk_open.obs
    (p.desk_open.adjust p.inbound_sample p.inbound_flash
      (p.reply_sample h) (p.slope_sample h.field))
    (fun a => ⟨_, .const _, (p.live a).in_adj (p.incoming h a)⟩)).congr
      (here_all (recv_eq ..).symm)

end

end Press

variable {b : Hy Bool} {s : Hy ℕ}

lemma press [DeviceOK] [DatesOk] [RatesOk] [FlightOk] [MotorOK]
    [DatesExec] [RatesExec] [MotorExec] (w : WriteHere W i b s) : Press W i where
  live a := Join.live (w.toPrintHere.alive a)
  stop := (DatesExec.ready w.toPrintHere).to_stop
  origin := (DatesExec.ready w.toPrintHere).to_origin
  rates := RatesExec.run w.toPrintHere.plate
  drive _ e := MotorExec.ready (w.mono e)

lemma Press.issue [Pulse] [Meter] [PulseOk] [PulseExec]
    (p : Press W i) (w : WriteHere W i b s) (l : Hy Lane) (hl : Ev (l ∈ active)) :
    CompW P W (send0 i l) ∧
      ∀ μ : Var Fld, FieldExec W (start i) μ → CompW P W (send1 i l μ) := by
  have nom : Sample (desk i) W (Pulse.nom i l) := fun _ e _ d =>
    (PulseExec.ready (w.mono e) l hl _ ((p.mono e).valid d)).nom
  have job [Point] (a : Active W) : Job i l := ⟨(p.live a).alive, hl⟩
  have cost [Point] (a : Active W) : Flashing (desk i) (Pulse.nom i l) :=
    ⟨_, by upar, (p.live a).nominal_track (job a)⟩
  refine ⟨p.desk_open.obs nom cost, fun μ h => ?_⟩
  have v : Sample (desk i) W (Pulse.var i l μ) := fun _ e _ d =>
    (PulseExec.ready (w.mono e) l hl _ ((p.mono e).valid d)).var _ (h.mono e)
  refine (p.desk_open.obs
    (p.desk_open.adjust nom cost v (p.slope_sample h)) ?_).congr (here_all (send_eq ..).symm)
  intro _ a
  have r : Reads i l 0 μ := fun _ e =>
    h.read a _ ((p.live a).dates.wide hl _ e)
  have z : Ev (-3 ≤ 0 + (-1 - q0) - ρ) := by upar
  exact ⟨_, .const (-3), ((p.live a).out_adj (job a) (.const _) r).mono
    (filter_all _ => by rarith [¡z, ¡(var_min l)])⟩

omit [Session] in
public theorem tablesExec [Pulse] [Meter] [DeviceOK] [DatesOk] [RatesOk] [FlightOk]
    [MotorOK] [PulseOk] [DatesExec] [RatesExec] [MotorExec] [PulseExec] :
    TablesExec where
  ready w :=
    let p := press w
    { nom_send := fun _ e => (p.issue w _ e).1
      nom_recv := p.desk_open.obs p.inbound_sample p.inbound_flash
      send := fun _ e => (p.issue w _ e).2
      recv := fun _ h => p.receive h }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Join.tablesExec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Join
