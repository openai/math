module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene.Ports
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC

/-!
# One corrected call; composition and Picard (§§CE.2, CE.5)

For this file we ignore through bias entirely: it commutes. See
`Calibration`, where we re-introduce it.

* `call`: centered offset map (with longitude and clock shifts).
  Exact linearization at zero. Estimates and access. Small defect
  of using implementable port placements in place of exact.
* `pref`: iterate these maps. No exponential cost, by identity
  differential. Predict by Picard rounds in place of Taylor recursion
  (similar in spirit).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Filter Metric NC Two Final
open scoped FastNormed FastCore

variable {D : Dim}

@[expose] public section

variable {d : ℕ}

/-! ## Tangent transport -/

/-- Transport a point and tangent vector; read off yaw and clock. -/
structure Move (g : Prim d) (A : Arr d) (x y v w : Loc d) (a t : ℝ) : Prop where
  reg : A.Reg g g x
  eval : A.eval x = y
  tangent : fderiv ℝ A.eval x v = w
  yaw : A.yaw g x = a
  clock : A.clock g x = t

section
variable {g : Prim d} {A B : Arr d} {x y z v w u : Loc d} {a s b t : ℝ}

private theorem tangent_mul (ha : A.Reg g g x) (hb : B.Reg g g (A.eval x)) :
    fderiv ℝ (B * A).eval x v =
      fderiv ℝ B.eval (A.eval x) (fderiv ℝ A.eval x v) := by
  have e : (B * A).eval = B.eval ∘ A.eval := funext fun z => Arr.eval_mul ..
  rw [e, fderiv_comp _ hb.analytic_eval.differentiableAt ha.analytic_eval.differentiableAt]
  rfl

private theorem tangent_one : fderiv ℝ (1 : Arr d).eval x v = v := by
  change fderiv ℝ id x v = v
  rw [fderiv_id]; rfl

theorem Move.mul (hB : Move g B y z w u b t) (hA : Move g A x y v w a s) :
    Move g (B * A) x z v u (a + b) (s + t) := by
  obtain rfl := hA.eval
  refine ⟨hB.reg.mul hA.reg, ?_, ?_, ?_, ?_⟩
  · rw [Arr.eval_mul, hB.eval]
  · rw [tangent_mul hA.reg hB.reg, hA.tangent, hB.tangent]
  · rw [hB.reg.yaw_mul hA.reg, hA.yaw, hB.yaw]
  · rw [hB.reg.clock_mul hA.reg, hA.clock, hB.clock]

theorem Move.one (hg : g.Good x.1) : Move g 1 x x v v 0 0 :=
  ⟨Arr.reg_one hg, rfl, tangent_one, Arr.yaw_one .., Arr.clock_one ..⟩

theorem Move.inv (h : Move g A x y v w a t) :
    Move g A⁻¹ y x w v (-a) (-t) := by
  obtain rfl := h.eval
  refine ⟨h.reg.inv, Arr.eval_inv_eval .., ?_, ?_, ?_⟩
  · rw [← h.tangent, ← tangent_mul h.reg h.reg.inv, inv_mul_cancel, tangent_one]
  · rw [h.reg.yaw_inv, h.yaw]
  · rw [h.reg.clock_inv, h.clock]

theorem Move.snd (h : Move g A x y v w a t) :
    fderiv ℝ A.f x v = w.2 := by
  have e := h.tangent
  rw [h.reg.fderiv_eval] at e
  exact congrArg Prod.snd e

end

/-! ## Analytic tools -/

theorem image_ball {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {c} {z x : X} {r u t}
    (h : ABound r (fun y => f y - c) z u) (hu : u < t)
    (hx : x ∈ ball z r) : f x ∈ ball c t :=
  mem_ball_iff_norm.mpr ((h.bound x hx).trans_lt hu)

theorem Controlled.movement {g : Prim d} {A : Arr d} {x y R B}
    (h : Controlled g A id x R B) (hy : A.eval x = y)
    {r} (hr : r ≤ R) :
    ABound r (fun z => A.eval z - y) x (max r (2 * B * r / R)) := by
  rw [← hy]
  exact ABound.sub_center.fst.prodMk (h.f_bound.variation hr)

theorem Controlled.mul_origin {A B : Arr d} {g x r R S}
    (hb : Controlled g B (id ∘ A.eval) x r R) (ha : Controlled g A id x r S) :
    Controlled g (B * A) id x r (R + S) :=
  Controlled.mul hb ha

namespace Scene

variable (x : Scene D) (y : PrivIndex D)

/-- Corrected call, without through bias. -/
def call :=
  (x.gateMap y (!x.fwd))⁻¹ * (x.slot y x.fwd * x.gateMap y x.fwd)

abbrev angle := x.yaw y (x.chip y)
abbrev duration := (x.slot y x.fwd).clock (x.g y.1) (x.mark y x.fwd)

theorem gate_call :
    x.gateMap y (!x.fwd) * x.call y = x.slot y x.fwd * x.gateMap y x.fwd :=
  mul_inv_cancel_left ..

namespace Row
variable {x y} (h : x.Row y)
include h

/-! ## Linearization -/

private theorem gate_move (side) (p z) :
    Move (x.g y.1) (x.gateMap y side)
      (x.origin y.1) (x.mark y side)
      (p, pairsPC _ z) (p, pairsPC _ (x.matrix y side z)) 0 0 := by
  have reg := (h.gate_control side).regular _ (mem_ball_self (by positivity))
  change (x.gateMap y side).Reg _ _ (x.origin y.1) at reg
  refine ⟨reg, x.gate_eval y side, ?_, (h.gate_center side).1, (h.gate_center side).2⟩
  rw [reg.fderiv_eval]
  let e := (pairsPC D.d).toContinuousLinearEquiv
  let F : Loc D.d →L[ℝ] PC D.d := e.toContinuousLinearMap.comp
    ((x.matrix y side).clm.comp (e.symm.toContinuousLinearMap.comp (.snd ..)))
  have eq : (x.gateMap y side).f = fun z => F z + x.center y side :=
    funext (x.gate_f y side)
  rw [eq, (F.hasFDerivAt.add_const _).fderiv]
  congr 1
  change pairsPC _ (x.matrix y side ((pairsPC _).symm (pairsPC _ z))) = _
  rw [(pairsPC _).symm_apply_apply]

private theorem slot_send (p z w)
    (change : bif x.fwd then w = z + x.kick y p else z = w + x.kick y p) :
    Move (x.g y.1) (x.slot y true)
      (x.mark y true) (x.mark y false)
      (p, pairsPC _ (x.matrix y true z)) (p, pairsPC _ (x.matrix y false w))
      ((x.slot y true).yaw (x.g y.1) (x.mark y true))
      ((x.slot y true).clock (x.g y.1) (x.mark y true)) := by
  have reg := h.valid.reg (x.chip y) true
  refine ⟨reg, h.valid.match_send _, ?_, rfl, rfl⟩
  rw [reg.fderiv_eval]
  exact Prod.ext rfl (h.valid.rawD p change)

private theorem slot_move (p z) :
    Move (x.g y.1) (x.slot y x.fwd)
      (x.mark y x.fwd) (x.mark y (!x.fwd))
      (p, pairsPC _ (x.matrix y x.fwd z))
      (p, pairsPC _ (x.matrix y (!x.fwd) (z + x.kick y p)))
      (x.angle y) (x.duration y) := by
  unfold angle yaw duration
  cases e : x.fwd
  · have g := (h.slot_send p (z + x.kick y p) z (by rw [e]; rfl)).inv
    exact ⟨g.reg, g.eval, g.tangent, rfl, rfl⟩
  · exact h.slot_send _ _ _ (by rw [e]; rfl)

/-- A corrected call fixes zero and adds just the `kick` at first order. -/
theorem call_move (p z) :
    Move (x.g y.1) (x.call y)
      (x.origin y.1) (x.origin y.1) (p, z) (p, z + pairsPC _ (x.kick y p))
      (x.angle y) (x.duration y) := by
  obtain ⟨z, rfl⟩ := (pairsPC _).surjective z
  have g := (h.gate_move _ _ _).inv.mul ((h.slot_move p z).mul (h.gate_move _ p z))
  rw [map_add, zero_add, zero_add, neg_zero, add_zero, add_zero] at g
  exact g

theorem call_center :
    (x.call y).eval (x.origin y.1) = x.origin y.1 :=
  (h.call_move 0 0).eval

/-! ## Estimates -/

private theorem gate_slot_shift :
    ABound (x.r y.1 30219)
      (fun z => (x.gateMap y x.fwd).eval z - x.mark y x.fwd)
      (x.origin y.1) (x.r y.1 30220) := by
  refine ((h.gate_control _).movement (x.gate_eval ..) (by power_bound h.hb; cost)).mono ?_
  power_bound h.hb; cost

private theorem slot_gate_control :
    Controlled (x.g y.1) (x.slot y x.fwd * x.gateMap y x.fwd) id (x.origin y.1)
      (x.r y.1 30219) (x.b y.1 30219) := by
  have slot := h.valid.control x.fwd _ (h.valid.dom (x.chip y) x.fwd)
  have back := slot.comp h.gate_slot_shift (by power_bound h.hb; cost)
  refine (back.mul_origin ((h.gate_control _).shrink ?_)).mono ?_
  · power_bound h.hb; cost
  · power_bound h.hb; cost

private theorem slot_gate_shift :
    ABound (x.r y.1 30210)
      (fun z => (x.slot y x.fwd * x.gateMap y x.fwd).eval z - x.mark y (!x.fwd))
      (x.origin y.1) (x.r y.1 30211) := by
  refine (h.slot_gate_control.movement ?_ (by power_bound h.hb; cost)).mono ?_
  · rw [Arr.eval_mul, gate_eval]
    exact h.valid.match_slot _ _
  · power_bound h.hb; cost

theorem call_control :
    Controlled (x.g y.1) (x.call y) id (x.origin y.1)
      (x.r y.1 30210) (x.b y.1 30210) := by
  have back := (h.gate_inverse (!x.fwd)).comp h.slot_gate_shift (by power_bound h.hb; cost)
  refine (back.mul_origin (h.slot_gate_control.shrink ?_)).mono ?_
  · power_bound h.hb; cost
  · power_bound h.hb; cost

private theorem call_shift :
    ABound (x.r y.1 30208) (fun z => (x.call y).eval z - x.origin y.1)
      (x.origin y.1) (x.r y.1 30209) := by
  refine (h.call_control.movement h.call_center (by power_bound h.hb; cost)).mono ?_
  power_bound h.hb; cost

end Row

/-! ## Defect -/

/-- Replace a right factor by a nearby one. -/
private theorem replace_right {g : Prim d} {A A' B : Arr d}
    {z q : Loc d} {r s u S ε : ℝ}
    (reg : ∀ w ∈ ball z r, A.Reg g g w)
    (reg' : ∀ w ∈ ball z r, A'.Reg g g w)
    (dif : ABound r (fun w => readout g A w - readout g A' w) z ε)
    (near' : ABound r (fun w => A'.eval w - q) z u)
    (control : Controlled g B id q s S)
    (hε : 0 ≤ ε) (slack : u + ε < s) :
    (∀ w ∈ ball z r, A.eval w ∈ ball q s) ∧
    ABound r (fun w => readout g (B * A) w - readout g (B * A') w) z
      (ε + S / (s - (u + ε)) * ε) := by
  have e : ABound r (fun w => A.eval w - A'.eval w) z ε :=
    (ab_pair (ABound.zero.mono hε) dif.fst).congr (fun w _ => Prod.ext (sub_self _) rfl)
  have near : ABound r (fun w => A.eval w - q) z (u + ε) := by
    rw [add_comm]
    exact (e.add near').congr (fun w _ => (sub_add_sub_cancel ..).symm)
  have near'' := near'.mono (le_add_of_nonneg_right hε)
  refine ⟨fun _ => image_ball near slack, ?_⟩
  have back := control.bound.comp_sub near near'' e slack
  refine ((ab_pair (ABound.zero.mono hε) dif.snd).add back).congr ?_
  intro w hw
  have h₁ : B.Reg g g (A.eval w) := control.regular _ (image_ball (f := A.eval) near slack hw)
  have h₂ : B.Reg g g (A'.eval w) := control.regular _ (image_ball (f := A'.eval) near'' slack hw)
  dsimp only
  rw [readout_mul h₁ (reg _ hw), readout_mul h₂ (reg' _ hw), add_sub_add_comm]
  exact congrArg (· + _) (Prod.ext (sub_self _) rfl)

abbrev defectBall := ball (x.origin y.1) (x.r y.1 30208)

namespace Row
variable {x y} (h : x.Row y)
include h

private theorem port_r : x.r y.1 30208 ≤ x.r y.1 40000 := by
  power_bound h.hb; cost

theorem start_reg {z} (hz : z ∈ x.defectBall y) :
    (x.dockMap y x.fwd).Reg (x.g y.1) (x.g y.1) z :=
  h.dock_reg _ (ball_subset_ball h.port_r hz)

private theorem front :
    (∀ z ∈ x.defectBall y,
      (x.dockMap y x.fwd).eval z ∈ ball (x.mark y x.fwd) (x.r y.1 30500)) ∧
    ABound (x.r y.1 30208)
      (fun z =>
        readout (x.g y.1) (x.slot y x.fwd * x.dockMap y x.fwd) z -
        readout (x.g y.1) (x.slot y x.fwd * x.gateMap y x.fwd) z)
      (x.origin y.1) (P y.1 (-x.k.hi 29470)) := by
  have slack : x.r y.1 30220 + P y.1 (-x.k.hi 29480) < x.r y.1 30500 / 2 := by
    power_bound h.hb
    · positivity
    · cost
  have pos : 0 < x.r y.1 30500 := by positivity
  have slot := h.valid.control x.fwd _ (h.valid.dom (x.chip y) x.fwd)
  obtain ⟨lands, bound⟩ := replace_right
    (fun _ => h.start_reg)
    ((h.gate_control x.fwd).shrink h.port_r).regular
    ((h.dock_diff x.fwd).shrink h.port_r)
    (h.gate_slot_shift.shrink (by power_bound h.hb; cost))
    slot (by positivity) (slack.trans (half_lt_self pos))
  refine ⟨lands, bound.mono ?_⟩
  have den : x.r y.1 30500 / 2 ≤
      x.r y.1 30500 - (x.r y.1 30220 + P y.1 (-x.k.hi 29480)) := by est [slack]
  power_bound h.hb [] [den]
  · positivity
  · cost

private theorem short_shift : x.r y.1 30209 < x.r y.1 40000 := by
  power_bound h.hb; cost

private theorem call_reg {z} (hz : z ∈ x.defectBall y) :
    (x.call y).Reg (x.g y.1) (x.g y.1) z :=
  h.call_control.regular _ (ball_subset_ball (by power_bound h.hb; cost) hz)

private theorem after_reg {z} (hz : z ∈ x.defectBall y) :
    (x.dockMap y (!x.fwd)).Reg (x.g y.1) (x.g y.1) ((x.call y).eval z) :=
  h.dock_reg _ (image_ball h.call_shift h.short_shift hz)

theorem stop_reg {z} (hz : z ∈ x.defectBall y) :
    (x.dockMap y (!x.fwd) * x.call y).Reg (x.g y.1) (x.g y.1) z :=
  (h.after_reg hz).mul (h.call_reg hz)

/-- Intended jump at the raw slot differs little from the installed slot.
Indeed, with exact `gate` in place of `dock` there would be no defect.
Replacing gate by dock:
* at input to slot: pay Lipschitz cost, as in `replace_right`;
* at output: compose the small error with the call. -/
theorem defect :
    (x.track y.1).Step id (x.origin y.1) (x.r y.1 30208) (P y.1 (-x.k.hi 29460))
      (.inr (x.who y.2)) (x.dockMap y x.fwd) (x.dockMap y (!x.fwd) * x.call y) := by
  obtain ⟨lands, front⟩ := h.front
  have term := (h.dock_diff (!x.fwd)).comp_lt h.call_shift h.short_shift
  constructor
  · exact fun _ hz => h.valid.track _ (ball_subset_closedBall (lands _ hz))
  · intro z hz
    have slot := h.valid.control x.fwd _ (h.valid.dom (x.chip y) x.fwd)
    exact slot.regular _ (lands _ hz)
  · refine ((term.sub front).mono (by power_bound h.hb; cost)).congr ?_
    intro z hz
    have reg : (x.gateMap y (!x.fwd)).Reg (x.g y.1) (x.g y.1) ((x.call y).eval z) :=
      (h.gate_control _).regular ((x.call y).eval z)
        (image_ball (f := (x.call y).eval) h.call_shift h.short_shift hz)
    dsimp only
    rw [← readout_mul_sub (h.after_reg hz) reg (h.call_reg hz), x.gate_call,
      sub_sub_sub_cancel_right]
    rfl

end Row

/-! ## Evaluation -/

namespace Row

variable {x y} (h : x.Row y) {z : Loc D.d} (hz : z ∈ x.defectBall y)
include h hz

private theorem gate_reg :
    (x.gateMap y x.fwd).Reg (x.g y.1) (x.g y.1) z :=
  (h.gate_control _).regular _ (ball_subset_ball h.port_r hz)

private theorem slot_near :
    (x.gateMap y x.fwd).eval z ∈ ball (x.mark y x.fwd) (x.r y.1 30500 / 2) := by
  refine image_ball h.gate_slot_shift ?_ (ball_subset_ball (by power_bound h.hb; cost) hz)
  power_bound h.hb
  · positivity
  · cost

private theorem slot_reg :
    (x.slot y x.fwd).Reg (x.g y.1) (x.g y.1) ((x.gateMap y x.fwd).eval z) :=
  (h.valid.control x.fwd _ (h.valid.dom (x.chip y) x.fwd)).regular _
    (ball_subset_ball (half_le_self (by positivity)) (h.slot_near hz))

private theorem recv_reg :
    (x.gateMap y (!x.fwd))⁻¹.Reg (x.g y.1) (x.g y.1)
      ((x.slot y x.fwd * x.gateMap y x.fwd).eval z) := by
  apply (h.gate_inverse _).regular
  exact image_ball (f := (x.slot y x.fwd * x.gateMap y x.fwd).eval) h.slot_gate_shift
    (by power_bound h.hb; cost) (ball_subset_ball (by power_bound h.hb; cost) hz)

end Row

theorem access_call {α : Type} {ctx : Ctx α} {mode : NC.Mode}
    (le : Below (low x.k) mode)
    {y : α → PrivIndex D} (e : Ext x.J ctx y)
    {z} (rz : RunsR mode ctx z) (hz : ∀ᶠ a in ctx.l, z a ∈ x.defectBall (y a)) :
    RunsR mode ctx (fun a => readout (x.g (y a).1) (x.call (y a)) (z a)) := by
  have here := (e.tendsto.eventually x.row).and hz
  have inner := here.mono fun _ h => h.1.toHere.inner_param h.1.port_r h.2
  have ht : Tendsto ctx.n ctx.l atTop := (x.tendsto_J.comp e.tendsto).congr e.n
  have n (a) : ctx.n a = (y a).1.n := (e.n a).symm
  have run (s) := ((x.runs_gate s).lift e).mono le
  let g (a) := x.g (y a).1
  have send : RunsR mode ctx (fun a =>
      readout (g a) (x.gateMap (y a) x.fwd) (z a)) :=
    (runs_arr x.good ht (run x.fwd)
      (Eventually.of_forall fun _ => x.gate_good ..) rz inner).congr
        (Eventually.of_forall fun a => by dsimp only; rw [n]; rfl)
  have slot := x.access_slot e x.fwd (runs_eval rz send)
    (here.mono fun _ h => ⟨_, (mem_ball.mp (h.1.slot_near h.2)).le⟩)
  have both := runs_readout_mul (g := g) slot send
    (here.mono fun _ h => h.1.slot_reg h.2)
    (here.mono fun _ h => h.1.gate_reg h.2)
  have recv := runs_arr x.good ht (run (!x.fwd)).inv
    (Eventually.of_forall fun _ => (x.gate_good _ _).inv)
    (runs_eval rz both) inner
  unfold call
  refine runs_readout_mul (g := g) ?_ both
    (here.mono fun _ h => h.1.recv_reg h.2)
    (here.mono fun _ h => (h.1.slot_reg h.2).mul (h.1.gate_reg h.2))
  refine recv.congr (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [n, Lift.arr_inv _ (x.gate_good _ _).real]
  rfl

/-- Nominal summary of prefix of calls, before through bias. -/
def pref (p : Priv D) : ℕ → Arr D.d
  | 0 => 1
  | i + 1 => x.call (p, i) * pref p i

variable {x} {p : Priv D}

namespace Ready

variable (h : x.Ready p)
include h

theorem row {i} (hi : i < x.count p.n) : x.Row (p, i) := ⟨h, hi⟩

theorem param : dist (x.origin p).1 x.l.ref ≤ x.l.rad / 2 :=
  h.toHere.inner.trans (by est [x.good.rad])

open Finset in
theorem pref_move {i} (hi : i ≤ x.count p.n) (v z) :
    Move (x.g p) (x.pref p i) (x.origin p) (x.origin p)
      (v, z) (v, z + ∑ a ∈ range i, pairsPC _ (x.kick (p, a) v))
      (∑ a ∈ range i, x.angle (p, a)) (∑ a ∈ range i, x.duration (p, a)) := by
  induction i with
  | zero =>
    simp only [range_zero, sum_empty, add_zero, pref]
    exact Move.one (h.calm.good h.param)
  | succ i ih =>
    rw [pref, sum_range_succ, ← add_assoc, sum_range_succ, sum_range_succ]
    exact ((h.row hi).call_move v _).mul (ih (Nat.le_of_succ_le hi))

theorem pref_center {i} (hi : i ≤ x.count p.n) :
    (x.pref p i).eval (x.origin p) = x.origin p :=
  (h.pref_move hi 0 0).eval

variable {i : ℕ}

section
variable (hi : i < x.count p.n)
include hi

private theorem one_bound :
    ABound (x.r p 30210) (x.call (p, i)).f (x.origin p) (x.b p 30210) :=
  (h.row hi).call_control.f_bound

private theorem df (v : Loc D.d) :
    fderiv ℝ (x.call (p, i)).f (x.origin p) v =
      v.2 + fderiv ℝ (x.call (p, i)).f (x.origin p) (v.1, 0) := by
  obtain ⟨a, b⟩ := v
  have t (z) : fderiv ℝ (x.call (p, i)).f (x.origin p) (a, z) =
      z + pairsPC D.d (x.kick (p, i) a) :=
    ((h.row hi).call_move ..).snd
  dsimp only
  rw [t, t, zero_add]

end

/-! ### Prefix estimate

For prefix control, on the working radius R (`x.r p 30180`), as long as previous prefixes
land within radius R^0.8:

* the linear term in single-call **displacement** only sees the parameter
  deviation (unchanged along the prefix), so costs R up to losses;
* the quadratic term costs R^1.6 up to losses.

Hence we charge displacement at most R^0.9 per call, sufficient to close
the induction. -/

/-- Fractional powers of the working radius. -/
private abbrev wide (x : Scene D) (p : Priv D) (c : ℝ) := P p (-c * x.k.lo 30180)

private theorem displacement (hi : i < x.count p.n) {B : Arr D.d} {u}
    (hb : ABound (x.r p 30180) (fun z => B.eval z - x.origin p) (x.origin p) u)
    (hu : u < wide x p 0.8) :
    ABound (x.r p 30180) (fun z => (x.call (p, i)).eval (B.eval z) - B.eval z)
      (x.origin p) (wide x p 0.9) := by
  have b := h.one_bound hi
  have param : ABound (x.r p 30180)
      (fun z => ((z - x.origin p).1, (0 : PC D.d))) (x.origin p) (x.r p 30180) :=
    ab_pair ABound.sub_center.fst (ABound.zero.mono (by positivity))
  have linear := param.clm (fderiv ℝ (x.call (p, i)).f (x.origin p))
  have quad := (b.linear_error (by positivity) (by power_bound h.hb; cost)).comp_lt hb hu
  refine (ab_pair (G := PC D.d) (F := Param)
    (ABound.zero.mono (by positivity)) ((quad.add linear).mono ?_)).congr ?_
  · power_bound h.hb [b.norm_fderiv_le (by positivity)]; cost
  intro z _
  have center : (x.call (p, i)).f (x.origin p) = 0 := congrArg Prod.snd (h.row hi).call_center
  refine Prod.ext (sub_self _) ?_
  dsimp only
  rw [center, sub_zero, h.df hi, ← sub_sub]
  simp only [Arr.eval, Prod.snd_sub, Prod.fst_sub, origin, sub_zero, sub_add_cancel]

omit h in
private theorem readout_one (z : Loc D.d) :
    readout (x.g p) 1 z = (z.2, 0) :=
  Prod.ext rfl (Prod.ext rfl (Arr.yaw_one ..))

private theorem base_control :
    Controlled (x.g p) 1 id (x.origin p) (x.r p 30180) (x.b p 30210) := by
  constructor
  · intro z hz
    exact Arr.reg_one (h.calm.good (h.toHere.inner_param (by power_bound h.hb; cost) hz))
  · have offset : ABound (x.r p 30180) Prod.snd (x.origin p) (x.b p 30210) := by
      refine (ABound.sub_center.snd.mono (by power_bound h.hb; cost)).congr ?_
      exact fun z _ => (sub_zero z.2).symm
    exact (ab_pair offset (ABound.zero.mono (by positivity))).congr (fun z _ => readout_one z)

private theorem count_le (hi : i ≤ x.count p.n) : (i : ℝ) ≤ P p (3 * x.k.ey) :=
  (Nat.cast_le.mpr hi).trans h.count

private theorem prefix_bounds (hi : i ≤ x.count p.n) :
    Controlled (x.g p) (x.pref p i) id (x.origin p) (x.r p 30180) ((i + 1 : ℝ) * x.b p 30210) ∧
    ABound (x.r p 30180) (fun z => (x.pref p i).eval z - x.origin p)
      (x.origin p) ((i + 1 : ℝ) * wide x p 0.9) := by
  induction i with
  | zero =>
    simp only [pref, Nat.cast_zero, zero_add, one_mul]
    exact ⟨h.base_control, ABound.sub_center.mono (by power_bound h.hb; cost)⟩
  | succ i ih =>
    change i < x.count p.n at hi
    obtain ⟨control, move⟩ := ih hi.le
    have small : (i + 1 : ℝ) * wide x p 0.9 < wide x p 0.8 := by
      power_bound h.hb [h.count_le hi.le]
      · positivity
      · cost
    rw [pref, Nat.cast_succ, add_comm _ (1 : ℝ)]
    constructor
    · rw [add_mul, one_mul]
      exact ((h.row hi).call_control.comp move
        (small.trans (by power_bound h.hb; cost))).mul_origin control
    · rw [add_mul, one_mul]
      refine ((h.displacement hi move small).add move).congr ?_
      intro z _
      dsimp only
      rw [Arr.eval_mul, sub_add_sub_cancel]

/-- Wide-ball control of the prefix. -/
theorem pref_control (hi : i ≤ x.count p.n) :
    Controlled (x.g p) (x.pref p i) id (x.origin p) (x.r p 30180) (x.b p 30180) := by
  refine (h.prefix_bounds hi).1.mono ?_
  power_bound h.hb [h.count_le hi]
  · positivity
  · cost

end Ready

end Scene
end

namespace Scene

variable {x : Scene D} {p : Priv D}

/-! ### The Picard algorithm

Keep a table of readouts of all prefixes for one input z. Start with guesses
zero and improve all of them in parallel. Only the PC (offset) component is
fed back. For each call we add an `increment`, the readout at that offset
minus the (offset-valued part of the) identity. -/

section
variable (x p)

private def increment (a : Param) (j : ℕ) (w : PC D.d) : PC D.d × ℝ × ℝ :=
  readout (x.g p) (x.call (p, j)) (a, w) - (w, 0)

private def picard (z : Loc D.d) : ℕ → ℕ → PC D.d × ℝ × ℝ
  | 0, _ => 0
  | t + 1, i => (z.2, 0) + ∑ j ∈ Finset.range i, x.increment p z.1 j (picard z t j).1

private abbrev truth (z : Loc D.d) (i : ℕ) := readout (x.g p) (x.pref p i) z

private abbrev small (c : ℝ) := P p (-c * x.k.A)

/-- Target offset precision at round t: each round gains half a power of
the scale L^{-A}. -/
private abbrev error (t : ℕ) := x.small p (0.88 + 0.5 * t)

end

namespace Ready
variable (h : x.Ready p) {z : Loc D.d} (hz : dist z (x.origin p) ≤ x.small p 0.904)
  {i : ℕ}
include h hz

private theorem truth_small (hi : i ≤ x.count p.n) :
    dist (z.1, (x.truth p z i).1) (x.origin p) ≤ x.small p 0.90 := by
  have b := (h.pref_control hi).movement (h.pref_center hi)
    (r := x.small p 0.902) (by power_bound h.hb; cost)
  rw [dist_eq_norm]
  exact (b.bound z (hz.trans_lt (by power_bound h.hb; cost))).trans (by power_bound h.hb; cost)

/-- The true table is fixed by the Picard update, up to the count of calls. -/
private theorem fixed (hi : i ≤ x.count p.n) :
    x.truth p z i =
      (z.2, 0) + ∑ j ∈ Finset.range i, x.increment p z.1 j (x.truth p z j).1 := by
  induction i with
  | zero => rw [truth, pref, Finset.sum_range_zero, add_zero, readout_one]
  | succ i ih =>
    change i < x.count p.n at hi
    have before := (h.pref_control hi.le).regular z
      (hz.trans_lt (by power_bound h.hb; cost))
    have after := (h.row hi).call_control.regular ((x.pref p i).eval z)
      ((h.truth_small hz hi.le).trans_lt (by power_bound h.hb; cost))
    rw [Finset.sum_range_succ, ← add_assoc, ← ih hi.le,
      truth, pref, readout_mul after before]
    rw [increment]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sub, zero_add, add_sub_cancel]
      rfl
    · simp only [Prod.snd_add, Prod.snd_sub, sub_zero]
      rfl

section
omit hz
variable {t : ℕ} {a : Param} {u v : PC D.d}
  (hu : dist (a, u) (x.origin p) ≤ x.small p 0.90)
  (huv : dist u v ≤ x.error p t)
include hu huv

private theorem in_radius :
    dist (a, v) (x.origin p) ≤ x.small p 0.8 := by
  refine (dist_triangle _ (a, u) _).trans ?_
  rw [dist_prod_same_left, dist_comm v]
  refine (add_le_add huv hu).trans ?_
  power_bound h.hb
  cost

/-- Small Lipschitz cost for the reduced increment at a given error level. -/
private theorem reduced (hi : i < x.count p.n) :
    dist (x.increment p a i u).1 (x.increment p a i v).1 ≤ x.small p 0.7 * x.error p t := by
  have rem := remainder_lip (h.one_bound hi) (by positivity)
    (by power_bound h.hb; positivity; cost)
    (hu.trans (by power_bound h.hb; cost)) (h.in_radius hu huv)
  rw [h.df hi, ← dist_eq_norm (a, u), dist_prod_same_left] at rem
  simp only [Prod.snd_sub, Prod.fst_sub, sub_self, Prod.mk_zero_zero, map_zero, add_zero] at rem
  simp only [increment, readout, Prod.fst_sub]
  rw [dist_eq_norm, sub_sub_sub_comm]
  exact rem.trans (mul_le_mul (by power_bound h.hb; cost) huv dist_nonneg (by positivity))

/-- Full increment, with only crude Lipschitz control. -/
private theorem full (hi : i < x.count p.n) :
    dist (x.increment p a i u) (x.increment p a i v) ≤ x.b p 30180 * x.error p t := by
  have hv := h.in_radius hu huv
  have rpos : 0 < x.r p 30210 := by positivity
  have lip := (h.row hi).call_control.bound.lip (half_lt_self rpos)
    (hu.trans (by power_bound h.hb; positivity; cost))
    (hv.trans (by power_bound h.hb; positivity; cost))
  rw [dist_prod_same_left, sub_half] at lip
  refine (dist_sub_sub_le ..).trans ?_
  rw [dist_prod_same_right]
  refine (add_le_add lip huv).trans ?_
  power_bound h.hb [huv]
  · positivity
  · positivity
  · cost

end

omit h hz in
private theorem sum_err {E : Type} [SeminormedAddCommGroup E] {f g : ℕ → E} {u : ℝ}
    (hy : ∀ j < i, dist (f j) (g j) ≤ u) :
    dist (∑ j ∈ Finset.range i, f j) (∑ j ∈ Finset.range i, g j) ≤ i * u := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    dist_sum_sum_le_of_le (Finset.range i) (fun j hj => hy j (Finset.mem_range.mp hj))

private theorem offset_error (hi : i ≤ x.count p.n) (t : ℕ) :
    dist (x.truth p z i).1 (x.picard p z t i).1 ≤ x.error p t := by
  induction t generalizing i with
  | zero =>
    rw [picard]
    have b := h.truth_small hz hi
    rw [Prod.dist_eq] at b
    exact (max_le_iff.mp b).2.trans (by power_bound h.hb; cost)
  | succ t ih =>
    rw [picard, h.fixed hz hi]
    simp only [Prod.fst_add, dist_add_left, Prod.fst_sum]
    apply le_trans (b := i * (x.small p 0.7 * x.error p t))
    · apply sum_err
      intro j hj
      have hj' := hj.trans_le hi
      exact h.reduced (h.truth_small hz hj'.le) (ih hj'.le) hj'
    power_bound h.hb [h.count_le hi]
    · positivity
    · push_cast
      cost

private theorem picard_domain (hi : i ≤ x.count p.n) (t : ℕ) :
    (z.1, (x.picard p z t i).1) ∈ x.defectBall (p, i) := by
  change dist _ (x.origin p) < x.r p 30208
  exact (h.in_radius (h.truth_small hz hi) (h.offset_error hz hi t)).trans_lt
    (by power_bound h.hb; cost)

private theorem picard_error (hi : i ≤ x.count p.n) :
    dist (x.truth p z i) (x.picard p z (rounds x.k + 1) i) ≤ P p (-x.k.hi 28600) := by
  rw [picard, h.fixed hz hi, dist_add_left]
  apply le_trans (b := i * (x.b p 30180 * x.error p (rounds x.k)))
  · apply sum_err
    intro j hj
    have hj' := hj.trans_le hi
    exact h.full (h.truth_small hz hj'.le) (h.offset_error hz hj'.le _) hj'
  power_bound h.hb [h.count_le hi]
  · positivity
  · cost [x.stepsOK]

end Ready

/-! ### Complexity

We do not materialize the table: access entries via arbitrary extensions
supplying also their indices cheaply.
Pay rate `16*(2*k.ey)` per round, for one long sum. -/

variable (x)

private abbrev picardRate (t : ℕ) := x.k.lo 33000 + t * (16 * (2 * x.k.ey))

private theorem picard_runs (t : ℕ)
    {α : Type} {ctx : Ctx α} {p : α → Priv D} {i : α → ℕ} {z : α → Loc D.d}
    (e : Ext x.W ctx p) (ri : Runs .nc ctx i) (rz : RunsR .nc ctx z)
    (hi : ∀ᶠ a in ctx.l, i a ≤ x.count (p a).n)
    (hz : ∀ᶠ a in ctx.l, dist (z a) (x.origin (p a)) ≤ x.small (p a) 0.904) :
    RunsR (.rate (x.picardRate t)) ctx (fun a => x.picard (p a) (z a) t (i a)) := by
  induction t generalizing α with
  | zero =>
    simp only [picard]
    exact RunsR.zero
  | succ t ih =>
    have rate : RateBound ctx.l ctx.n (2 * x.k.ey) (fun a => (i a).size) :=
      (Layout.count_rate x.k).mono (hi.mono fun a h => by
        rw [← e.n a]
        exact Nat.size_le_size h)
    have next : x.picardRate (t + 1) = x.picardRate t + 16 * (2 * x.k.ey) := by
      unfold picardRate; rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
    simp only [picard, next]
    refine (rz.snd.up.pair RunsR.zero).add (.rate_sum_range ri.up rate ?_ (by positivity))
    intro β ctx' q f j rj hj
    have hj' : ∀ᶠ b in ctx'.l, j b < x.count (p (q b)).n :=
      (hj.and (f.tendsto.eventually hi)).mono fun _ h => h.1.trans_le h.2
    have ext : Ext x.J ctx' (fun b => (p (q b), j b)) := Loop.of_priv (e.trans f) rj hj'
    have hz' := f.tendsto.eventually hz
    -- Previous guess for this summand's input offset.
    have guess := (ih (e.trans f) rj (rz.lift f) (hj'.mono fun _ hj => hj.le) hz').fst
    have le : Below (low x.k) (.rate (x.picardRate t)) :=
      le_add_of_nonneg_right (by positivity)
    refine (x.access_call le ext ((rz.lift f).fst.up.pair guess) ?_).sub (guess.pair RunsR.zero)
    filter_upwards [(e.trans f).tendsto.eventually x.ready, hz', hj'] with b h zsmall lt
    exact h.picard_domain zsmall lt.le t

/-- Prediction of a prefix by Picard, including the shifts. -/
public theorem predict_pref
    {α : Type} {ctx : Ctx α} {p : α → Priv D} {i : α → ℕ} {z : α → Loc D.d}
    (e : Ext x.W ctx p) (ri : Runs .nc ctx i) (rz : RunsR .nc ctx z)
    (hi : ∀ᶠ a in ctx.l, i a ≤ x.count (p a).n)
    (hz : ∀ᶠ a in ctx.l, dist (z a) (x.origin (p a)) ≤ P (p a) (-0.904 * x.k.A)) :
    ∃ y, RunsR (middle x.k) ctx y ∧
      ∀ᶠ a in ctx.l,
        dist (readout (x.g (p a)) (x.pref (p a) (i a)) (z a)) (y a) ≤
          P (p a) (-x.k.hi 28600) := by
  have le : x.picardRate (rounds x.k + 1) ≤ x.k.lo 31600 := by
    unfold picardRate
    rw [Nat.cast_succ]
    cost [x.rateOK]
  refine ⟨_, (x.picard_runs _ e ri rz hi hz).rate_mono le, ?_⟩
  filter_upwards [e.tendsto.eventually x.ready, hz, hi] with a h zsmall ci
  exact h.picard_error zsmall ci

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
