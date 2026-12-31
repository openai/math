module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Design
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Three.Interpolation
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse

/-!
# Frame changes and estimates around a packet

Towards tick soundness we do the estimates for the trails here. We separately
analyze the blocks in the design and the "signal" around the calibrated reset.
The key is the Taylor estimate in the signal section below; this will also give
the comparison estimates in `Soundness`.

## Before packet/frame changes

Here we treat the blocks before pulling back to the tick's input section.
Indeed the raw sides are just conversions, for which we check windows and
apply the bridge. The raw middle block has all estimates from calibration.

We also check that the arrival frame lands in a reverse through domain. This
uses the post block of the predecessor tick (the machine is reversible).

Finally we give formulas for making the frame changes, preparing for the
estimates and prediction.

All estimates here and in subsequent files are at a single `Kit.Here` row.
In particular the base `scaleL` has all required scale separation, and
arithmetic reduces to estimates in exponents.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit

open Filter NC Mask Two Final
open CC (Packet)
open scoped FastNormed FastCore

variable {D : Dim}

open Metric

section Background

/-- End a power comparison using the base and the knob budget. -/
scoped macro &"spend " g:term:max : tactic =>
  `(tactic| (power_bound (Here.hb $g); cost))

section

variable (B : Kit D) (i : Row D)

/-! ### Radii, parameters and pullback bounds -/

/-- Slightly extended tick radius, for prediction. -/
abbrev wide := B.X i (-0.9564)

/-- Raw side-block radius, before the right adapter. -/
abbrev alley := B.X i (-0.9552)

theorem h_le : ‖B.h i‖ ≤ P i (-B.k.A) :=
  (Real.norm_of_nonneg (B.h_pos i).le).trans_le (grain_le ..)

theorem h_ge : P i (-B.k.A) / 2 ≤ B.h i :=
  le_grain (B.k.lo_pos _).le _

private theorem live_le : ‖B.k.live i.1‖ ≤ P i (-(0.906 * B.k.A)) :=
  (Real.norm_of_nonneg (grain_pos _ _).le).trans_le (grain_le ..)

variable {B i} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r u : ℝ} {c : E → Loc D.d} {x : E}

theorem ab_offset (hc : ABound r (fun y => c y - B.o i) x u) :
    ABound r (fun y => (c y).2) x u :=
  hc.snd.congr fun _ _ => (sub_zero _).symm

namespace Here

variable (g : B.Here i)
include g

private theorem wide_gt : radius B.k i.1 < B.wide i := by
  unfold radius; spend g

theorem param (hc : ABound r (fun y => c y - B.o i) x u)
    (hu : u ≤ B.X i (-0.8)) :
    ABound r (fun y => (c y).1 - B.l.ref) x (B.l.rad / 2) := by
  have hn : ‖B.a i - B.l.ref‖ ≤ B.X i (-1.0399) :=
    (dist_eq_norm ..).symm.trans_le g.close
  refine (((hc.mono hu).fst.add (ABound.const (B.a i - B.l.ref))).mono ?_).congr
    (fun _ _ => (sub_add_sub_cancel _ _ _).symm)
  power_bound g.hb [hn] [g.rad]
  · positivity
  · cost

private theorem inner {p} (hp : dist p (B.a i) ≤ B.X i (-0.8)) :
    dist p B.l.ref ≤ B.l.rad / 2 := by
  refine ((dist_triangle ..).trans (add_le_add hp g.close)).trans ?_
  power_bound g.hb [] [g.rad]
  · positivity
  · cost

theorem inner_a : dist (B.a i) B.l.ref ≤ B.l.rad / 2 :=
  g.inner (by rw [dist_self]; positivity)

theorem book_short :
    (B.book i).len ≤ B.b i 31400 := by
  have hlen : B.rlen i ≤ B.b i 31500 := g.trace.calibrated.length
  dsimp only [book]
  rw [Nat.cast_add, Nat.cast_add]
  refine (add_le_add (g.short false) (add_le_add hlen (g.short true))).trans ?_
  spend g

end Here

/-! ### Windows and raw trails -/

open Bridge

private theorem rect_small {z : Pairs D.d ℂ} (hu : 0 ≤ u) (hz : z ∈ rect u u) : ‖z‖ ≤ u :=
  (pi_norm_le_iff_of_nonneg hu).mpr (by rintro (a | a); exact hz.1 a; exact hz.2 a)

namespace Here

variable (g : B.Here i)
include g

private theorem place_small (lane off mem s)
    {z : Pairs D.d ℂ} (hz : ‖z‖ ≤ B.X i (-0.8)) :
    ‖(B.place i lane off mem s).f z‖ ≤ B.b i 31400 ∧
    ‖(B.place i lane off mem s).cot z‖ ≤ B.b i 31400 := by
  let t := B.packet.disp B.k i.1 s
  have ht : ‖t‖ ≤ P i (-(0.906 * B.k.A)) := by
    change ‖B.k.live i.1 * B.value i s‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (B.live_le i) (g.value s) (by positivity) (by positivity)).trans_eq (mul_one _)
  have hw : ‖(Packet.trans t).f z‖ ≤ 1 := by
    rw [Packet.trans_f]
    refine (norm_add_le ..).trans ?_
    rw [Pi.norm_single, Complex.norm_real]
    exact (add_le_add hz ht).trans (by spend g)
  rw [place, Packet.place, Lift.cot_mul, Packet.trans_cot, zero_add]
  have seat := g.seat lane off mem
  exact ⟨(seat.small hw).trans (by spend g),
    ((seat.cot _).trans hw).trans (by spend g)⟩

theorem window {s} (hs : (B.M i).Valid s) (post) :
    Window B.k i.1 (B.path i post s) (B.reach i) (B.reach i) := by
  have hm : rect (d := D.d) (B.reach i) (B.reach i) ⊆ closedBall 0 (B.reach i) :=
    fun _ hz => mem_closedBall_zero_iff.mpr (rect_small (by unfold reach Packet.reach; positivity) hz)
  refine ⟨?_, ?_, Or.inl ?_⟩
  · rw [g.path_len hs]
    exact (g.short post).trans (by spend g)
  · have h := (g.prePost post s hs).mono hm
    rwa [h.length, h.start, h.stop]
  · rw [g.path_start hs]
    refine ⟨g.place_good .., fun z hz => ?_⟩
    have hz := (mem_closedBall_zero_iff.mp (hm hz)).trans
      (show B.reach i ≤ B.X i (-0.8) by unfold reach Packet.reach; spend g)
    exact (g.place_small _ _ _ _ hz).2.trans (by spend g)

private theorem side_on {s} (hs : (B.M i).Valid s) (post) :
    (B.bare i post s).On (B.track i) id (B.o i)
      (B.alley i) (B.b i 30300) (P i (-B.k.thru)) := by
  obtain ⟨δ, hδ, ht⟩ := g.bridge
  have rp : 0 < B.reach i := by unfold reach Packet.reach; positivity
  have hc : ABound (B.reach i) (fun z => id z - B.o i) (B.o i) (B.reach i) :=
    ABound.sub_center
  refine (ht _ true (g.window hs post) id (B.o i) _ rp
    (g.param (c := id) hc (by unfold reach Packet.reach; spend g))
    (ab_offset (c := id) hc).fst (ab_offset (c := id) hc).snd).shrink ?_
  unfold reach Packet.reach
  power_bound g.hb [] [hδ]
  cost

end Here

abbrev yard (B : Kit D) (i : Row D) (z : Zone) :=
  z.elim (B.X i (-0.905)) (fun _ => B.alley i)

/-- Slightly inside `yard`. -/
abbrev pad (B : Kit D) (i : Row D) (z : Zone) :=
  z.elim (B.X i (-0.9051)) (fun _ => B.X i (-0.9555))

namespace Here

variable (g : B.Here i)
include g

private theorem pad_lt (z) : B.pad i z < B.yard i z := by
  cases z <;> dsimp only [pad, yard, Option.elim] <;> spend g

theorem raw_on {s} (hs : (B.M i).Valid s) (z) :
    (B.raw i z s).On (B.track i) id (B.o i)
      (B.yard i z) (B.b i 30100) (P i (-B.k.hi 28000)) := by
  cases z with
  | none =>
    have rc : (B.raw i none s).On (B.track i) id (B.o i)
        (B.yard i none) (B.b i 30100) (P i (-B.k.syn)) := g.trace.calibrated.on
    exact rc.mono le_rfl (by spend g)
  | some post =>
    exact (g.side_on hs post).mono (by spend g) (by spend g)

/-! ### Arrival -/

private theorem arrival_control (s) :
    Controlled (B.g i) (B.arrival i s) id (B.o i)
      (B.X i (-0.8)) (B.b i 31400) := by
  have hc : ABound (B.X i (-0.8)) (fun y => id y - B.o i) (B.o i) (B.X i (-0.8)) :=
    ABound.sub_center
  exact g.calm.control_arr (g.place_good ..) (g.param (c := id) hc le_rfl)
    (ab_offset (c := id) hc).fst (ab_offset (c := id) hc).snd
    (fun _ hz => (g.place_small _ _ _ _ (rect_small (by positivity) hz)).1)
    (fun _ hz => (g.place_small _ _ _ _ (rect_small (by positivity) hz)).2)

private theorem action_small (c : Cmd D.d) :
    dist (((Packet.action B.k i.1 c).arr (B.l.s i.1)).eval (B.o i)) (B.o i) ≤
      B.wide i := by
  have ha : ABound 1 (fun _ : ℝ => (0 : PC D.d)) 0 0 := ABound.zero
  have hg := CC.Live.good_action B.k i.1 c
  have hb := ab_f (c := fun _ : ℝ => B.o i) (B := 3 * B.h i)
    hg (B.l.s i.1) ha.fst ha.snd (fun z hz => by
      have h0 := le_antisymm (rect_small le_rfl hz) (norm_nonneg _)
      rw [norm_eq_zero.mp h0]
      exact Packet.action_norm_zero ..)
  rw [Prod.dist_eq, Arr.fst_eval, dist_self, Arr.snd_eval, o, dist_zero_right]
  refine max_le (by positivity) ((hb.norm_le zero_lt_one).trans ?_)
  power_bound g.hb [B.h_le i]
  cost

/-- Using the previous packet's last slot gives a point of the
reverse region, close enough for our whole arrival frame. -/
private theorem via_post {s} (hs : (B.M i).Valid s) :
    ∃ t : B.E.score.Tag, ∃ y, dist y (B.o i) ≤ B.wide i ∧
      (B.arrival i ((B.M i).step s)).f y ∈ Lab.region false t := by
  have hp : 0 < (B.path i true s).len := by
    rw [g.path_len hs]; exact g.post_pos
  have hr : ‖(B.o i).2‖ ≤ B.reach i := by
    rw [o, norm_zero]
    unfold reach Packet.reach; positivity
  have hy := (g.window hs true).convert_region (x := B.o i) B.he B.l false hp
    (embed_mem ((norm_fst_le _).trans hr) ((norm_snd_le _).trans hr))
  have h0 : (convert B.l false i.1 (B.path i true s)).loc 0 =
      (B.path i true s).stop.arr (B.l.s i.1) := convert_start ..
  rw [h0, g.post_arr hs, f_mul] at hy
  exact ⟨_, _, g.action_small _, hy⟩

private theorem arrival_dist (s) {x y : Loc D.d}
    (hx : dist x (B.o i) ≤ B.wide i)
    (hy : dist y (B.o i) ≤ B.wide i) :
    dist ((B.arrival i s).eval x) (B.a i, (B.arrival i s).f y) ≤ B.l.rad := by
  rw [Prod.dist_eq, Arr.fst_eval, Arr.snd_eval]
  have ht : B.wide i ≤ B.X i (-0.8) / 2 := by
    power_bound g.hb
    · positivity
    · cost
  apply max_le
  · rw [Prod.dist_eq, max_le_iff] at hx
    refine hx.1.trans ?_
    power_bound g.hb [] [g.rad]
    cost
  · refine ((g.arrival_control s).f_bound.lip (half_lt_self (by positivity))
      (mem_closedBall.mpr (hx.trans ht)) (mem_closedBall.mpr (hy.trans ht))).trans ?_
    rw [sub_half]
    have hxy := (dist_triangle_right x y (B.o i)).trans (add_le_add hx hy)
    power_bound g.hb [hxy] [g.rad]
    · positivity
    · positivity
    · cost

theorem arrival {s} (hs : (B.M i).Valid s) :
    Frame B.l B.k i.1 (B.a i) false (B.arrival i s) := by
  constructor
  · exact ((g.arrival_control s).shrink (by unfold radius; spend g)).mono (by spend g)
  obtain ⟨t, y, hy, hz⟩ := g.via_post (g.machine.back hs)
  rw [g.machine.step_back hs] at hz
  refine ⟨.inl t, fun x hx => ?_⟩
  rw [B.l.domain_eq _ _ (by exact Sum.inl_ne_inr)]
  have ha : B.a i ∈ B.l.params :=
    mem_closedBall.mpr (g.inner_a.trans (half_le_self g.calm.rad_pos.le))
  exact g.through.reaches false t _ ha _ hz (mem_closedBall.mpr (g.arrival_dist s
    ((mem_ball.mp hx).trans g.wide_gt).le hy))

end Here

end

/-! ## Frame-change formulas

Pointwise readouts, including regularity along the calculation.
-/

abbrev Reading (d : ℕ) := PC d × ℝ × ℝ

structure Reads {d : ℕ} (g h : Prim d) (a : Arr d) (x : Loc d) (r : Reading d) : Prop where
  reg : a.Reg g h x
  eq : readout h a x = r

namespace Reads

variable {d : ℕ} {g h j : Prim d} {a b : Arr d} {x : Loc d} {r s : Reading d}

private theorem congr (ha : Reads g j a x r) (e : r = s) : Reads g j a x s := e ▸ ha

private theorem eval (ha : Reads g j a x r) : a.eval x = (x.1, r.1) := by rw [← ha.eq]; rfl

private theorem trans (ha : Reads g h a x r) (hb : Reads h j b (x.1, r.1) s) :
    Reads g j (b * a) x (s.1, r.2 + s.2) := by
  rw [← ha.eval] at hb
  refine ⟨hb.reg.mul ha.reg, ?_⟩
  rw [readout_mul hb.reg ha.reg, ha.eq, hb.eq]
  exact Prod.ext (zero_add _) rfl

private theorem inv (ha : Reads g h a x r) :
    Reads h g a⁻¹ (x.1, r.1) (x.2, -r.2) := by
  rw [← ha.eval]
  refine ⟨ha.reg.inv, ?_⟩
  rw [readout, ha.reg.yaw_inv, Arr.K_inv, ← Arr.snd_eval, Arr.eval_inv_eval, ← ha.eq]
  rfl

end Reads

variable (B : Kit D) (i : Row D)

@[expose] section

def offset (v : ℝ) : PC D.d := (B.k.live i.1 * v) • first D

def send (v) (x : Loc D.d) := (x.1, x.2 + B.offset i v)

def receive (v) (r : Reading D.d) := (r.1 - B.offset i v, r.2)

def driftVals (post : Bool) (p : Param) : ℝ × ℝ :=
  let c := signed true (B.slots i post)
  (c * B.l.bias i.1 p, -(c * bj B.l i.1 p))

def intoLevel (x : Loc D.d) := (x.1, B.h i • x.2)

def turn := totalYaw (B.laps i)

/-- Level readout converted for input x in comparison units. -/
def converted (x : Loc D.d) (r : Reading D.d) : Reading D.d :=
  let f := pau (B.h i • x.2) - pau r.1
  ((B.h i)⁻¹ • r.1, r.2.1 + B.l.s i.1 x.1 * f + B.turn i * x.1.1,
    r.2.2 - sj B.l i.1 x.1 * f - B.turn i)

end

private theorem first_norm : ‖first D‖ = 1 := by simp [first, Prod.norm_def, Pi.norm_single]

private theorem offset_zero : B.offset i 0 = 0 := by rw [offset, mul_zero, zero_smul]

theorem send_zero (x) : B.send i 0 x = x := by rw [send, offset_zero, add_zero]

private theorem shift_f (v x) : (B.shift i v).f x = x.2 + B.offset i v := by
  let t := B.k.live i.1 * v
  have h := Bridge.embed_arr (d := D.d) (Packet.trans_good t).real (B.l.s i.1) x
  rw [Packet.trans_f] at h
  apply (pairsPC D.d).symm.injective
  rw [map_add, offset, map_smul]
  funext a
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Complex.ofReal_injective
  refine (congrFun h a).trans ?_
  rw [Pi.add_apply, Bridge.embed, Complex.ofReal_add]
  congr 1
  cases a with
  | inl j =>
    rw [pairsPC_symm_inl, first]
    by_cases h0 : j = 0
    · simp only [h0, Pi.single_eq_same, mul_one, t]
    · simp [h0]
  | inr j =>
    rw [pairsPC_symm_inr, first, Pi.single_eq_of_ne (by simp)]
    simp

private theorem trans_cot_real (t) (w : Pairs D.d ℝ) : (Packet.trans t).realPart.cot w = 0 := by
  have e := (Packet.trans_good t).real.rel.cot w
  rw [Packet.trans_cot] at e
  exact Complex.ofReal_eq_zero.mp e.symm

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem shift_reads (v) (x : Loc D.d) (hx : dist x.1 B.l.ref ≤ B.l.rad / 2) :
    Reads (B.g i) (B.g i) (B.shift i v) x (x.2 + B.offset i v, 0) := by
  have hg := Packet.trans_good (d := D.d) (B.k.live i.1 * v)
  refine ⟨hg.reg_arr (g.calm.good hx), ?_⟩
  rw [readout, shift_f, shift, Lift.arr_K, hg.yaw_arr (g.calm.scale_diff hx), trans_cot_real,
    mul_zero, mul_zero, neg_zero]
  rfl

private theorem bias_reads (post) (x : Loc D.d) (hx : dist x.1 B.l.ref ≤ B.l.rad / 2) :
    Reads (B.g i) (B.g i) (B.bias i post) x (x.2, B.driftVals i post x.1) := by
  refine ⟨g.calm.drift_reg hx _ _, ?_⟩
  rw [readout, bias, drift_f, drift_K, g.calm.drift_yaw hx, driftVals]

theorem enter_reads (v) (x : Loc D.d) (hx : dist x.1 B.l.ref ≤ B.l.rad / 2) :
    Reads (B.g i) (B.g i) (B.enter i v) x ((B.send i v x).2, B.driftVals i false x.1) :=
  ((g.shift_reads v x hx).trans (g.bias_reads false (B.send i v x) hx)).congr
    (Prod.ext rfl (zero_add _))

variable {x : Loc D.d} (hx : dist x.1 B.l.ref ≤ B.l.rad / 2) {v : ℝ} {r : Reading D.d}
include hx

private theorem level_reads
    (hr : Reads (B.g i) (B.g i) (B.reset i).core (B.send i v x) r) :
    Reads (B.g i) (B.g i) (B.level i v) x (B.receive i v r) := by
  have back := (g.shift_reads v (x.1, r.1 - B.offset i v) hx).inv
  simp only [sub_add_cancel, neg_zero] at back
  rw [level, mul_assoc]
  exact (((g.shift_reads v x hx).trans hr).trans back).congr
    (Prod.ext rfl (show 0 + r.2 + 0 = r.2 from by rw [zero_add, add_zero]))

theorem pre_reads :
    Reads (B.g i) (B.g i) (B.feed i false v) x (x.2, 0) := by
  rw [feed, Bool.cond_false]
  refine ⟨Arr.reg_one (g.calm.good hx), ?_⟩
  rw [readout, Arr.yaw_one]
  rfl

theorem post_reads (hr : Reads (B.g i) (B.g i) (B.level i v) x r) :
    Reads (B.g i) (B.g i) (B.feed i true v) x (r.1, r.2 - B.driftVals i true x.1) := by
  rw [sub_eq_add_neg]
  exact hr.trans (g.bias_reads true (x.1, r.1) hx).inv

theorem comparison_reads
    (hr : Reads (B.g i) (B.g i) (B.level i v) (B.intoLevel i x) r) :
    Reads (B.sym i) (B.sym i) ((B.comparison i).map v) x (B.converted i x r) := by
  let z := B.h i • x.2
  let w := (B.h i)⁻¹ • r.1
  have hh := (B.h_pos i).ne'
  have hg := g.calm.good hx
  have u : Reads (B.sym i) (B.g i) (B.U i) x
      (z, B.l.s i.1 x.1 * pau z, -sj B.l i.1 x.1 * pau z) := by
    refine ⟨unit_reg hh hg, ?_⟩
    rw [readout, U, unit_f _ hh, unit_K, unit_yaw hh (g.calm.scale_diff hx), sj]
  have v' : Reads (B.g i) (B.sym i) (B.U i)⁻¹ (x.1, r.1)
      (w, -(B.l.s i.1 x.1 * pau r.1), sj B.l i.1 x.1 * pau r.1) := by
    have hg' : (B.g i).Good (x.1, r.1).1 := hg
    refine ⟨unit_inv_reg hh hg', ?_⟩
    rw [readout, U, unit_inv_f _ hh, unit_inv_K _ hh, unit_inv_yaw hh hg', sj]
  have t : Reads (B.sym i) (B.sym i) (whole (B.laps i)) (x.1, w)
      (w, -B.turn i * x.1.1, B.turn i) := by
    refine ⟨whole_reg _ (good_unit hh hg), ?_⟩
    rw [readout, whole_f, whole_K, whole_yaw, turn]
  refine (((u.trans hr).trans v').trans t.inv).congr ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [converted, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, z] <;> est

end Here

end Background

/-!
## Signal around a packet and changes of frame

Test the tick at level offsets of radius at most `X^(-.95585)` (X denotes
the encounter scale). For interpolation, allow the packet value itself to
vary analytically and even be as large as `X^.0008`. We show:

* This still fits when entering the reset: adding the packet displacement
  leaves a small margin inside radius `X^(-.905)`.
* For the level comparison error, i.e. the error with biases already taken
  into account but before unit change and removal of turns, we can read
  calibration as if there were **no** packet, up to an error
  `X^(-1.8)` at these offsets. This relies on linear accuracy of calibration
  on the packet axis, including for the angle.
* Consequently the new offsets when entering the post-block fit too.

`Trial` is the chart condition for these results; `signal` the explicit
readout of the level error. We also prepare to compose with the raw blocks.
-/

variable (B : Kit D) (i : Row D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] section

abbrev core := readout (B.g i) (B.reset i).core

abbrev center := B.core i (B.o i)

def signal (v) (x) :=
  B.receive i v (B.core i (B.send i v x))

abbrev V := (B.reset i).response.V

abbrev maxPacket := B.X i 0.0008

abbrev maxExp := -0.95585 * B.k.A

structure Trial (c : E → Loc D.d) (v : E → ℝ) (t : E) (r μ : ℝ) : Prop where
  lo : -B.k.A ≤ μ
  hi : μ ≤ B.maxExp
  chart : ABound r (fun y => c y - B.o i) t (P i μ)
  value : ABound r v t (B.maxPacket i)

end

private theorem receive_zero (w) : B.receive i 0 w = w := by
  rw [receive, offset_zero, sub_zero]

theorem signal_zero : B.signal i 0 (B.o i) = B.center i := by
  rw [signal, send_zero, receive_zero]

private noncomputable def tangent := fderiv ℝ (B.core i) (B.o i)

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem controlled :
    Controlled (B.g i) (B.reset i).core id (B.o i) (B.r i 30100) (B.b i 30100) :=
  g.trace.calibrated.control

private theorem core_bound :
    ABound (B.r i 30100) (B.core i) (B.o i) (B.b i 30100) :=
  g.controlled.bound

theorem center_bound : ‖B.center i‖ ≤ B.b i 30100 :=
  g.core_bound.norm_le (by positivity)

theorem center_fst : (B.center i).1 = 0 := g.trace.calibrated.center

private theorem center_reg : (B.reset i).core.Reg (B.g i) (B.g i) (B.o i) :=
  g.controlled.regular _ (mem_ball_self (by positivity))

private theorem tangent_eq (p z) :
    tangent B i (p, z) =
      (z + B.V i p,
        fderiv ℝ (B.reset i).core.K (B.o i) (p, z),
        fderiv ℝ ((B.reset i).core.yaw (B.g i)) (B.o i) (p, z)) := by
  have h := g.center_reg
  have hf : fderiv ℝ (B.reset i).core.f (B.o i) (p, z) = z + B.V i p :=
    g.trace.calibrated.linear p z
  rw [← hf]
  exact DFunLike.congr_fun
    (h.analytic_f.differentiableAt.hasFDerivAt.prodMk
      (h.analytic_K.differentiableAt.hasFDerivAt.prodMk
        h.analytic_yaw.differentiableAt.hasFDerivAt)).fderiv (p, z)

private theorem tangent_first :
    tangent B i (0, first D) = (first D, 0) := by
  have hy : fderiv ℝ ((B.reset i).core.yaw (B.g i)) (B.o i) (0, first D) =
      (B.g i).scale (B.a i) * 0 :=
    g.trace.calibrated.slope _
  have hk := g.center_reg.exact_nhds.self_of_nhds (first D)
  have he : (B.reset i).core.eval (B.o i) = B.o i := Prod.ext rfl g.center_fst
  have hb : (B.g i).beta (B.o i) = 0 := by simp [Prim.beta]
  rw [he, hb] at hk
  rw [g.tangent_eq, map_zero, add_zero, hy, mul_zero, hk]
  change (first D, (0 : ℝ) - 0, (0 : ℝ)) = _
  rw [sub_self]
  rfl

private theorem send_tangent (v) (x) :
    B.signal i v x - B.center i - tangent B i (x - B.o i) =
      B.core i (B.send i v x) - B.center i - tangent B i (B.send i v x - B.o i) := by
  let t := B.k.live i.1 * v
  have hx : B.send i v x - B.o i = x - B.o i + t • ((0 : Param), first D) := by
    rw [sub_add_eq_add_sub]
    congr 1
    exact Prod.ext (by simp [send]) rfl
  have hz : B.signal i v x =
      B.core i (B.send i v x) - t • (first D, (0 : ℝ × ℝ)) := by
    rw [signal, receive]
    exact Prod.ext rfl (by simp)
  rw [hz, hx, map_add, map_smul, g.tangent_first, ← sub_sub]
  rw [sub_right_comm _ (t • _), sub_right_comm _ (t • _)]

end Here

namespace Trial

variable {B i} {c : E → Loc D.d} {v : E → ℝ} {t : E} {r μ : ℝ}
    (h : B.Trial i c v t r μ) (g : B.Here i)
include h g

/-! ### Inputs and core response -/

private theorem maxChart :
    ABound r (fun y => c y - B.o i) t (P i B.maxExp) :=
  h.chart.mono (by power_bound g.hb; exact h.hi)

theorem param :
    ABound r (fun y => (c y).1 - B.l.ref) t (B.l.rad / 2) :=
  g.param (h.maxChart g) (by spend g)

theorem inner {y} (hy : y ∈ ball t r) :
    dist (c y).1 B.l.ref ≤ B.l.rad / 2 :=
  (dist_eq_norm ..).trans_le ((h.param g).bound _ hy)

theorem send_bound :
    ABound r (fun y => B.send i (v y) (c y) - B.o i) t (B.X i (-0.9051)) := by
  have ho : ABound r (fun y => B.offset i (v y)) t (B.X i (-0.90515)) := by
    refine (((ABound.const (B.k.live i.1)).mul h.value).smul (ABound.const (first D))).mono ?_
    rw [first_norm, mul_one]
    power_bound g.hb [B.live_le i]
    cost
  refine (((h.maxChart g).add
    ((ABound.zero (F := Param)).prodMk ho)).mono ?_).congr fun y _ => ?_
  · rw [max_eq_right (by positivity)]
    spend g
  · dsimp only
    rw [sub_add_eq_add_sub]
    congr 1
    exact Prod.ext (add_zero _).symm rfl

theorem level_signal {y} (hy : y ∈ ball t r) :
    Reads (B.g i) (B.g i) (B.level i (v y)) (c y) (B.signal i (v y) (c y)) := by
  have hs : B.send i (v y) (c y) ∈ ball (B.o i) (B.r i 30100) :=
    mem_ball.mpr ((dist_eq_norm ..).trans_lt (((h.send_bound g).bound _ hy).trans_lt
      (by spend g)))
  exact g.level_reads (h.inner g hy) ⟨g.controlled.regular _ hs, rfl⟩

private theorem error :
    ABound r (fun y => B.signal i (v y) (c y) - B.center i - tangent B i (c y - B.o i))
      t (B.X i (-1.8)) := by
  have ht := g.core_bound.linear_error (s := B.X i (-0.905)) (by positivity) (by spend g)
  exact ((ht.comp_lt (h.send_bound g) (by spend g)).mono (by spend g)).congr
    (fun _ _ => g.send_tangent ..)

/-- Reduced calibration to the first order, packet or no packet. -/
theorem reduced :
    ABound r (fun y =>
      (B.signal i (v y) (c y)).1 - (c y).2 - B.V i ((c y).1 - B.a i))
      t (B.X i (-1.8)) := by
  refine (h.error g).fst.congr fun y _ => ?_
  have : c y - B.o i = ((c y).1 - B.a i, (c y).2) := Prod.ext rfl (sub_zero _)
  dsimp only
  rw [this, g.tangent_eq]
  rw [Prod.fst_sub, Prod.fst_sub, g.center_fst, sub_zero, sub_sub]

/-- Change of each readout from calibration center, with a small allowance. -/
theorem variation :
    ABound r (fun y => B.signal i (v y) (c y) - B.center i)
      t (P i (μ + B.k.lo 30080)) := by
  have hn : ‖tangent B i‖ ≤ B.b i 30100 / B.r i 30100 :=
    g.core_bound.norm_fderiv_le (by positivity)
  refine ((h.error g).add (h.chart.clm (tangent B i))).mono ?_ |>.congr
    (fun _ _ => (sub_add_cancel _ _).symm)
  power_bound g.hb [hn]
  cost [h.lo]

private theorem signal_fst :
    ABound r (fun y => (B.signal i (v y) (c y)).1) t (P i (μ + B.k.lo 30080)) :=
  (h.variation g).fst.congr fun _ _ => by dsimp only; rw [Prod.fst_sub, g.center_fst, sub_zero]

private theorem signal_bound :
    ABound r (fun y => B.signal i (v y) (c y)) t (B.b i 30090) := by
  refine (((h.variation g).add (ABound.const (B.center i))).mono ?_).congr
    (fun _ _ => (sub_add_cancel _ _).symm)
  power_bound g.hb [g.center_bound]
  cost [h.hi]

end Trial

/-! ### Right frames -/

abbrev wire (z v) := readout (B.g i) (B.adapter i z v)

abbrev port (z v) := (B.adapter i z v).eval

/-- Pull a raw-block readout to tick coordinates; uses a packet-value
argument that need not match any actual state. -/
@[expose] def sample (z s j v x) :=
  (0, (B.wire i z v x).2) + readout (B.g i) ((B.raw i z s).loc j) (B.port i z v x)

namespace Trial

variable {B i} {c : E → Loc D.d} {v : E → ℝ} {t : E} {r μ : ℝ}
    (h : B.Trial i c v t r μ) (g : B.Here i)
include h g

private theorem drift_bound (post) :
    ABound r (fun y => B.driftVals i post (c y).1) t (B.b i 31400) := by
  let a (y) := (c y).1
  have hc : ABound r (fun _ => signed true (B.slots i post)) t (B.b i 31500) :=
    (ABound.const _).mono ((norm_signed ..).le.trans (g.short _))
  refine ab_pair
    ((hc.mul (g.calm.bias_comp (a := a) (h.param g))).mono ?_)
    (((hc.mul (g.calm.bj_comp (a := a) (h.param g))).neg).mono ?_) <;> spend g

private theorem payload (z) :
    (∀ y ∈ ball t r,
      (B.adapter i z (v y)).Reg (B.g i) (B.g i) (c y)) ∧
    ABound r (fun y => (B.wire i z (v y) (c y)).1) t (B.pad i z) ∧
    ABound r (fun y => (B.wire i z (v y) (c y)).2) t (B.b i 30080) := by
  suffices ∃ f : E → PC D.d, ∃ k : E → ℝ × ℝ,
      (∀ y ∈ ball t r, Reads (B.g i) (B.g i) (B.adapter i z (v y)) (c y) (f y, k y)) ∧
      ABound r f t (B.pad i z) ∧ ABound r k t (B.b i 30080) by
    obtain ⟨f, k, hr, hf, hk⟩ := this
    exact ⟨fun y hy => (hr y hy).reg,
      hf.congr (fun y hy => congrArg Prod.fst (hr y hy).eq),
      hk.congr (fun y hy => congrArg Prod.snd (hr y hy).eq)⟩
  rcases z with (_ | (_ | _))
  · exact ⟨_, _, fun y hy => g.enter_reads _ _ (h.inner g hy),
      ab_offset (h.send_bound g),
      (h.drift_bound g false).mono (by spend g)⟩
  · refine ⟨_, _, fun y hy => g.pre_reads (v := v y) (h.inner g hy),
      (ab_offset (h.maxChart g)).mono ?_, ABound.zero.mono (by positivity)⟩
    change _ ≤ B.X i (-0.9555)
    spend g
  · refine ⟨_, _, fun y hy => g.post_reads (h.inner g hy) (h.level_signal g hy),
      (h.signal_fst g).mono ?_,
      ((h.signal_bound g).snd.sub (h.drift_bound g true)).mono (by spend g)⟩
    change _ ≤ B.X i (-0.9555)
    power_bound g.hb; cost [h.hi]

private theorem adapter_reg (z) : ∀ y ∈ ball t r,
    (B.adapter i z (v y)).Reg (B.g i) (B.g i) (c y) :=
  (h.payload g z).1

private theorem wire_bound (z) :
    ABound r (fun y => B.wire i z (v y) (c y)) t (B.b i 30080) := by
  obtain ⟨-, hf, hk⟩ := h.payload g z
  refine ab_pair (hf.mono ?_) hk
  cases z <;> dsimp only [pad, Option.elim] <;> spend g

theorem port_pad (z) :
    ABound r (fun y => B.port i z (v y) (c y) - B.o i) t (B.pad i z) := by
  refine (ab_pair ((h.maxChart g).fst.mono ?_) (h.payload g z).2.1).congr
    (fun y _ => Prod.ext rfl (sub_zero _))
  cases z <;> dsimp only [pad, Option.elim] <;> spend g

/-! ### Raw pullback and interpolation -/

variable {s} (hs : (B.M i).Valid s)
include hs

private theorem on (z) :
    (B.raw i z s).On (B.track i) (fun y => B.port i z (v y) (c y))
      t r (B.b i 30100) (P i (-B.k.hi 28000)) :=
  (g.raw_on hs z).comp (h.port_pad g z) (g.pad_lt z)

variable {z : Zone} {j : ℕ} (hj : j ≤ B.len i z)
include hj

private theorem control :
    Controlled (B.g i) ((B.raw i z s).loc j) (fun y => B.port i z (v y) (c y))
      t r (B.b i 30100) :=
  (h.on g hs z).control j (by rwa [g.len_eq hs])

theorem sample_bound :
    ABound r (fun y => B.sample i z s j (v y) (c y)) t (B.b i 30070) :=
  ((ab_pair (ABound.zero.mono (by positivity)) (h.wire_bound g z).snd).add
    (h.control g hs hj).bound).mono (by spend g)

private theorem sample_readout {y} (hy : y ∈ ball t r) :
    readout (B.g i) ((B.raw i z s).loc j * B.adapter i z (v y)) (c y) =
      B.sample i z s j (v y) (c y) :=
  readout_mul ((h.control g hs hj).regular _ hy) (h.adapter_reg g z _ hy)

end Trial

namespace Here

variable {B i} (g : B.Here i)
include g

/-! ### Pullback in tick coordinates -/

theorem standard (s) :
    B.Trial i id (fun _ => B.value i s) (B.o i) (B.wide i) B.maxExp where
  lo := by cost
  hi := le_rfl
  chart := ABound.sub_center.mono (by spend g)
  value := (ABound.const _).mono ((g.value s).trans (by spend g))

theorem piece_readout {s} (hs : (B.M i).Valid s) {z j} (hj : j ≤ B.len i z)
    {x} (hx : x ∈ ball (B.o i) (B.wide i)) :
    readout (B.g i) ((B.piece i z s).loc j) x =
      B.sample i z s j (B.value i s) x :=
  (g.standard s).sample_readout g hs hj hx

private theorem piece_on {s} (hs : (B.M i).Valid s) (z) :
    (B.piece i z s).On (B.track i) id (B.o i) (B.wide i) (B.b i 30070)
      (P i (-B.k.hi 28000)) := by
  have h := g.standard s
  have hc : Controlled (B.g i) (B.adapter i z (B.value i s)) id
      (B.o i) (B.wide i) (B.b i 30080) :=
    ⟨h.adapter_reg g z, h.wire_bound g z⟩
  exact (Trail.On.right (h.on g hs z) hc).mono (by spend g) le_rfl

/-- Tick on a slightly enlarged radius. -/
theorem trail_on {s} (hs : (B.M i).Valid s) :
    (B.trail i s).On (B.track i) id (B.o i) (B.wide i) (P i B.k.tiny)
      (P i (-B.k.hi 28000)) :=
  ((g.piece_on hs (some false)).append
    ((g.piece_on hs none).append (g.piece_on hs (some true)) (g.middle_end hs))
    (g.pre_end' hs)).mono (by spend g) le_rfl

theorem start_frame {s} (hs : (B.M i).Valid s) :
    Frame B.l B.k i.1 (B.a i) true (B.start i s) := by
  rw [← g.trail_start hs]
  have h := (g.trail_on hs).shrink g.wide_gt.le
  exact ⟨h.start, _, (h.step 0 (by rw [g.trail_len hs]; exact Nat.zero_lt_of_lt g.long_lt)).reaches⟩

end Here

/-! ### Wider trial for interpolation and long-slot precision -/

abbrev boxes (x) := box (D := D) B.k (scaleL i.1) (B.a i) x

theorem boxes_zero : B.boxes i 0 = B.o i := by
  rw [boxes, box, smul_zero, add_zero]

namespace Here

variable {B i} (g : B.Here i)
include g

theorem boxTrial :
    B.Trial i (fun y : ℝ × Loc D.d => B.boxes i y.2) Prod.fst 0 (B.maxPacket i) B.maxExp := by
  let T := ℝ × Loc D.d
  have hid : ABound (B.maxPacket i) (fun y : T => y) 0 (B.maxPacket i) :=
    ABound.sub_center.congr fun _ _ => (sub_zero _).symm
  refine ⟨by cost, le_rfl, ?_, hid.fst⟩
  refine (((ABound.const (B.X i (-0.95675))).smul hid.snd).mono ?_).congr
    (fun y _ => add_sub_cancel_left (B.o i) _)
  spend g

theorem sample_variation {s} (hs : (B.M i).Valid s) {z j} (hj : j ≤ B.len i z) :
    ABound 2 (fun y : ℝ × Loc D.d =>
      B.sample i z s j y.1 (B.boxes i y.2) - B.sample i z s j 0 (B.o i)) 0
      (B.X i (-0.0007)) := by
  have ha := g.boxTrial.sample_bound g hs hj
  rw [← B.boxes_zero i]
  exact (ha.variation (by spend g)).mono (by spend g)

/-! ### The long readout -/

private theorem long_sample_zero {s} (hs : (B.M i).Valid s) :
    B.sample i none s (B.index i) 0 (B.o i) = B.middleRead i 0 := by
  have hj : B.index i ≤ B.len i none := g.index_lt.le
  have h := g.boxTrial.sample_readout g hs hj (mem_ball_self (by positivity))
  simp only [Prod.fst_zero, Prod.snd_zero, boxes_zero] at h
  exact h.symm

private theorem matched :
    (B.a i, B.matched i) ∈ B.l.longDom i.1 ∧
    dist (B.matched i)
      (((B.reset i).trail.loc (B.index i)).f (B.o i)) ≤ P i (-B.k.syn) := by
  have hf := g.trace.full rfl
  rw [Kit.matched, dite_eq_left hf]
  exact hf.match_near.choose_spec

theorem long_mem :
    (B.a i, (B.book i).longRead.1) ∈ B.l.longDom i.1 :=
  g.matched.1

private theorem long_center :
    dist (B.middleRead i 0) (B.book i).longRead ≤ P i (-B.k.syn) := by
  have he : (B.enter i 0).eval (B.o i) = B.o i := by
    rw [(g.enter_reads 0 (B.o i) g.inner_a).eval, send_zero]
  rw [Prod.dist_eq]
  dsimp only [book]
  rw [dist_self]
  apply max_le _ (by positivity)
  change dist (((B.reset i).trail.loc (B.index i) * B.enter i 0).f (B.o i)) _ ≤ _
  rw [f_mul, he, dist_comm]
  exact g.matched.2

private theorem long_close {s} (hs : (B.M i).Valid s) :
    dist (readout (B.g i) ((B.trail i s).loc (B.book i).long) (B.o i)) (B.book i).longRead ≤
      B.X i (-0.0005) := by
  have hj : B.index i ≤ B.len i none := g.index_lt.le
  have h := (g.sample_variation hs hj).bound (B.value i s, 0)
    (mem_ball_zero_iff.mpr (by
      rw [Prod.norm_def]
      exact max_lt ((g.value s).trans_lt one_lt_two) (by simp)))
  simp only [boxes_zero, g.long_sample_zero hs] at h
  rw [g.loc hs g.cut_long, g.piece_readout hs hj (mem_ball_self (by positivity))]
  refine ((dist_triangle ..).trans (add_le_add ((dist_eq_norm ..).trans_le h)
    g.long_center)).trans ?_
  spend g

/-- All nominal path properties for a single tick. -/
theorem one {s} (hs : (B.M i).Valid s) :
    One (B.book i) B.k (scaleL i.1) (B.track i) (B.a i) (B.h i) (Lab.special B.E)
      (B.trail i s) (B.value i s) (command B.l B.k i.1 ((B.M i).emit s)) (B.start i s)
      (B.arrival i ((B.M i).step s)) where
  length := g.trail_len hs
  on := (g.trail_on hs).shrink g.wide_gt.le
  start := g.trail_start hs
  stop := g.trail_stop hs
  long_tag := g.long_tag hs
  long_close := g.long_close hs

end Here
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit
