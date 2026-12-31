module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Act
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic

/-!
# Playing the score

We compute the measured ray at a solution: this is where we use the
logarithmic fee equations. The cycle closes up in full phase space. A
path reaches both ends with exactly the frequency bid there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix
open Act

theorem interior_corner {s : Score} {t : Tick} (h : s.Leg t) (g : s.Leg t.succ) :
    s.Corner t.succ := by
  obtain ⟨(_|⟨w, z⟩), i⟩ := t
  · exact h
  rw [s.leg_path] at h
  rw [Tick.succ_mk, s.leg_path] at g
  unfold Score.left Score.right at h g
  rw [Tick.succ_mk, s.corner_path]
  split_ifs at h g <;> exact ⟨h.1, by omega⟩

namespace Show

variable (a : Show)

open Classical in
/-- Full state at a post, with frequency in the incoming cut at corners. -/
def beat (t : Tick) (f : ℝ) : Phase :=
  if ¬ a.s.Corner t ∧ a.s.Leg t then
    loud (a.hi t) (a.X.departure a.reply t) (f / a.X.bend t)
  else loud (a.lo t) (a.X.arrival a.reply t) f

variable {a}
variable {t : Tick} {w : Cord} {j : Node} {x : Socket} {i m n : ℤ}

namespace Done

variable (h : a.Done)
include h

theorem safe (ht : a.s.Leg t) : a.Stock t (a.X.chord t) :=
  h.stock ht (h.chord_box t).le

theorem fits' (ht : a.s.Leg t) : a.X.Fits a.s.b⁻¹ t (a.X.chord t) :=
  (h.fits (h.solved.offsets ht)).mono h.window.le

theorem bend (t : Tick) : 0 < a.X.bend t :=
  h.jump_pos ((h.note_small t).trans h.R_small).le

omit h in
theorem arrival (ht : a.s.Corner t) (f : ℝ) :
    a.beat t f = loud (a.lo t) (a.X.arrival a.reply t) f :=
  ite_eq_right fun hn => hn.1 ht

theorem departure (ht : a.s.Corner t) (f : ℝ) :
    a.beat t f = loud (a.hi t) (a.X.departure a.reply t) (f / a.X.bend t) := by
  have he := (h.transition ht).ofChart (h.solved.join ht)
  rw [h.solved.arrival ht] at he
  rw [arrival ht, loud, loud, he, ← rescale_mul]
  change _ = rescale (_ * a.X.bend t) _
  rw [div_mul_cancel₀ _ (h.bend t).ne']

omit h in
theorem landing (ht : a.s.Leg t) (f : ℝ) :
    a.beat t.succ f = rescale f (a.finish t (a.X.chord t)) := by
  rw [beat, ite_eq_right (fun h => h.1 (interior_corner ht h.2)),
      Act.lo, ht.incoming, a.X.arrival_leg ht]
  rfl

theorem takeoff (ht : a.s.Leg t) (f : ℝ) :
    a.beat t f = rescale (f / a.X.bend t) (a.p.start t (a.X.chord t)) := by
  classical
  have he : a.beat t f = loud (a.hi t) (a.X.departure a.reply t) (f / a.X.bend t) :=
    if hc : a.s.Corner t then h.departure hc f else ite_eq_left ⟨hc, ht⟩
  rw [he, Act.hi, ht.outgoing, a.X.departure_leg ht]
  rfl

theorem play (ht : a.s.Leg t) {f : ℝ} (hf : 0 < f) :
    a.Arc (a.p.stamp t) (a.beat t f)
      (a.p.stamp t.succ) (a.beat t.succ (f / Real.exp (a.X.fee t))) := by
  rw [h.takeoff ht, landing ht, h.clean.exp_fee ht, ← div_div]
  exact (h.safe ht).fly' (div_pos hf (h.bend _))

theorem tune_visit {s : ℝ} {e} (ht : a.s.Leg t) {f} (hf : 0 < f)
    (key : a.Reach s e (a.p.stamp t) (a.beat t f)) :
    a.Visit s e t (a.X.chord t) :=
  key.change (by rw [h.takeoff ht, normed_rescale (div_pos hf (h.bend t))])

theorem row {r : Row} (hle : m ≤ n) (hm : a.s.Leg ⟨r,m⟩)
    (hl : ∀ i ∈ Ico m n, a.s.Leg ⟨r,i⟩) {f : ℝ} (hf : 0 < f) :
    a.Arc (a.p.stamp ⟨r,m⟩) (a.beat ⟨r,m⟩ f) (a.p.stamp ⟨r,n⟩)
      (a.beat ⟨r,n⟩ (f / Real.exp (a.X.fare r m n))) := by
  induction n, hle using Int.leInduction with
  | base =>
    rw [Strings.fare_self, Real.exp_zero, div_one]
    exact (h.play hm hf).trans (h.play hm hf).symm
  | succ i hi ih =>
    rw [Strings.fare_succ _ _ hi, Real.exp_add, ← div_div]
    have hii : i < i+1 := by omega
    exact (ih (fun j hj => hl j ⟨hj.1, hj.2.trans hii⟩)).trans
      (h.play (hl _ ⟨hi, hii⟩) (div_pos hf (Real.exp_pos _)))

end Done

/-! ## The cycle -/

def bridge (a : Show) (j : Node) : Phase :=
  normed (a.p.start (cy j 0) (a.X.chord (cy j 0)))

theorem normed_bridge (a : Show) (j : Node) : normed (a.bridge j) = a.bridge j :=
  normed_normed _

namespace Ready
variable (h : a.Ready)
include h

theorem mid {u} (ht : a.s.Leg t) (hm : a.p.Mid a.s t u) :
    u ∈ Ioo (a.p.stamp t) (a.p.stamp t.succ) := by
  have hl := h.player.lt ht
  have he := mul_lt_mul_of_pos_right h.cavity (sub_pos.mpr hl)
  rw [Drum.Mid, Drum.duration, abs_le] at hm
  constructor <;> linarith only [he, hl, hm.1, hm.2]

theorem stamp_shift (ht : a.s.Post t) (d : ℤ) :
    a.p.stamp (a.s.shift d t) = a.p.stamp t + d * a.s.P := by
  rw [Drum.stamp, Drum.z, h.player.echo_v ht]
  rfl

theorem start_shift (ht : a.s.Leg t) (d : ℤ) :
    a.p.start (a.s.shift d t) = a.p.start t := by
  unfold Player.start; rw [h.player.echo_cut ht, h.player.echo_E ht]

omit h in
theorem seam_shift (a : Show) (j : Node) (d : ℤ) :
    cy j (d * a.s.N) = a.s.shift d (cy j 0) := by
  rw [cy, cy, Score.shift_mk, zero_add, Row.shift]

theorem seam_stamp (hj : j ∈ a.s.c.nodes) (d : ℤ) :
    a.p.stamp (cy j (d * a.s.N)) = d * a.s.P := by
  rw [seam_shift, h.stamp_shift (show a.s.Post (cy j 0) from hj), cy, h.player.zero hj,
      zero_add]

theorem stamp_cy_mono (hj : j ∈ a.s.c.nodes) : StrictMono (fun i => a.p.stamp (cy j i)) :=
  strictMono_int_of_lt_succ (fun i => h.player.lt (show a.s.Leg (cy j i) from hj))

end Ready

namespace Done
variable (h : a.Done)
include h

theorem beat_shift (ht : a.s.Leg t) (d : ℤ) (f : ℝ) :
    a.beat (a.s.shift d t) f = a.beat t f := by
  rw [h.takeoff ((a.s.leg_shift ..).mpr ht), h.takeoff ht, h.start_shift ht]
  rw [h.good.bend_shift d ht.start, h.good.chord_shift d ht]

theorem loop (hj : j ∈ a.s.c.nodes) : a.Arc 0 (a.bridge j) a.s.P (a.bridge j) := by
  have hl : a.s.Leg (cy j 0) := hj
  have hr := h.row h.score.N_pos.le hl (fun _ _ => hj) (h.bend (cy j 0))
  have he : a.X.fare (.cy j) 0 a.s.N = 0 := (h.cycles hj).total
  have he' : (⟨.cy j, a.s.N⟩ : Tick) = a.s.shift 1 (cy j 0) := by
    simpa only [one_mul] using Ready.seam_shift a j 1
  rw [he, Real.exp_zero, div_one, he', h.beat_shift hl, h.stamp_shift hl.start] at hr
  change a.Arc (a.p.stamp (cy j 0)) (a.beat (cy j 0) _) _ _ at hr
  have hz : a.p.stamp (cy j 0) = 0 := h.player.zero hj
  rw [hz, zero_add, Int.cast_one, one_mul, h.takeoff hl, div_self (h.bend _).ne', rescale_one] at hr
  obtain ⟨_, hp, he⟩ := exists_rescale (a.p.start (cy j 0) (a.X.chord (cy j 0)))
  rw [bridge, he]
  exact hr.scale hp

theorem cy_reach (hj : j ∈ a.s.c.nodes) (m n : ℤ) :
    a.Visit (a.p.stamp (cy j m)) (a.p.start (cy j m) (a.X.chord (cy j m)))
      (cy j n) (a.X.chord (cy j n)) := by
  wlog hm : m ≤ n generalizing m n
  · exact (this n m (le_of_not_ge hm)).symm
  have hl : a.s.Leg (cy j m) := hj
  have hr := h.row hm hl (fun _ _ => hj) zero_lt_one
  have hy := h.tune_visit (show a.s.Leg (cy j n) from hj)
    (div_pos zero_lt_one (Real.exp_pos _)) hr.reach
  exact hy.change' (by rw [h.takeoff hl, normed_rescale (div_pos zero_lt_one (h.bend _))])

theorem cy_visit (hj : j ∈ a.s.c.nodes) (n : ℤ) :
    a.Visit 0 (a.bridge j) (cy j n) (a.X.chord (cy j n)) := by
  rw [show (0 : ℝ) = a.p.stamp (cy j 0) from (h.player.zero hj).symm]
  exact (h.cy_reach hj 0 n).change' (normed_bridge ..).symm

end Done

/-! ## The path and its seats -/

def path (w : Cord) (i : ℤ) : Tick := ⟨.path w 0, i⟩

variable (a)

/-- Distinguished leg of the path: the observation time lies in its span. -/
def chair : Cord → Tick
  | .arm b => a.s.armLeg b 0
  | .link l => path (.link l) (a.index l)

def fee (w : Cord) (i : ℤ) : ℝ :=
  a.unit * a.offer .unstable w / Real.exp (a.X.fare (.path w 0) (a.s.left w 0) i)

def level (w : Cord) (i : ℤ) : Phase := a.beat (path w i) (a.fee w i)

/-- The cut touching the cycle at a socket. -/
def pier (x : Socket) : Cut :=
  a.p.cut (a.s.neck x 0) (if x.side = .stable then .future else .past)

def dock (x : Socket) : Pos → Hb.Phase :=
  (a.Y (x.bridge a.s.c)).dock a.X (x.bridge a.s.c) x.side (a.s.neckIndex x 0)

def bidState (x : Socket) (p : Pos) : Phase :=
  loud (a.pier x) (a.dock x p) (a.unit * a.bid x)

def tide (x : Socket) : ℝ := a.p.stamp (a.s.aperture x 0)

/-- A socket state transported to observation time. -/
def escort (x : Socket) (p : Pos) : Phase :=
  ray a.g (a.tide x) (a.bidState x p) (a.time x.cord)

def primary : Cord → Socket
  | .arm b => .arm b
  | .link l => .link l .unstable

def cord (w : Cord) : Phase :=
  a.escort (primary w) (a.X.pick (primary w))

theorem chair_path (w : Cord) : path w (a.chair w).i = a.chair w := by
  rcases w with (_|_) | _ <;> rfl

variable {a} {b : Arm}

theorem primary_cord (w : Cord) : (primary w).cord = w := by
  rcases w with (_|_) | _ <;> rfl

theorem primary_mem (hw : w ∈ a.s.c.cords) : primary w ∈ a.s.c.sockets :=
  a.s.c.mem_sockets.mpr (by rw [primary_cord]; exact hw)

theorem left_gate (a : Show) (g : Gate) :
    path (.arm (.away g)) (a.s.left (.arm (.away g)) 0) = a.s.gate (.away g) 0 := rfl

theorem right_gate (a : Show) (u : Terminal) :
    path (.arm (.into u)) (a.s.right (.arm (.into u)) 0) = a.s.gate (.into u) 0 := by
  simp [path, Score.right, Score.gate_into, a.s.terminal_into, Tick.succ_mk]

theorem fee_left (a : Show) (w : Cord) :
    a.fee w (a.s.left w 0) = a.unit * a.offer .unstable w := by
  rw [fee, Strings.fare_self, Real.exp_zero, div_one]

namespace Ready

variable (h : a.Ready)
include h

theorem width (w : Cord) : a.s.left w 0 < a.s.right w 0 :=
  (a.s.left_le_lo ..).trans_lt ((h.score.lo_lt_hi ..).trans_le (a.s.hi_le_right ..))

theorem chair_leg (hw : w ∈ a.s.c.cords) : a.s.Leg (a.chair w) := by
  cases w with
  | arm => exact h.score.armLeg_leg (a.s.c.arm_mem_cords.mp hw) _
  | link => exact (h.card.seats _ (a.s.c.link_mem_cords.mp hw)).1.leg

theorem chair_time (hw : w ∈ a.s.c.cords) : a.time w ∈ a.span (a.chair w) := by
  cases w with
  | arm b =>
    have he := (h.player.lt (h.chair_leg hw)).le
    cases b
    · exact ⟨he, le_rfl⟩
    · exact ⟨le_rfl, he⟩
  | link =>
    exact Ioo_subset_Icc_self (h.mid (h.chair_leg hw)
      (h.card.seats _ (a.s.c.link_mem_cords.mp hw)).2)

theorem chair_post (hw : w ∈ a.s.c.cords) : a.s.Post (path w (a.chair w).i) := by
  rw [chair_path]; exact (h.chair_leg hw).start

theorem pier_global (hx : x ∈ a.s.c.sockets) : (a.pier x).Global :=
  h.player.charts (h.score.neck_leg hx _) _

theorem fee_pos [Lasso.API] (hw : w ∈ a.s.c.cords) (i) : 0 < a.fee w i :=
  div_pos (mul_pos h.unit_pos (h.offer hw _).1) (Real.exp_pos _)

end Ready

namespace Done

variable (h : a.Done)
include h

theorem ask (hb : b ∈ a.s.c.arms) :
    loud (a.p.cut (a.s.armLeg b 0) b.gateSide) (a.net b) (a.unit * a.rate b) = a.ask b := by
  have hl := h.score.armLeg_leg hb 0
  have eq : a.unit * a.rate b = a.pitch b :=
    mul_div_cancel₀ (a.pitch b) h.unit_pos.ne'
  rw [eq, h.net_eq hb (h.solved.offsets hl) (h.solved.turn hb)]
  exact sound ⟨(h.player.charts hl _).here _, h.pitch_pos hb⟩

variable [Lasso.API]

theorem fee_right (hw : w ∈ a.s.c.cords) :
    a.fee w (a.s.right w 0) / a.X.bend (path w (a.s.right w 0)) =
      a.unit * a.offer .stable w := by
  apply Real.log_injOn_pos (div_pos (h.fee_pos hw _) (h.bend _))
    (mul_pos h.unit_pos (h.offer hw _).1)
  rw [Real.log_div (h.fee_pos hw _).ne' (h.bend _).ne', fee,
    Real.log_div (mul_pos h.unit_pos (h.offer hw _).1).ne' (Real.exp_pos _).ne',
    Real.log_mul h.unit_pos.ne' (h.offer hw _).1.ne', Real.log_exp,
    Real.log_mul h.unit_pos.ne' (h.offer hw _).1.ne']
  have ht := h.solved.total hw
  change a.X.fare (.path w 0) (a.s.left w 0) (a.s.right w 0) +
      Real.log (a.X.bend (path w (a.s.right w 0))) +
      (Real.log (a.offer .stable w) - Real.log (a.offer .unstable w)) = 0 at ht
  linarith only [ht]

theorem level_gate (hb : b ∈ a.s.c.arms) : a.level (.arm b) (a.s.gate b 0).i = a.ask b := by
  have hl := h.score.armLeg_leg hb 0
  have hg := h.good.bend_gate (a.s.not_corner_gate b 0)
  have ei (w : Cord) (i : ℤ) : (path w i).i = i := rfl
  unfold level
  cases b with
  | away g =>
    rw [Score.armLeg_away] at hl
    rw [← left_gate, ei, fee_left, left_gate, h.takeoff hl, hg, div_one]
    exact h.ask hb
  | into u =>
    have hf := h.fee_right (a.s.c.arm_mem_cords.mpr hb)
    rw [right_gate, hg, div_one] at hf
    rw [← right_gate, ei, hf, right_gate, ← Score.succ_armLeg_into, landing hl]
    exact h.ask hb

theorem level_socket (hx : x ∈ a.s.c.sockets) :
    a.level x.cord (a.s.switch x 0) = a.bidState x (a.X.pick x) := by
  change a.beat (a.s.aperture x 0) (a.fee x.cord (a.s.switch x 0)) =
    loud (a.pier x) (a.reply.socket x) (a.unit * a.bid x)
  have ht := h.score.aperture_corner hx 0
  rw [← offer_bid, pier]
  cases hs : x.side with
  | stable =>
    have hf := h.fee_right (a.s.c.mem_sockets.mp hx)
    rw [a.s.right_stable hs] at hf
    change _ / a.X.bend (a.s.aperture x 0) = _ at hf
    rw [h.departure ht, hf, h.good.departure_aperture, ite_eq_left hs, hi,
        h.score.outgoing_neck hs, ite_eq_left rfl]
  | unstable =>
    rw [← a.s.left_unstable hs, fee_left, arrival ht, h.good.arrival_aperture, ite_eq_left hs,
        lo, h.score.incoming_neck hs, ite_eq_right (by decide)]

private theorem arc_left (hi : a.s.Post (path w i)) :
    a.Arc (a.p.stamp (path w (a.s.left w 0))) (a.level w (a.s.left w 0))
      (a.p.stamp (path w i)) (a.level w i) := by
  obtain ⟨hw, hlo, hhi⟩ := a.s.post_path.mp hi
  unfold level
  rw [fee_left]
  exact h.row hlo (show a.s.Leg (path w (a.s.left w 0)) from ⟨hw, le_rfl, h.width w⟩)
    (fun _ hj => ⟨hw, hj.1, hj.2.trans_le hhi⟩) (mul_pos h.unit_pos (h.offer hw _).1)

theorem arc_levels (hm : a.s.Post (path w m)) (hn : a.s.Post (path w n)) :
    a.Arc (a.p.stamp (path w m)) (a.level w m)
      (a.p.stamp (path w n)) (a.level w n) :=
  (h.arc_left hm).symm.trans (h.arc_left hn)

/-- There is a common phase at the observation time reached by all levels. -/
private theorem common (hw : w ∈ a.s.c.cords) :
    ∃ d, ∀ i, a.s.Post (path w i) →
      a.Arc (a.p.stamp (path w i)) (a.level w i) (a.time w) d := by
  have ht := h.chair_leg hw
  have hr : Through a.g Player.inner (a.p.stamp (path w (a.chair w).i))
      (a.level w (a.chair w).i) (a.time w) := by
    rw [level, chair_path]
    exact (h.play ht (h.fee_pos hw _)).through.sub (Icc_subset_uIcc (h.chair_time hw))
  exact ⟨_, fun _ hi => (h.arc_levels hi (h.chair_post hw)).trans (arc hr)⟩

theorem cord_arc (hi : a.s.Post (path w i)) :
    a.Arc (a.p.stamp (path w i)) (a.level w i) (a.time w) (a.cord w) := by
  have hw := (a.s.post_path.mp hi).1
  obtain ⟨d, hd⟩ := h.common hw
  have hm := primary_mem hw
  have he : a.cord w = d := by
    rw [cord, escort, ← h.level_socket hm]
    rw [← primary_cord w] at hd
    exact (hd (a.s.switch (primary w) 0) (h.score.aperture_corner hm 0).post).wave
  rw [he]; exact hd i hi

theorem gate (hb : b ∈ a.s.c.arms) : a.cord (.arm b) = a.ask b := by
  have he : path (.arm b) (a.s.gate b 0).i = a.s.gate b 0 := by cases b <;> rfl
  have hr := h.cord_arc (he.symm ▸ h.score.gate_post hb 0)
  rw [he, h.level_gate hb] at hr
  exact hr.wave.symm.trans (ray_self ..)

theorem embark (hx : x ∈ a.s.c.sockets) :
    a.Arc (a.tide x) (a.bidState x (a.X.pick x)) (a.time x.cord) (a.cord x.cord) := by
  rw [← h.level_socket hx]
  exact h.cord_arc (h.score.aperture_corner hx 0).post

theorem escort (hx : x ∈ a.s.c.sockets) : a.escort x (a.X.pick x) = a.cord x.cord :=
  (h.embark hx).wave

theorem visit (hi : a.s.Leg (path w i)) :
    a.Visit (a.time w) (a.cord w) (path w i) (a.X.chord (path w i)) :=
  h.tune_visit hi (h.fee_pos (a.s.leg_path.mp hi).1 i) (h.cord_arc hi.start).symm.reach

theorem chair_visit (hw : w ∈ a.s.c.cords) :
    a.Visit (a.time w) (a.cord w) (a.chair w) (a.X.chord (a.chair w)) := by
  rw [← chair_path]
  exact h.visit (by rw [chair_path]; exact h.chair_leg hw)

end Done

namespace Ready
variable (h : a.Ready) {p : Pos}
include h

theorem stock_edge (hx : x ∈ a.s.c.sockets) (hp : p ∈ a.X.patch) :
    a.Stock (a.s.neck x 0) (a.edge x p) :=
  h.stock (h.score.neck_leg hx _) (h.edge_box hx hp).le

omit h in
theorem dock (x : Socket) (p) :
    a.dock x p = a.X.port x.side (a.s.neck x 0) (a.edge x p) := rfl

theorem bid_visit [Lasso.API] (hx : x ∈ a.s.c.sockets) (hp : p ∈ a.X.patch) :
    a.Visit (a.tide x) (a.bidState x p) (a.s.neck x 0) (a.edge x p) := by
  have k := h.stock_edge hx hp
  have ht := h.score.aperture_corner hx 0
  rw [tide, bidState, dock, pier, loud]
  have hv := mul_pos h.unit_pos (h.bid_pos hx)
  cases hs : x.side with
  | stable =>
    rw [ite_eq_left rfl, ← h.hi_stamp ht, h.score.outgoing_neck hs]
    exact k.visit.change' (normed_rescale hv _).symm
  | unstable =>
    rw [ite_eq_right (by decide), ← h.lo_stamp ht, h.score.incoming_neck hs]
    exact k.reach.symm.change' (normed_rescale hv _).symm

theorem transverse (hx : x ∈ a.s.c.sockets) (hp : p ∈ a.X.patch) :
    (a.dock x p).1.2 = p.2 := by
  rw [dock, Strings.port_x]; exact (h.edge_bounds hx hp).outer_eq

theorem cd_dock (hx : x ∈ a.s.c.sockets) (hp : p ∈ a.X.patch) :
    ContDiffAt ℝ 1 (a.dock x) p := by
  have hd : ContDiffAt ℝ 1 (a.edge x) p := (h.edge_bounds hx hp).cd
  have hs := (h.stock_edge hx hp).sim
  rw [funext (dock x)]
  cases x.side
  · exact hs.cd_launch.comp p hd
  · exact hs.cd_land.comp p hd

theorem cd_bidState (hx : x ∈ a.s.c.sockets) (hp : p ∈ a.X.patch) :
    ContDiffAt ℝ 1 (a.bidState x) p :=
  (rescaleL (a.unit * a.bid x)).contDiff.comp_contDiffAt p
    (((h.pier_global hx).there _).cd_ofChart.comp _ (h.cd_dock hx hp))

end Ready

namespace Done

variable [Lasso.API] (h : a.Done)
include h

omit [Lasso.API] in
theorem pick_mem (x : Socket) : a.X.pick x ∈ a.X.patch :=
  mem_of_mem_nhds (h.good.pick_mem x)

theorem cd_escort (hx : x ∈ a.s.c.sockets) :
    ContDiffAt ℝ 1 (a.escort x) (a.X.pick x) :=
  (cd_phase (h.embark hx).lives.cd1).comp _ (h.cd_bidState hx (h.pick_mem x))

theorem eventually_escort (hx : x ∈ a.s.c.sockets) :
    ∀ᶠ p in 𝓝 (a.X.pick x), a.Visit (a.time x.cord) (a.escort x p)
      (a.s.neck x 0) (a.edge x p) := by
  filter_upwards [(h.cd_bidState hx (h.pick_mem x)).continuousAt.eventually
    (h.embark hx).lives.eventually_phase, h.good.pick_mem x] with p l hp
  exact (reach l).symm.trans (h.bid_visit hx hp)

theorem socket_visit (hx : x ∈ a.s.c.sockets) :
    a.Visit (a.time x.cord) (a.cord x.cord) (a.s.neck x 0) (a.edge x (a.X.pick x)) := by
  rw [← h.escort hx]
  exact (h.eventually_escort hx).self_of_nhds

end Done

/-! ## Dependence on families -/

namespace Tends
variable {ι : Type} {l : Filter ι} {F : ι → Show} (h : Show.Tends l F a)
include h

theorem ray {s u e} (k : Through a.g Player.inner s e u) :
    TendsCAt 11 l (fun i => inputs (ray (F i).g)) (inputs (ray a.g)) (s,e,u) := by
  refine (k.lives.tends (by decide) (by decide)
    (fun _ ht => h.metric _ (inner_arena (k.mem _ ht))) ?_).1
  intro t ht
  have op : IsOpen Player.arena :=
    isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  filter_upwards [tendsto_fst.eventually h.eventually_ready,
    tendsto_snd.eventually (op.mem_nhds (inner_arena (k.mem _ ht)))] with p hr hp
  exact hr.1.player.safe _ hp

theorem ofChart (ht : a.s.Leg t) (g) (p) :
    TendsCAt 5 l (fun i => ((F i).p.cut t g).ofChart) (a.p.cut t g).ofChart p :=
  tends_ofChart ((h.ready.player.charts ht g).there _) (h.coord ht _) (h.space ht _)

theorem start {q} (k : a.Stock t q) :
    TendsCAt 5 l (fun i => (F i).p.start t) (a.p.start t) q :=
  (tends_launch (h.E k.leg k.box) k.pos.ne' (by decide)).andThen (h.ofChart k.leg _ _)

theorem bridge (hj : j ∈ a.s.c.nodes) :
    Tendsto (fun i => (F i).bridge j) l (𝓝 (a.bridge j)) :=
  let k := h.ready.stock (show a.s.Leg (cy j 0) from hj) (h.ready.chord_box _).le
  (diff_normed k.valid.ne).continuousAt.tendsto.comp
    ((h.start k).tendsto_apply (h.strings.chord k.leg))

theorem bid_pick [Lasso.API] (hx : x ∈ a.s.c.sockets) :
    Tendsto (fun i => (F i).bidState x ((F i).X.pick x)) l
      (𝓝 (a.bidState x (a.X.pick x))) := by
  have he : Tendsto (fun i => ((F i).pier x).ofChart ((F i).socket x)) l
      (𝓝 ((a.pier x).ofChart (a.socket x))) := by
    simp only [pier, h.s]
    exact (h.ofChart (h.ready.score.neck_leg hx 0) _ _).tendsto_apply (h.socket hx)
  exact he.fst_nhds.prodMk_nhds ((h.unit.mul (h.bid hx)).smul he.snd_nhds)

theorem tide (hx : x ∈ a.s.c.sockets) :
    Tendsto (fun i => (F i).tide x) l (𝓝 (a.tide x)) := by
  simp only [Show.tide, h.s]
  exact h.stamp (h.ready.score.aperture_corner hx 0).post

omit h in
private theorem ray_tendsto {yi : ι → ℝ → Phase → ℝ → Phase} {y : ℝ → Phase → ℝ → Phase}
    {n s e u} (hy : TendsCAt n l (fun i => inputs (yi i)) (inputs y) (s,e,u))
    {si ui : ι → ℝ} {ei : ι → Phase}
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (hu : Tendsto ui l (𝓝 u)) :
    Tendsto (fun i => yi i (si i) (ei i) (ui i)) l (𝓝 (y s e u)) :=
  hy.tendsto_apply (hs.prodMk_nhds (he.prodMk_nhds hu))

theorem cord [Lasso.API] (hd : a.Done) (hw : w ∈ a.s.c.cords) :
    Tendsto (fun i => (F i).cord w) l (𝓝 (a.cord w)) := by
  have hx := primary_mem hw
  exact ray_tendsto (h.ray (hd.embark hx).through) (h.tide hx) (h.bid_pick hx)
    (h.time (a.s.c.mem_sockets.mp hx))

end Tends
end Show

/-!
## Itinerary control

A ray which stays in the controlled set of cycle legs gives a chain
of matched scalar data. We convert all the itinerary conclusions of
the recurrence back into ray statements.
-/

open Trap

namespace Show

variable {a : Show} {j : Node} {u : ℝ} {e : Phase} {t : Tick}

namespace Done
variable (h : a.Done) (hj : j ∈ a.s.c.nodes)
include h hj

theorem safe_cy (i : ℤ) : a.Stock (cy j i) (a.X.chord (cy j i)) := h.safe hj

theorem closed : ClosedRay a.s.P a.g (a.bridge j) :=
  ⟨⟨rad_normed (h.safe_cy hj 0).valid.ne, (h.loop hj).lives, (h.loop hj).wave⟩,
    h.tune.P_pos, fun x => congrFun h.player.echo x⟩

end Done

def ReadsLeg (a : Show) (u : ℝ) (e : Phase) (t : Tick) (q : Ends) : Prop :=
  a.X.Fits a.s.box t q ∧ a.Visit u e t q

theorem touch_read (ht : Touch a.p a.g a.s.box u e t) : ∃ q, a.ReadsLeg u e t q :=
  let ⟨hl,q,hq,hv,he⟩ := ht; ⟨q, ⟨hq,hv⟩, hl, he⟩

def Samples (a : Show) (j : Node) (u : ℝ) (e : Phase) (I : Set ℤ) (q : ℤ → Ends) : Prop :=
  ∀ i ∈ I, a.ReadsLeg u e (cy j i) (q i)

variable {i : ℤ} {q : ℤ → Ends} {I : Set ℤ}

theorem samples (hr : running a.s a.p a.g j u e I) : ∃ q, a.Samples j u e I q := by
  choose! q hq using fun i hi => touch_read (a := a) (hr i hi)
  exact ⟨q, hq⟩

namespace Done
variable (h : a.Done) (hj : j ∈ a.s.c.nodes)
include h hj

theorem chain (hv : a.Samples j u e I q) : a.X.Chain a.s.box j I q := by
  refine ⟨fun hi => (hv _ hi).1, ?_⟩
  intro i hi hi'
  have he : a.s.incoming (cy j (i+1)) = cy j i :=
    (show a.s.Leg (cy j i) from hj).incoming
  exact h.stitch (show a.s.Corner (cy j (i+1)) from hj) (hv _ hi).1.1
    (he.symm ▸ (hv _ hi).2) (hv _ hi').2

theorem sample_full (hv : a.Samples j u e univ q) :
    normed e = pRay a.g 0 (a.bridge j) u := by
  have hz := (hv 0 trivial).2
  rw [(h.verdict hj).full (h.chain hj hv)] at hz
  exact ((h.cy_visit hj 0).trans hz.symm).wave.symm

omit hj in
private theorem lip {k l : Tick} {p q : Ends} {x : Socket} (hx : x ∈ a.s.c.sockets) (z : ℤ)
    (ht : t = a.s.aperture x z)
    (hk : a.s.incoming t = k) (hl : a.s.outgoing t = l)
    (hv : a.ReadsLeg u e k p) (hw : a.ReadsLeg u e l q) :
    (x.side = .unstable → a.X.Lip .unstable k p) ∧
      (x.side = .stable → a.X.Lip .stable l q) := by
  subst k l
  have hc : a.s.Corner t := ht.symm ▸ h.score.aperture_corner hx z
  exact h.ctrl.aperture_lip h.solved hx (h.near hx) z ht hv.1 hw.1
    (h.stitch hc hv.1.1 hv.2 hw.2)

omit hj in
theorem inlet (hv : a.Samples j u e I q) (hi : i ∈ I)
    (hi' : entry a.s a.p a.g j u e i) : a.X.Lip .stable (cy j i) (q i) := by
  obtain ⟨k,hk,hn,hp,hv'⟩ := hi'
  obtain ⟨p,hv'⟩ := touch_read (a := a) hv'
  rcases hk.finish.cases with hs | ⟨x,hx,z,ht⟩
  · have : k.succ.row.Cycle := by rw [← hs.fixed, hp]; trivial
    exact (hn this).elim
  have side := h.score.socket_side_incoming hk.leg ht
  have out : a.s.outgoing k.succ = cy j i := by
    change _ = (⟨.cy j, i⟩ : Tick)
    rw [← hp, ht, h.score.outgoing_aperture, h.score.place_aperture, ite_eq_left side]
  exact (h.lip hx z ht hk.leg.incoming out hv' (hv i hi)).2 side

omit hj in
theorem outlet (hv : a.Samples j u e I q) (hi : i ∈ I)
    (hi' : Trap.exit a.s a.p a.g j u e i) : a.X.Lip .unstable (cy j i) (q i) := by
  obtain ⟨l,hl,hn,hp,hv'⟩ := hi'
  obtain ⟨p,hv'⟩ := touch_read (a := a) hv'
  rcases hl.start.cases with hs | ⟨x,hx,z,rfl⟩
  · exact (hn (by rw [← hs.fixed, hp]; trivial)).elim
  have side := h.score.socket_side_outgoing hl.leg
  have inc : a.s.incoming (a.s.aperture x z) = cy j i := by
    rw [h.score.incoming_aperture, ite_eq_left side, ← h.score.place_aperture, hp,
      Tick.pred_mk, add_sub_cancel_right, cy]
  exact (h.lip hx z rfl inc hl.leg.outgoing (hv i hi) hv').1 side

/-! ## Convergence at the seam -/

theorem seam_sample (hv : a.Samples j u e I q) {n : ℤ} (hn : n * a.s.N ∈ I) :
    a.Reach u e (n * a.s.P) (a.p.start (cy j 0) (q (n * a.s.N))) := by
  have he := (hv _ hn).2
  unfold Visit at he
  rw [h.seam_stamp hj, Ready.seam_shift, h.start_shift
    (show a.s.Leg (cy j 0) from hj)] at he
  exact he

theorem seam_parse (hv : a.Samples j u e I q) {n : ℤ} (hn : n * a.s.N ∈ I) :
    a.parse (cy j 0) (pRay a.g u e (n * a.s.P)) = q (n * a.s.N) := by
  have k := h.stock (show a.s.Leg (cy j 0) from hj) (hv _ hn).1.1
  rw [(h.seam_sample hj hv hn).wave]
  exact k.parse_eq (normed_normed _).symm

omit hj in
private theorem tends_seam (s : End) :
    Tendsto (fun i => i * a.s.N) s.towards s.towards := by
  cases s
  · exact tendsto_id.atTop_mul_const' h.score.N_pos
  · exact tendsto_id.atBot_mul_const' h.score.N_pos

variable [EndAPI]

theorem sample_end (hv : a.Samples j u e I q)
    (s : End) (hI : I ∈ s.towards) (hs : a.X.Settles j s.towards q) :
    EndsAt a.g s (a.bridge j) u e := by
  have hg := (h.tends_seam s).eventually hI
  refine (h.closed hj).endsAt_seam.mpr
    ⟨hg.mono (fun _ hn => (h.seam_sample hj hv hn).lives), ?_⟩
  have k := h.safe_cy hj 0
  exact (((diff_normed k.valid.ne).continuousAt.tendsto.comp
    k.cd_start.continuousAt.tendsto).comp hs).congr'
      (hg.mono fun _ hn => (h.seam_sample hj hv hn).wave.symm)

theorem sample_peeled (hv : a.Samples j u e I q) (s : End) (hI : I ∈ s.towards)
    (he : EndsAt a.g s (a.bridge j) u e) (hs : a.X.Slow j s.towards q) :
    Peeled a.g s (a.bridge j) u e := by
  have hb := h.closed hj
  refine hb.peeled_seam.mpr ⟨he, fun hf => hs ?_⟩
  have en : normed (a.p.start (cy j 0) (a.X.chord (cy j 0))) = normed (a.bridge j) :=
    (normed_bridge ..).symm
  have k := h.safe_cy hj 0
  obtain ⟨K, U, hU, hLip⟩ := (k.cd_parse en).exists_lipschitzOnWith
  have hz := (hf.abs).const_mul (K : ℝ)
  rw [abs_zero, mul_zero] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [(he.seam hb).eventually hU, (h.tends_seam s).eventually hI]
    with n hn hn'
  change ‖(n : ℝ) * dist (q (n * a.s.N)) _‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg dist_nonneg,
    abs_of_nonneg dist_nonneg, mul_left_comm (K : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← h.seam_parse hj hv hn', ← k.parse_eq en]
  exact hLip.dist_le_mul _ hn _ (mem_of_mem_nhds hU)

theorem trap : Trap a.s a.p a.g j (a.bridge j) := by
  have H := h.verdict hj
  constructor
  · intro u e hr
    obtain ⟨q, hv⟩ := samples (a := a) hr
    exact h.sample_full hj hv
  · intro u e i hr
    obtain ⟨q, hv⟩ := samples (a := a) hr
    obtain ⟨hs, hf⟩ := H.future (h.chain hj hv)
    have he := h.sample_end hj hv .stable (Ici_mem_atTop _) hs
    exact ⟨he, fun hi => h.sample_peeled hj hv .stable (Ici_mem_atTop _) he
      (hf (h.inlet hv (le_refl i) hi))⟩
  · intro u e i hr
    obtain ⟨q, hv⟩ := samples (a := a) hr
    obtain ⟨hs, hf⟩ := H.past (h.chain hj hv)
    have he := h.sample_end hj hv .unstable (Iic_mem_atBot _) hs
    exact ⟨he, fun hi => h.sample_peeled hj hv .unstable (Iic_mem_atBot _) he
      (hf (h.outlet hv (le_refl i) hi))⟩
  · intro u e i k hik hr hi hk
    obtain ⟨q, hv⟩ := samples (a := a) hr
    exact H.block hik (h.chain hj hv)
      (h.inlet hv ⟨le_rfl,hik⟩ hi) (h.outlet hv ⟨hik,le_rfl⟩ hk)

end Done
end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
