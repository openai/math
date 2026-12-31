module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CJ.Frames
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticChains
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Interpreting routes (§CJ)

We interpret the route certificate as a trace of analytic frames,
with small step residuals for ideal gates (later combined with
the actual gate errors). Endpoints of all subtraces are matched
on a **common** small disk.

Finally we apply analytic shadowing to recover both endpoint estimates
and all-prefix control. `fixed_scales` assembles this side of the compiler.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-!
## Recovering the bus (§CJ)

At a bright label, coordinates stay positive after a sensor, far from zero
and far from the outer box. Compute the change in ratio q/p from the
cell digits before and after. Binning this change gives exactly the bus
word at the starting **cell base**. Indeed:

* exact change = sensor observation;
* rounding here costs O(mesh) with harmless factors;
* moving from cell base to ordinary base also costs mesh with harmless
  losses — the lift time from zero is small even for a bright cell.

Sensor interaction intertwines with linear reorientation away from
the first pair; thus pre/post digits are available during a toggle.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

open Set

variable {d : ℕ} [NeZero d]
variable {E : Type}

def rot (P : Sp d ℝ) (z : State d E) : State d E := (z.1, P z.2)

omit [NeZero d] in
theorem rot_rot (Q P : Sp d ℝ) (z : State d E) :
    rot Q (rot P z) = rot (Q * P) z := rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Scene

variable (s : Scene d E)

local notation "H" => s.r.H

def pre (l : s.B.Cell) : Frame d E := s.anchor l 1

def post (i : ℕ) (l : s.B.Cell) : Frame d E :=
  s.m.M i true ∘ s.pre l

def oracle : Oracle s.B where
  bus := s.B.bus s.m s.x.1
  post i l := s.B.padded.index (s.post i l s.x).2

theorem anchor_rot (l P y) : s.anchor l P y = rot P (s.pre l y) :=
  s.anchor_apply ..

theorem pre_virtual (l y) : (s.pre l y).2 = s.mid l + y.2 := by
  rw [pre, anchor_one]
  rfl

theorem interior_pre (l a) : Interior s.B s.R.gap (s.pre l s.x).2 l a := by
  rw [Interior, pre_virtual, Pi.add_apply, mid, add_sub_cancel_left]
  exact (norm_le_pi_norm s.x.2 a).trans (s.margins.offset.le.trans
    (sub_le_sub_left s.size.gap _))

theorem interior_twist (l β a) :
    Interior s.B s.R.gap (s.anchor l (sign β) s.x).2 (twist β l) a := by
  rw [Interior, anchor_rot]
  have e : s.mid (twist β l) = sign β (s.mid l) := s.B.center_twist s.size.ready β l
  change |sign β _ _ - s.mid (twist β l) a| ≤ _
  rw [e]
  rw [sign_apply, sign_apply]
  split
  · rw [← neg_sub' _ _, abs_neg]
    exact s.interior_pre ..
  · exact s.interior_pre ..

theorem sensor_rot {i} (hi : i < s.B.count) {P} (hp : Far P) {z}
    (hz : z ∈ pad H s.x.1) (hz' : rot P z ∈ pad H s.x.1) :
    s.m.M i true (rot P z) = rot P (s.m.M i true z) := by
  obtain ⟨b, v, hs⟩ := s.reg.sensor hi hz.1 (z.2 (.inr 0))
  rcases z with ⟨w, u⟩
  change s.m.M _ _ (w, P u) = _
  rw [hs (P u) hz'.2 (hp _ _ rfl), hs u hz.2 rfl, rot, map_smul, map_add, hp.single]

theorem cell_pre (l) : (s.pre l s.x).2 ∈ s.B.padded.cell l := by
  rw [pre_virtual, mid, s.B.padded.center_add_mem_cell]
  exact s.B.padded.mem_offsets_of_norm_lt s.offset_lt_half

theorem room : s.B.size ≤ H := by
  apply le_trans (le_mul_of_one_le_left
    ((by norm_num : (0 : ℝ) ≤ 1024).trans s.board_size) s.size.one_le)
  est [s.size.scope, s.size.reach, s.pos]

/-- A cell position suitable for ratio reading. -/
structure Reading (z : Pairs d ℝ) (l : s.B.Cell) : Prop where
  lo (a) : 2 ≤ z a
  hi (a) : z a ≤ H
  cell : z ∈ s.B.padded.cell l

namespace Reading

variable {s} {z : Pairs d ℝ} {l : s.B.Cell} (h : s.Reading z l)
include h

theorem close (a) : |z a - s.mid l a| ≤ s.B.grid.mesh / 2 :=
  let hh := h.cell a
  abs_le.mpr ⟨hh.1, hh.2.le⟩

theorem floor (a) :
    ⌊z a / s.B.grid.mesh⌋ = (l a).toInt :=
  s.B.padded.mem_cell_iff.mp h.cell a

theorem center (a) :
    s.mid l a = (2 * (l a).toNat + 1) * (s.B.grid.mesh / 2) := by
  have hn : 0 ≤ (l a).toInt := by
    rw [← h.floor]
    exact Int.floor_nonneg.mpr (div_nonneg (by est [h.lo a]) s.mesh_pos.le)
  have he : (l a).toInt = (l a).toNat := by
    rw [BitVec.toInt_eq_msb_cond] at hn ⊢
    split at hn
    · have := (l a).isLt
      omega
    · rw [ite_eq_right ‹_›]
  change ((↑(l a).toInt : ℝ) + 1 / 2) * s.B.grid.mesh = _
  rw [he, Int.cast_natCast]
  ring

theorem ratio_eq :
    ratio (readFirst l) = s.mid l (.inl 0) / s.mid l (.inr 0) := by
  rw [h.center, h.center, mul_div_mul_right _ _ (by est [s.mesh_pos])]
  rfl

end Reading

private theorem ratio_error {a b c e m K : ℝ}
    (hm : m ≤ 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ≤ K) (hb' : b ≤ K)
    (hx : |a - c| ≤ m / 2) (hy : |b - e| ≤ m / 2) :
    |c / e - a / b| ≤ K * m := by
  have he : 1 ≤ e := by est [hb, hm, hy]
  rw [div_sub_div _ _ (by est [he]) (by est [hb]), abs_div]
  refine (div_le_self (abs_nonneg _) (by est [he, hb])).trans ?_
  have hm' : 0 ≤ m := by est [hx]
  have h₁ : |(a - c) * b| ≤ m / 2 * K := by
    rw [abs_mul, abs_of_pos (show 0 < b by est [hb])]
    exact mul_le_mul hx hb' (by est [hb]) (by est [hm'])
  have h₂ : |(b - e) * a| ≤ m / 2 * K := by
    rw [abs_mul, abs_of_pos (show 0 < a by est [ha])]
    exact mul_le_mul hy ha' (by est [ha]) (by est [hm'])
  est [h₁, h₂]

def slope (z : Pairs d ℝ) : ℝ := z (.inl 0) / z (.inr 0)

theorem Reading.error {z l} (h : s.Reading z l) :
    |ratio (readFirst l) - slope z| ≤ H * s.B.grid.mesh := by
  rw [h.ratio_eq]
  exact ratio_error s.mesh_le_one (h.lo _) (h.lo _) (h.hi _) (h.hi _)
    (h.close _) (h.close _)

private theorem pre_range {l} (hl : s.B.Bright l) (a) :
    s.B.size / 8 ≤ (s.pre l s.x).2 a ∧ (s.pre l s.x).2 a < s.B.size / 4 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact s.B.bright_cell s.size.ready hl (s.cell_pre l) a

theorem reading_pre {l} (hl : s.B.Bright l) :
    s.Reading (s.pre l s.x).2 l where
  lo a := by est [s.pre_range hl a, s.board_size]
  hi a := by est [s.pre_range hl a, s.room, s.pos]
  cell := s.cell_pre _

/-! ### Observation at ordinary vs cell base -/

private theorem half_mesh_bound : H * s.B.grid.mesh ≤ H⁻¹ / 2 := by
  have h : 4 * H * H * s.B.grid.mesh ≤ 1 := s.size.mesh.trans s.size.bin
  rw [← one_div, div_right_comm, le_div_iff₀ s.pos]
  est [h]

private theorem pre_distance (l) :
    dist (s.pre l s.x).1 s.x.1 ≤ H * s.B.grid.mesh := by
  let t := area d (s.mid l) s.x.2
  have ht : |t| ≤ H * s.B.grid.mesh := by
    refine ((area d (s.mid l)).le_opNorm _).trans ?_
    exact mul_le_mul ((s.area_norm l).trans (by est [s.pos]))
      (s.offset_lt_half.le.trans (by est [s.mesh_pos])) (norm_nonneg _) s.pos.le
  have hd : dist (t, s.x.1) ((0 : ℝ), s.x.1) ≤ H * s.B.grid.mesh := by
    simpa [Prod.dist_eq] using ht
  have hz : dist s.x.1 s.x.1 ≤ H⁻¹ := by simpa using s.hi.le
  have hs : s.shift (0, s.x.1) = 0 := sub_eq_zero.mpr (s.reg.C_zero hz)
  have hmem : (t, s.x.1) ∈ Metric.ball ((0 : ℝ), s.x.1) H⁻¹ :=
    (hd.trans s.half_mesh_bound).trans_lt (by est [s.hi])
  rw [dist_eq_norm, pre, anchor_one]
  change ‖s.m.C _ _ - _‖ ≤ _
  rw [← area_apply]
  refine ((s.shift_est hz (by est [s.pos])).schwarz hs hmem).trans (le_trans ?_ hd)
  exact (div_le_iff₀ s.hi).mpr (by est [s.η_le, s.hi])

theorem obs_error {i} (hi : i < s.B.count) (l) :
    |s.m.obs i (s.pre l s.x).1 - s.m.obs i s.x.1| ≤ 2 * H * (H * s.B.grid.mesh) := by
  open Metric in
  have hm : (s.pre l s.x).1 ∈ closedBall s.x.1 (H⁻¹ / 2) :=
    (s.pre_distance l).trans s.half_mesh_bound
  refine ((s.reg.obs_est hi).lip (by est [s.hi]) hm
    (Metric.mem_closedBall_self (by est [s.hi]))).trans ?_
  have he : 1 / (H⁻¹ - H⁻¹ / 2) = 2 * H := by est [s.hi, s.pos]
  rw [he]
  exact mul_le_mul_of_nonneg_left (s.pre_distance l) (by est [s.pos])

/-! ### After the sensor -/

variable [FiniteDimensional ℝ E]

theorem pre_pad (l) : s.pre l s.x ∈ pad H s.x.1 :=
  (s.good_anchor l s.norm_one).mem (by decide)

theorem sensor_anchor {i} (hi : i < s.B.count) (l) {P} (hp : Far P)
    (hn : ‖P.clm‖ ≤ s.N) {y} (hy : y ∈ s.disk) :
    s.m.M i true (s.anchor l P y) = rot P (s.post i l y) := by
  rw [anchor_rot]
  apply s.sensor_rot hi hp
  · exact s.pad_disk ((s.good_anchor l s.norm_one).mono (by decide)) hy
  · rw [← s.anchor_rot]
    exact s.pad_disk ((s.good_anchor l hn).mono (by decide)) hy

theorem reading_post {i} (hi : i < s.B.count) {l} (hl : s.B.Bright l) :
    s.Reading (s.post i l s.x).2 (s.oracle.post i l) := by
  have hdist : dist (s.post i l s.x).2 (s.pre l s.x).2 ≤ 1 :=
    (le_max_right ..).trans ((s.sensor_dist hi (s.pre_pad l)).trans s.η_one)
  rw [dist_eq_norm] at hdist
  have h (a) : |(s.post i l s.x).2 a - (s.pre l s.x).2 a| ≤ 1 :=
    (norm_le_pi_norm _ a).trans hdist
  have low (a) : 2 ≤ (s.post i l s.x).2 a := by
    est [s.pre_range hl a, s.board_size, h a]
  have high (a) : (s.post i l s.x).2 a < s.B.size / 2 := by
    est [s.pre_range hl a, s.board_size, h a]
  refine ⟨low, fun a => (high a).le.trans (by est [s.room, s.pos]), ?_⟩
  apply s.B.padded.mem_cell_index
  · exact s.B.padded_valid ((by decide : 0 < 10).trans_le s.size.ready.side)
  · intro a
    rw [s.B.padded_side]
    exact ⟨le_trans (by have := s.board_size; unfold Board.size at this; est [this]) (low a), high a⟩

theorem interior_post {i} (hi : i < s.B.count) {l} (hl : s.B.Bright l)
    (a : Axis d) (ha : a.pair = 0) :
    Interior s.B s.R.gap (s.post i l s.x).2 (s.oracle.post i l) a := by
  have hm : Away s.B.grid.depth s.r.digitMargin ((s.post i l s.x).2 a) := by
    rw [post, pre, anchor_one]
    exact s.margins.post i hi l a ha
  let z := (s.post i l s.x).2 a
  let j := (s.oracle.post i l a).toInt
  have hf : ⌊z * 2 ^ s.B.grid.depth⌋ = j := by
    rw [← div_inv_eq_mul, ← one_div]
    exact (s.reading_post hi hl).floor a
  have ht : (j : ℝ) * s.B.grid.mesh + s.r.digitMargin < z ∧
      z < ((j : ℝ) + 1) * s.B.grid.mesh - s.r.digitMargin := by
    rw [← hf]
    exact hm.interval
  change |z - ((j : ℝ) + 1 / 2) * s.B.grid.mesh| ≤ _
  est [ht, s.size.gap]

private theorem sensor_ratio {a b a' b' u v : ℝ}
    (ha : a' = v * (a + u * b)) (hb : b' = v * b)
    (hp : 2 ≤ b) (hp' : 2 ≤ b') :
    a' / b' - a / b = u := by
  rw [sub_eq_iff_eq_add, add_comm u, div_add' _ _ _ (by est [hp]),
    div_eq_div_iff (by est [hp']) (by est [hp]), ha, hb]
  ring

theorem slope_change {i} (hi : i < s.B.count) {l} (hl : s.B.Bright l) :
    slope (s.post i l s.x).2 - slope (s.pre l s.x).2 = s.m.obs i (s.pre l s.x).1 := by
  obtain ⟨b, v, h⟩ := s.reg.sensor hi (s.pre_pad l).1 ((s.pre l s.x).2 (.inr 0))
  have e : s.post i l s.x = _ := h (s.pre l s.x).2 (s.pre_pad l).2 rfl
  refine sensor_ratio (v := v) ?_ ?_ ((s.reading_pre hl).lo _) ((s.reading_post hi hl).lo _)
  · rw [e]
    simp
  · rw [e]
    simp

theorem vote_eq {i} (hi : i < s.B.count) {l} (hl : s.B.Bright l) :
    vote s.B.binDepth (readFirst l, readFirst (s.oracle.post i l)) =
      Bus.bin s.B.binDepth (s.m.obs i s.x.1) := by
  apply (s.margins.obs i hi).bin_eq
  change |ratio (readFirst (s.oracle.post i l)) - ratio (readFirst l) - _| ≤ _
  have he : 2 * (H * s.B.grid.mesh) + 2 * H * (H * s.B.grid.mesh) ≤ s.r.binMargin := by
    est [s.mesh_pos, s.size.tall, s.size.mesh]
  est [s.obs_error hi l, s.slope_change hi hl, Reading.error s (s.reading_pre hl),
    Reading.error s (s.reading_post hi hl), he]

theorem oracle_valid : s.oracle.Valid where
  bit a ha x hx := by
    rw [Board.voteBit, s.vote_eq ha hx]
    change _ = (s.B.bus s.m s.x.1).testBit a
    rw [Board.bus, Bus.testBit_encode]
    unfold Board.sensor at ha
    rw [dite_eq_left ha]
    rfl
  high a ha := by
    change (s.B.bus s.m s.x.1).testBit a = _
    rw [Board.bus, Bus.testBit_encode]
    unfold Board.sensor at ha
    rw [dite_eq_right ha]

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-! ## Interpreting any route -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-! ### Trace and indexing -/

variable {A X : Type}

private def prepend (x : X) (v : ℕ → X) : ℕ → X
  | 0 => x
  | i + 1 => v i

theorem Trace.states {r : A → X → X → Prop} {w x y} (h : Trace r w x y) :
    ∃ v : ℕ → X, v 0 = x ∧ v w.length = y ∧
      ∀ i (hi : i < w.length), r w[i] (v i) (v (i + 1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @cons a x z w y h _ ih =>
    obtain ⟨v, rfl, e, k⟩ := ih
    refine ⟨prepend x v, rfl, e, ?_⟩
    rintro (_ | i) hi
    · exact h
    · exact k i (Nat.lt_of_succ_lt_succ hi)

theorem Trace.of_map {Z : Type} (f : Z → A) {r : A → X → X → Prop}
    (w : List Z) (v : ℕ → X) (h : ∀ i (hi : i < w.length), r (f w[i]) (v i) (v (i + 1))) :
    Trace r (w.map f) (v 0) (v w.length) := by
  induction w generalizing v with
  | nil => exact .nil _
  | cons z w ih =>
    exact .cons (h 0 (Nat.zero_lt_succ _)) (ih (fun i => v (i + 1))
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

namespace Scene
open Set

variable {d : ℕ} [NeZero d]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Scene d E)

/-- Per-gate condition: good input frame and step residual. -/
def Step (g : VGate d) (F G : Frame d E) : Prop :=
  s.Good 6 F ∧ ABound (rad s.M 6) (fun y => s.m.eval g (F y) - G y) s.x s.R.error

open Classical in
def cut (F : Frame d E) : Frame d E := fun y => if y ∈ s.disk then F y else 0

theorem cut_apply (F) {y} (hy : y ∈ s.disk) : s.cut F y = F y := ite_eq_left hy

theorem cut_congr {F G : Frame d E} (h : EqOn F G s.disk) : s.cut F = s.cut G := by
  funext y
  rw [cut, cut]
  split
  · exact h ‹_›
  · rfl

theorem good_cut {F} (h : s.Good 6 F) : s.Good 6 (s.cut F) where
  bound := h.bound.congr (fun _ hy => s.cut_apply _ hy)
  base := by rw [s.cut_apply F s.self_mem]; exact h.base
  virtual := by rw [s.cut_apply F s.self_mem]; exact h.virtual
  det := by
    have he : Filter.EventuallyEq (nhds s.x) (s.cut F) F :=
      Filter.Eventually.mono (Metric.ball_mem_nhds s.x (s.rad_pos 6)) (fun _ hy => s.cut_apply F hy)
    rw [jac, he.fderiv_eq]
    exact h.det

private theorem step {g F G} (h : s.Good 5 F)
    (hr : ABound (rad s.M 6) (fun y => s.m.eval g (F y) - G y) s.x s.R.error) :
    s.Step g (s.cut F) (s.cut G) :=
  ⟨s.good_cut (h.mono (by decide)), hr.congr (fun y hy => by
    rw [s.cut_apply F hy, s.cut_apply G hy])⟩

private theorem exact_step {g F G} (h : s.Good 5 F)
    (e : ∀ y ∈ s.disk, s.m.eval g (F y) = G y) :
    s.Step g (s.cut F) (s.cut G) :=
  s.step h ((ABound.zero.mono s.size.error).congr (fun y hy => sub_eq_zero.mpr (e y hy)))

private theorem eval_left (a) : s.m.eval (.inl a) = s.over (Baker.op a) := rfl

private theorem null_gate {a : Elem d NC.RawQ} (ha : a.2.toRat = 0)
    {z} (hz : z ∈ pad s.r.H s.x.1) :
    s.m.eval (.inl a) z = z := by
  rw [eval_left, Baker.op, ha, Rat.cast_zero, Shape.lift_zero, s.over_one hz]

private theorem idle {F} (h : s.Good 5 F) : s.Step .idle (s.cut F) (s.cut F) :=
  s.exact_step h (fun _ hy => s.null_gate (by simp) (s.pad_disk h hy))

/-! ### Calling Baker paths -/

variable [FiniteDimensional ℝ E]

private theorem through_step {F} (h : s.Good 3 F)
    {L L' : Lift d ℝ} (hL : s.Local (F s.x).2 L) (hL' : s.Local (F s.x).2 L')
    {a : Elem d NC.RawQ}
    (hs : L' = Baker.op a * L ∨ a.2.toRat = 0 ∧
      ABound s.R.tube (Baker.pairFn L' - Baker.pairFn L) (F s.x).2 s.R.error) :
    s.Step (.inl a) (s.cut (s.over L ∘ F)) (s.cut (s.over L' ∘ F)) := by
  have hg := hL.good h (by decide)
  obtain e | ⟨ha, he⟩ := hs
  · refine s.exact_step hg (fun y hy => s.over_mul _ e.symm
      (s.pad_disk (h.mono (by decide)) hy) ?_ ?_)
    · exact hL.time_ball (h.mono (show 3 ≤ 5 by decide)) (by decide) hy
    · exact hL'.time_ball (h.mono (show 3 ≤ 5 by decide)) (by decide) hy
  · have hb := (hL'.defect h (by decide) he).shrink (s.rad_anti (show 5 ≤ 6 by decide))
    refine s.step hg (hb.neg.congr ?_)
    intro y hy
    dsimp only
    rw [s.null_gate ha (s.pad_disk hg hy), neg_sub]
    rfl

private theorem trace_call {F G : Frame d E} (h : s.Good 3 F) {w L}
    (hp : Path s.R (F s.x).2 w L) (he : ∀ y ∈ s.disk, s.over L (F y) = G y) :
    Trace s.Step (call w) (s.cut F) (s.cut G) := by
  obtain ⟨p, hp⟩ := hp
  let v := fun i => s.cut (s.over (p i) ∘ F)
  have hv : v 0 = s.cut F :=
    s.cut_congr (fun y hy => by
      rw [hp.start]; exact s.over_one (s.pad_disk (h.mono (by decide)) hy))
  have hw : v w.length = s.cut G :=
    s.cut_congr (fun y hy => by rw [hp.finish]; exact he y hy)
  have hl (i) (hi : i ≤ w.length) : s.Local (F s.x).2 (p i) :=
    ⟨((hp.bound i hi).shrink s.size.tube).mono s.size.bound, hp.det i hi⟩
  rw [← hv, ← hw]
  exact Trace.of_map _ w v fun i hi =>
    s.through_step h (hl _ hi.le) (hl _ hi) (hp.step i hi)

/-! ### Toffoli -/

variable {m : Macros d} (hm : m.Valid s.B s.R)

omit [FiniteDimensional ℝ E] in
private theorem launch_twist (l β) :
    s.launch l (sign β) =
    Lift.translate (s.mid (twist β l)) * Lift.linear (sign β) := by
  have e : s.mid (twist β l) = sign β (s.mid l) :=
    s.B.center_twist s.size.ready β l
  rw [launch, Lift.linear_translate, e]

include hm in
private theorem trace_tof (f : Flip d) (l l' β)
    (hf : f.valid s.B.width) (he : f.act (twist β l) = twist β l') :
    Trace s.Step (call (m.tob f)) (s.cut (s.anchor l (sign β))) (s.cut (s.anchor l' (sign β))) := by
  have hp : Path s.R (s.anchor l (sign β) s.x).2 (m.tob f)
      (move (s.mid (twist β l)) (s.mid (twist β l'))) := by
    rw [← he]
    exact hm.tob f hf _ _ (s.interior_twist l β)
  refine s.trace_call ((s.good_anchor _ (s.norm_sign_le β)).mono (by decide)) hp ?_
  refine fun y hy => s.transfer _ _ _ _ _ ?_ hy
  rw [launch_twist, launch_twist, move, mul_assoc, inv_mul_cancel_left]

/-! ### Dial leaf -/

omit [FiniteDimensional ℝ E] in
private theorem over_linear (Q) {z} (hz : z ∈ pad s.r.H s.x.1) :
    s.over (Lift.linear Q) z = rot Q z :=
  Prod.ext (s.reg.C_zero hz.1) rfl

omit [FiniteDimensional ℝ E] in
private theorem read_norm_pre (l) {P : Sp d ℝ} (hn : ‖P.clm‖ ≤ s.N) :
    ‖(s.anchor l P s.x).2‖ ≤ s.R.reach :=
  (s.anchor_virtual l P hn).trans (by est [s.size.scope])

private theorem read_norm_post (l) {P : Sp d ℝ} (hn : ‖P.clm‖ ≤ s.N)
    {i} (hi : i < s.B.count) :
    ‖(s.m.M i true (s.anchor l P s.x)).2‖ ≤ s.R.reach := by
  refine (norm_le_norm_add_norm_sub (s.anchor l P s.x).2 _).trans ?_
  rw [← dist_eq_norm, dist_comm]
  have hd := s.sensor_dist hi ((s.good_anchor l hn).mem (by decide))
  exact (add_le_add (s.anchor_virtual l P hn)
    ((le_max_right ..).trans (hd.trans s.η_one))).trans s.size.scope

include hm

private theorem trace_leaf (i) (a : Leaf d) (l) (P Q : Sp d ℝ)
    (hi : i < s.B.count) (ha : a.1.Valid s.B.width) (hl : s.B.Bright l)
    (hp : Far P) (hn : ‖P.clm‖ ≤ s.N) (hn' : ‖Q.clm‖ ≤ s.N)
    (he : Leaf.act l (s.oracle.post i l) a * P = Q) :
    Trace s.Step (m.leaf i a) (s.cut (s.anchor l P)) (s.cut (s.anchor l Q)) := by
  have g := s.good_anchor l hn
  have g' := s.good_anchor l hn'
  have hd y (hy : y ∈ s.disk) := s.pad_disk (g.mono (by decide)) hy
  rw [Macros.leaf]
  split
  next h =>
    have qfar : Far Q := he ▸ (Leaf.far s.size.dim _ _ _).mul hp
    have gs := g.sensor (by decide) hi
    have gs' := g'.sensor (by decide) hi
    have a₁ : s.Step (.inr (i, true)) (s.cut (s.anchor l P)) (s.cut (s.m.M i true ∘ s.anchor l P)) :=
      s.exact_step (g.mono (by decide)) (fun _ _ => rfl)
    have a₂ : s.Step (.inr (i, false)) (s.cut (s.m.M i true ∘ s.anchor l Q)) (s.cut (s.anchor l Q)) :=
      s.exact_step (gs'.mono (by decide)) (fun _ hy =>
        s.reg.sensor_inverse hi (s.pad_disk (g'.mono (by decide)) hy))
    refine ((Trace.single a₁).append ?_).append (.single a₂)
    refine s.trace_call gs
      (hm.read a ha _ l (s.oracle.post i l) (s.read_norm_post l hn hi) ?_) ?_
    · intro t ht
      rw [ite_eq_left h, Function.comp_apply, s.sensor_anchor hi l hp hn s.self_mem,
        Interior, rot]
      dsimp only
      rw [hp _ _ ht]
      exact s.interior_post hi hl t ht
    · intro y hy
      rw [s.over_linear _ (s.pad_disk (gs.mono (by decide)) hy),
        Function.comp_apply, Function.comp_apply, s.sensor_anchor hi l hp hn hy,
        rot_rot, he, s.sensor_anchor hi l qfar hn' hy]
  next h =>
    refine Trace.append ?_ (.cons (s.idle (g'.mono (by decide)))
      (.single (s.idle (g'.mono (by decide)))))
    refine s.trace_call (g.mono (by decide))
      (hm.read a ha _ l (s.oracle.post i l) (s.read_norm_pre l hn) ?_) ?_
    · intro t ht
      rw [ite_eq_right h, s.anchor_rot, Interior, rot]
      dsimp only
      rw [hp _ _ ht]
      exact s.interior_pre ..
    · intro y hy
      rw [s.over_linear _ (hd _ hy), anchor_rot, rot_rot, he, anchor_rot]

/-- Interpret route certificates as traces on the disk. -/
theorem trace_route {w l P l' Q}
    (h : Route s.oracle m.kit s.N w l P l' Q) :
    Trace s.Step w (s.cut (s.anchor l P)) (s.cut (s.anchor l' Q)) := by
  induction h with
  | nil => exact Trace.nil _
  | append _ _ a b => exact a.append b
  | idle x => exact Trace.single (s.idle ((s.good_anchor x s.norm_one).mono (by decide)))
  | tof _ _ _ _ hf he => exact s.trace_tof hm _ _ _ _ hf he
  | leaf _ _ _ _ _ hi ha hl hp hn hn' he => exact s.trace_leaf hm _ _ _ _ _ hi ha hl hp hn hn' he

end Scene

/-! ### Analytic comparison -/

section Comparison
open Metric

variable {d : ℕ} [NeZero d]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def Shadows (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : ℕ) : Prop :=
  ∀ (n : ℕ) (A B : ℕ → X → X) (x : X) (M ε : ℝ),
    2 ≤ M → 0 ≤ ε → n * ε ≤ 1 / M ^ C →
    (∀ i ≤ n, ABound (1 / M) (B i) x M) →
    (∀ i ≤ n, 1 / M ≤ jac (B i) x) →
    (∀ i < n, ABound (1 / M) (fun y => A i (B i y) - B (i + 1) y) x ε) →
    ∀ i ≤ n, ABound (1 / M ^ C) (fun y => chain A i (B 0 y) - B i y) x (M ^ C * n * ε)

/-- Final estimates including the polynomial shadowing loss and the program length. -/
structure Precise (r : Bounds) (R : Allowance) (C n : ℕ) (M : ℝ) : Prop where
  pos : 0 < r.radius
  radius : r.radius ≤ 1 / M ^ C
  err : M ^ C * (n + 1 : ℝ) * (r.eps + R.error) ≤ r.err
  small : r.err ≤ r.H⁻¹ / 2

namespace Scene

variable (s : Scene d E)

omit [FiniteDimensional ℝ E] in
private theorem compare {c} (h : Shadows (State d E) c)
    (n : ℕ) (A F : ℕ → Frame d E)
    (hp : Precise s.r s.R (21 * (c + 1)) n s.M)
    (hg : ∀ i ≤ n + 1, s.Good 6 (F i))
    (hr : ∀ i ≤ n, ABound (rad s.M 7)
      (fun y => A i (F i y) - F (i + 1) y) s.x (s.r.eps + s.R.error)) :
    s.r.radius ≤ rad s.M 6 ∧
    ∀ i ≤ n + 1, ABound s.r.radius (fun y => chain A i (F 0 y) - F i y) s.x s.r.err := by
  let Q := s.M ^ 21
  have ht : 1024 ≤ s.M := s.size.tall.trans s.size.large
  have hsq : s.M ^ 2 ≤ Q := pow_le_pow_right₀ s.big (by decide)
  have hq : 1024 ≤ Q := by est [ht, hsq]
  have q1 : 1 ≤ Q := by est [hq]
  have he : 1 / Q = rad s.M 7 := by
    rw [rad, inv_pow, ← pow_mul, one_div]
  have hm : s.M ^ (21 * (c + 1)) = Q ^ (c + 1) := pow_mul ..
  have hl : Q ^ c ≤ s.M ^ (21 * (c + 1)) :=
    (pow_le_pow_right₀ q1 (Nat.le_succ c)).trans_eq hm.symm
  have hs : 0 ≤ s.r.eps + s.R.error := add_nonneg s.size.eps s.size.error
  have herr : Q ^ c * (↑(n + 1 : ℕ) : ℝ) * (s.r.eps + s.R.error) ≤ s.r.err := by
    rw [Nat.cast_add, Nat.cast_one]
    apply le_trans _ hp.err
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) hs
  have qp : 0 < Q := by est [q1]
  have qp' := pow_pos qp c
  constructor
  · refine hp.radius.trans (le_trans ?_ (s.rad_anti (show 6 ≤ 7 by decide)))
    rw [← he, hm]
    exact one_div_le_one_div_of_le qp (le_self_pow₀ q1 (by omega))
  intro i hi
  refine ((h (n + 1) A F s.x Q _ (by est [hq]) hs ?_ ?_ ?_ ?_ i hi).mono herr).shrink
    (hp.radius.trans (one_div_le_one_div_of_le qp' hl))
  · rw [le_div_iff₀' qp', ← mul_assoc]
    exact herr.trans (hp.small.trans (by est [s.size.tall]))
  · intro j hj
    rw [he]
    refine ((hg j hj).bound.shrink (s.rad_anti (by decide))).mono ?_
    rw [Nat.cast_ofNat]
    est [ht, hsq, s.size.large]
  · intro j hj
    apply le_trans _ (hg j hj).det
    est [hq]
  · rw [he]
    exact fun j hj => hr j (Nat.le_of_lt_succ hj)

omit [FiniteDimensional ℝ E] in
private theorem actual {g F G} (h : s.Step g F G) {u : Frame d E}
    (ha : ∀ z ∈ pad s.r.H s.x.1, ABound s.r.H⁻¹ (u - s.m.eval g) z s.r.eps) :
    ABound (rad s.M 7) (fun y => u (F y) - G y) s.x (s.r.eps + s.R.error) :=
  (((ha _ (h.1.mem le_rfl)).comp_lt (h.1.variation le_rfl) (by est [s.inv_le, s.hi])).add
    (h.2.shrink (s.rad_anti (by decide)))).congr (fun _ _ => (sub_add_sub_cancel ..).symm)

private theorem shadow {w l l'} (ht : Trace s.Step w (s.cut (s.anchor l 1)) (s.cut (s.anchor l' 1)))
    (A : ℕ → Frame d E) (ha : s.m.Accurate s.r.H s.r.eps s.x.1 w A)
    {c} (h : Shadows (State d E) c)
    (hp : Precise s.r s.R (21 * (c + 1)) w.length s.M) :
    let start := s.anchor l 1
    let endFrame := s.anchor l' 1
    let f := run A w.length ∘ start
    (∀ j ≤ w.length, run A j (start s.x) ∈ pad s.r.H s.x.1) ∧
    ABound s.r.radius (f - endFrame) s.x s.r.err ∧
    ABound s.r.radius ((s.m.lift (-s.mid l') ∘ f) - id) s.x s.r.err := by
  obtain ⟨F, h₀, hw, steps⟩ := ht.states
  -- Append an exact decoding step to the two arrays.
  let G i := if i ≤ w.length then F i else id
  let U i := if i < w.length then A i else s.m.lift (-s.mid l')
  have hg (i) : s.Good 6 (G i) := by
    rcases lt_trichotomy i w.length with hi | rfl | hi
    · rw [show G i = F i from ite_eq_left hi.le]
      exact (steps i hi).1
    · rw [show G _ = _ from ite_eq_left le_rfl, hw]
      exact s.good_cut ((s.good_anchor l' s.norm_one).mono (by decide))
    · rw [show G i = id from ite_eq_right hi.not_ge]
      exact s.good_id.mono (by decide)
  have end_eq : G w.length = s.cut (s.anchor l' 1) := (ite_eq_left le_rfl).trans hw
  have last : G (w.length + 1) = id := ite_eq_right (Nat.not_succ_le_self _)
  have hr (i) (hi : i ≤ w.length) :
      ABound (rad s.M 7) (fun y => U i (G i y) - G (i + 1) y) s.x (s.r.eps + s.R.error) := by
    rcases hi.lt_or_eq with hl | rfl
    · simp only [U, G, ite_eq_left hi, ite_eq_left hl, ite_eq_left (show i + 1 ≤ w.length from hl)]
      exact s.actual (steps i hl) (ha i hl)
    · rw [end_eq, last]
      refine (ABound.zero.mono (add_nonneg s.size.eps s.size.error)).congr ?_
      intro y hy
      have hy' : y ∈ s.disk := ball_subset_ball (s.rad_anti (by decide)) hy
      exact sub_eq_zero.mpr (by simp only [U, ite_eq_right (lt_irrefl _), s.cut_apply _ hy']; exact s.undo _ hy')
  obtain ⟨hrad, close⟩ := s.compare h w.length U G hp (fun i _ => hg i) hr
  have start_eq : G 0 = s.cut (s.anchor l 1) := (ite_eq_left (Nat.zero_le _)).trans h₀
  have hu (y) (hy : y ∈ s.disk) (j) (hj : j ≤ w.length) :
      run A j (s.anchor l 1 y) = chain U j (G 0 y) := by
    induction j with
    | zero => rw [start_eq, s.cut_apply _ hy]; rfl
    | succ j ih =>
      rw [chain_succ, ← ih (Nat.le_of_succ_le hj), show U j = A j from ite_eq_left hj]
      rfl
  dsimp only
  refine ⟨fun j hj => ?_, (close w.length (Nat.le_succ _)).congr ?_, (close _ le_rfl).congr ?_⟩
  · apply (hg j).pad_of_close le_rfl
    rw [hu _ s.self_mem _ hj, dist_eq_norm]
    exact ((close j (hj.trans (Nat.le_succ _))).norm_le hp.pos).trans hp.small
  · intro y hy
    have hy' := ball_subset_ball hrad hy
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [hu _ hy' _ le_rfl, end_eq, s.cut_apply _ hy']
  · intro y hy
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [hu _ (ball_subset_ball hrad hy) _ le_rfl, chain_succ, last,
      show U w.length = _ from ite_eq_right (lt_irrefl _)]

end Scene

/-- Implementation theorem at fixed scales.

Exponent `C` depends only on the spaces. To apply:

* satisfy `Sized` (including the mesh separation for bin recovery);
* supply dial correctness and macro realizations;
* budget enough padding width, and verify `Precise` for the final length.

This gives the runtime estimates on *any* input with the required
regularity, accuracy and margins.
-/
theorem fixed_scales (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) [NeZero d] :
    ∃ C : ℕ, ∀ (B : Board d) r R N M (D : Dial d) (m : Macros d) width c extra,
      Sized E B r R N M →
      D.Valid B N →
      m.Valid B R →
      slots B * span m.kit N ≤ width →
      Precise r R C (c.length * width + extra) M →
      Implements E B r c (program B m.kit D N width c extra) := by
  obtain ⟨C, h⟩ := analytic_chain_shadow (State d E)
  refine ⟨21 * (C + 1), ?_⟩
  intro B r R N M D m width c extra hs hD hm hw hp model b ξ A hreg ha hmargin i
  let s : Scene d E := ⟨B, r, R, N, M, hs, (b, ξ), model, hreg, hmargin⟩
  have t := s.trace_route hm (route_program hs.dim hs.ready s.oracle_valid hD hw c extra i)
  have g := s.shadow t A ha h (by rw [length_program]; exact hp)
  have he j : s.mid (s.B.embed j) = s.B.grid.center j := s.B.center_embed hs.ready j
  rw [s.anchor_one, s.anchor_one, he, he] at g
  exact g

end Comparison

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
