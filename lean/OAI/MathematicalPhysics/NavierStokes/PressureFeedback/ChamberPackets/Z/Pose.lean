module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Tuples
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open FieldOps
open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## Wall cutoffs and basic sampling
-/

section Shutter

def answer (K : Op E) (X f : Film R3) : Film E := fun t => K (f t ∘ invFun (X t))

/-- Exact kernel through a lens. -/
def hear (c : Camera p) (K : Op E) (X f : Film R3) : Film E :=
  c.wall.lens • atPositions (answer K X f) X

variable [CompleteSpace E] {k l : ℕ} {A : ℝ}

omit [p.Ready] [CompleteSpace E] in
theorem here_test {f : Film E} (hs : c.wall.Here f) (hf : Good f) (t) : Test (f t) :=
  ⟨hf.smooth t, hs.compact t⟩

omit [p.Ready] [CompleteSpace E] in
theorem lens_here (hc : c.Ok) {f : Film E} (hs : c.wall.Here f) : c.wall.lens • f = f :=
  (hs.weaken hc.wall_pos (by norm_num)).shutter hc.wall_pos (by norm_num)

theorem strong_lens (hc : c.Ok) (hk : k ≤ 400) : Strong p k c.wall.lens p.L :=
  Wall.shutter_strong p hc.radius.1 (by norm_num) (by norm_num) (by omega)

omit [p.Ready] in
theorem good_lens (c : Camera p) : Good c.wall.lens := Wall.shutter_good ..

omit [p.Ready] [CompleteSpace E] in
theorem lens_port (hc : c.Ok) (f : Film E) (t) :
    support ((c.wall.lens • f) t) ⊆ port c :=
  (((Wall.lens_kept hc.wall_pos).smul f).weaken hc.wall_pos (by norm_num)).support t

omit [p.Ready] in
theorem lens_test (hc : c.Ok) {f : Film E} (hf : Good f) (t) :
    Test ((c.wall.lens • f) t) :=
  Test.ball (((good_lens c).smul hf).smooth t) (lens_port hc f t)

theorem strong_shade (hc : c.Ok) (hk : k ≤ 400) : Strong p k c.wall.shade p.L :=
  Wall.shutter_strong p hc.radius.1 (by norm_num) (by norm_num) (by omega)

omit [p.Ready] in
theorem shade_on (hc : c.Ok) {x} (hx : x ∈ c.C 200) (t) : c.wall.shade t (c.e x) = 1 :=
  Wall.shade_one hc.wall_pos t (hc.inside_of_le (hc.C.mono (by norm_num) hx) (by norm_num))

omit [p.Ready] [CompleteSpace E] in
theorem lens_shade (hc : c.Ok) (f : Film E) :
    c.wall.lens • (c.wall.shade • f) = c.wall.lens • f := by
  rw [smul_comm]
  exact (((Wall.lens_kept hc.wall_pos).smul f).weaken hc.wall_pos (by norm_num)).shutter
    hc.wall_pos (by norm_num)

theorem taste_route (hc : c.Ok) {X} (hx : Moves X) (hk : k ≤ 397) (r : Film R3)
    (hs : ∀ t, ContDiff ℝ ∞ (r t))
    (hr : ∀ t, Sharp p (k - 1) (fderiv ℝ (r t)) (p.a 880.4001))
    (he : ∀ t, EqOn (r t) (X t) (port c))
    {f : Film E} (hf : Strong p k f A) :
    Strong p k (c.wall.shade • atPositions f X) (p.a 880.45 * A) := by
  have sh := strong_shade hc (hk.trans (by decide))
  refine ⟨sh.good.smul (hf.good.comp hx.good), fun t => ?_⟩
  have eq : (c.wall.shade • atPositions f X) t = c.wall.shade t • (f t ∘ r t) := by
    funext x
    change c.wall.shade t x • f t (X t x) = c.wall.shade t x • f t (r t x)
    by_cases h : c.wall.shade t x = 0
    · simp [h]
    · rw [he t (((Wall.shade_kept hc.wall_pos).weaken hc.wall_pos
        (by norm_num)).support t h)]
  rw [eq]
  have j : Sharp p k (f t ∘ r t) (p.a 880.401 * A) :=
    chart_transfer (hf.sharp t) (hs t) (hr t) (by omega) (mapsTo_univ ..)
      (by spend []) le_rfl (by spend []) (by spend [])
  exact ((sh.sharp t).smul j).weaken (by spend [hf.nonneg])

namespace Scene

variable (s : Scene c)

abbrev base : Film R3 := s.f.o.Y₀

theorem moves : Moves s.base := s.multiY_moves 0

theorem port_gate (t) : Gate c (s.base t) := s.gate t 0

theorem taste_base (hk : k ≤ 397) {f : Film E} (hf : Strong p k f A) :
    Strong p k (c.wall.shade • atPositions f s.base) (p.a 880.45 * A) := by
  let r t := glass c (s.base t)
  have hr t : Route p (r t) := (s.port_gate t).route_glass
  exact taste_route s.ok s.moves hk r (fun t => (hr t).smooth)
    (fun t => ((hr t).sharp.order (by omega)).weaken (by spend []))
    (fun t _ h => (s.port_gate t).glass_eq h) hf

end Scene

end Shutter

/-!
## Entering the soft ball at base
-/

section Soft

variable [CompleteSpace E] {b : Slot} {l : ℕ} {A : ℝ}

theorem slot_window (hb : b.Ok) : window (100 - b.loss) := by
  constructor <;> linarith [hb.1, hb.2]

namespace Scene

variable (s : Scene c)

/-- Entry criterion for physical responses with no angles except in the query.
(Also used for ambient fields.) -/
theorem ball_observed (hb : b.Ok) (hl : l ≤ 397) {v : Film E} (hv : Strong p l v A)
    (hu : ∀ t, Ultra c l (s.observe t (100 - b.loss) (v t)) A) :
    Ball c l b (c.wall.shade • atPositions v s.base) (p.a 880.9 * A) := by
  let u t := s.observe t (100 - b.loss) (v t)
  have wi := slot_window hb
  have yc t : Cyclic (u t) := s.observe_cyclic t wi (v t)
  have pack : Packet c l (c.w b.tier) 0 u A A :=
    Packet.no_probe (s.ok.weights.law _) (s.observe_good wi hv.good)
      yc (fun t => s.observe_quiet t wi (v t)) hu
  refine (((pack.degree_zero s.ok).enter (s.taste_base hl hv) s.ok hb (by omega)
    (Nat.zero_le _) le_rfl (fun t => (s.observe_zoned t _ _).mono
      (s.active_wide hb.wide_level.1)) ?_).weaken (by spend [hv.nonneg]))
  intro x hx
  filter_upwards [hb.buffer s.ok.toFlatOk hx, s.ok.C.one wi.level hx] with y hy he t
  unfold u
  rw [s.observe_Y t wi, Pi.smul_apply', Pi.smul_apply', shade_on s.ok hy, he]
  rfl

end Scene

end Soft

/-!
## One derivative more through the base configuration
-/

section Stage

variable [CompleteSpace E] {a : Slot} {k : ℕ} {A : ℝ}

/-- Data with soft-ball control of the base and nominal configurations.
`base` is where the operator estimates from movement are available;
`nominal` is around what we want the estimates (e.g., Taylor estimates).
Both are configurations, close together. -/
structure Stage (c : Camera p) (k : ℕ) extends Scene c where
  sup : Staff.Sustains f c
  limit : k ≤ 390

namespace Stage

variable (s : Stage c k)

abbrev nominal : Film R3 := s.f.Y₀

include s in
omit [p.Ready] in
theorem lo : k ≤ 400 := s.limit.trans (by decide)

include s in
omit [p.Ready] in
theorem hi : k + 1 ≤ 400 := Nat.succ_le_succ s.limit |>.trans (by decide)

theorem jac_base (ha : a.Ok) : Ball c k a (c.wall.shade • dx s.base) (p.a 881.15) :=
  (s.sup.sh_f.order s.limit).slot s.ok ha.zero_le

open ContinuousLinearMap in
include s in
theorem taste_plus (ha : a.Ok) {X} (hx : Moves X)
    (hj : Ball c k a (c.wall.shade • dx X) (p.a 881.2))
    {v : Film E} (dv : ∀ t, Differentiable ℝ (v t))
    (hv : Ball c (k + 1) a (c.wall.shade • atPositions v X) A)
    (hg : Ball c k a (c.wall.shade • atPositions (dx v) X) A) :
    PlusBall c k a (c.wall.lens • atPositions v X) (p.a 881.3 * A) := by
  have hl := PlusBall.lens s.ok ha s.hi
  constructor
  · rw [← lens_shade s.ok]
    exact (hl.scaled.smul hv s.ok ha s.hi).weaken (by spend [hv.nonneg])
  have h1 := hl.ball.smul (hg.clm_comp hj s.ok ha s.lo) s.ok ha s.lo
  have h2 := hl.grad.bilin_one (smulRightL ℝ R3 E)
    (hv.order k.le_succ) s.ok ha s.lo norm_smulRightL_le
  refine ((h1.add h2).weaken (by spend [hv.nonneg])).congr fun t x => ?_
  have d := (hx.good.smooth t).differentiable (by simp)
  simp only [Pi.smul_apply', atPositions]
  rw [fderiv_smul (hl.diff s.ok t x) (((dv t).comp d) x),
    fderiv_comp x (dv t _) (d x)]
  rcases le_or_gt ‖x‖ (1.75 * c.wall.D) with hx | hx
  · simp only [Wall.shade_one s.ok.wall_pos _ hx, one_smul]
    rfl
  · have h := (Wall.lens_kept s.ok.wall_pos).weaken s.ok.wall_pos
      (by norm_num : (1.74 : ℝ) ≤ 1.75)
    simp [h t _ hx, h.fderiv t _ hx]

theorem base_plus (ha : a.Ok) {v : Film E} (dv : ∀ t, Differentiable ℝ (v t))
    (hv : Ball c (k + 1) a (c.wall.shade • atPositions v s.base) A)
    (hg : Ball c k a (c.wall.shade • atPositions (dx v) s.base) A) :
    PlusBall c k a (c.wall.lens • atPositions v s.base) (p.a 881.3 * A) :=
  s.taste_plus ha s.moves ((s.jac_base ha).weaken (by spend [])) dv hv hg

end Stage

end Stage

/-!
## Wall parcels and cofactor algebra
-/

section Parcel

variable [CompleteSpace E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

/-! Matrix fields for the feedback formula. -/

def tp (m : Film M3) : Film M3 := fun t x => transp (m t x)
def lin (m : Film M3) : Film M3 := fun t x => linAdj (m t x)
def quad (m : Film M3) : Film M3 := fun t x => adjug (m t x)
def corr (m : Film M3) : Film M3 := lin m + quad m
def tilt (m : Film M3) : Film M3 := corr m - tp m

theorem corr_cofac (m t x) : corr m t x = cofac (m t x) := linAdj_add _

/-- A field in the soft ball supported through the wall. -/
structure Parcel (s : Stage c k) (a : Slot) (f : Film E) (A : ℝ) : Prop where
  ok : a.Ok
  ball : Ball c k a f A
  here : c.wall.Here f

namespace Parcel

variable {f g : Film E}

omit [p.Ready] [CompleteSpace E] in
theorem nonneg (h : Parcel s a f A) : 0 ≤ A := h.ball.nonneg

omit [p.Ready] in
theorem good (h : Parcel s a f A) : Good f := h.ball.good s.ok

omit [p.Ready] in
theorem test (h : Parcel s a f A) (t) : Test (f t) := here_test h.here h.good t

omit [p.Ready] [CompleteSpace E] in
theorem weaken (h : Parcel s a f A) (he : A ≤ B) : Parcel s a f B :=
  ⟨h.ok, h.ball.weaken he, h.here⟩

omit [p.Ready] [CompleteSpace E] in
theorem congr (h : Parcel s a f A) (he : ∀ t x, g t x = f t x) : Parcel s a g A :=
  (funext fun t => funext (he t) : g = f) ▸ h

omit [CompleteSpace E] in
theorem slot (h : Parcel s a f A) (hb : b.Ok) (hab : a ≤ b) : Parcel s b f A :=
  ⟨hb, h.ball.slot s.ok hab, h.here⟩

omit [p.Ready] [CompleteSpace E] in
theorem add (h : Parcel s a f A) (g' : Parcel s a g B) : Parcel s a (f + g) (A + B) :=
  ⟨h.ok, h.ball.add g'.ball, h.here.add g'.here⟩

omit [p.Ready] in
theorem sub (h : Parcel s a f A) (g' : Parcel s a g B) : Parcel s a (f - g) (A + B) :=
  ⟨h.ok, h.ball.sub g'.ball, h.here.sub g'.here⟩

variable {m n : Film M3} {u : Film R3}

theorem act (h : Parcel s a m A) (g : Ball c k a u B) :
    Parcel s a (applyTo m u) (p.a 880.15 * (A * B)) :=
  ⟨h.ok, h.ball.clm g s.ok h.ok s.lo, h.here.of_imp (fun t x hx => by simp [applyTo, hx])⟩

theorem actOn (g : Parcel s a u B) (h : Ball c k a m A) :
    Parcel s a (applyTo m u) (p.a 880.15 * (A * B)) :=
  ⟨g.ok, h.clm g.ball s.ok g.ok s.lo, g.here.clm m⟩

theorem mul (h : Parcel s a m A) (g : Ball c k a n B) :
    Parcel s a (m * n) (p.a 880.15 * (A * B)) :=
  ⟨h.ok, h.ball.mat_mul g s.ok h.ok s.lo, h.here.of_imp (fun t x hx => by simp [hx])⟩

omit [p.Ready] in
theorem transp (h : Parcel s a m A) : Parcel s a (tp m) A :=
  ⟨h.ok, h.ball.transp, h.here.of_imp (fun t x hx => by rw [tp, hx, transp_zero])⟩

omit [p.Ready] in
theorem linear (h : Parcel s a m A) : Parcel s a (lin m) (6 * A) :=
  ⟨h.ok, h.ball.map_le _ linAdj_norm, h.here.of_imp (fun t x hx => by simp [lin, hx])⟩

def polar (m n : Film M3) : Film M3 := fun t x => adjug₃CLM ℝ (m t x) (n t x)

theorem product (h : Parcel s a m A) (g : Parcel s a n B) :
    Parcel s a (polar m n) (p.a 880.17 * A * B) :=
  ⟨h.ok, (h.ball.bilin_le (adjug₃CLM ℝ) g.ball s.ok h.ok s.lo norm_adjug₃CLM_le).weaken
    (by spend [h.nonneg, g.nonneg]), h.here.of_imp (fun t x hx => by simp [polar, hx])⟩

theorem product_eq (m) : polar m m = quad m := by funext t x; simp [polar, quad]

theorem correction (h : Parcel s a m A) (g : Parcel s a m 1) :
    Parcel s a (corr m) (p.a 880.2 * A) := by
  rw [corr, ← product_eq]
  exact (h.linear.add (h.product g)).weaken (by spend [h.nonneg])

theorem tilted (h : Parcel s a m A) (g : Parcel s a m 1) :
    Parcel s a (tilt m) (p.a 880.21 * A) :=
  ((h.correction g).sub h.transp).weaken (by spend [h.nonneg])

theorem determinant (h : Parcel s a m (p.a 883)⁻¹) (t x) : 1 / 2 ≤ (1 + m t x).det := by
  have hc := h.correction (h.weaken (by spend []))
  have d : ‖m t x + corr m t x + m t x * corr m t x‖ ≤ 1 / 2 :=
    ((((h.add hc).add (h.mul hc.ball)).ball.strong s.ok h.ok s.lo).norm_le t x).trans
      (by spend [])
  have eq : m t x + corr m t x + m t x * corr m t x = ((1 + m t x).det - 1) • (1 : M3) := by
    rw [corr_cofac, cofac, sub_smul, ← mul_adjug, one_smul, add_mul, mul_sub, one_mul, mul_one]
    abel
  rw [eq, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at d
  linarith only [(abs_le.mp d).1]

end Parcel

end Parcel

/-!
## Moved configurations
-/

section Pose

variable [CompleteSpace E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

variable {X Y : Film R3} {d : ℝ}

def ij (X : Film R3) : Film M3 := fun t x => (dx X t x).inverse
/-- Inverse Jacobian shaded. -/
def cap (c : Camera p) (X : Film R3) := c.wall.shade • ij X
/-- Derivative correction for the change of configuration, `DX (DY)⁻¹ − 1`. -/
def changeOf (X Y : Film R3) := (dx X - dx Y) * ij Y

/-- Configurations in a small plus-ball around the base, at slot a. -/
structure Pose (s : Stage c k) (a : Slot) (X : Film R3) : Prop where
  ok : a.Ok
  here : c.wall.Here (X - s.base)
  bound : PlusBall c k a (X - s.base) (p.a 883.9)⁻¹

/-- Two configurations with a price for their difference. -/
structure Duo (s : Stage c k) (a : Slot) (X Y : Film R3) (d : ℝ) : Prop where
  left : Pose s a X
  right : Pose s a Y
  pay : PlusBall c k a (X - Y) d

theorem Stage.pose (s : Stage c k) (ha : a.Ok) : Pose s a s.base := by
  refine ⟨ha, ?_, ?_⟩
  · rw [sub_self]; exact .zero
  · rw [sub_self]; exact PlusBall.zero.weaken (by spend [])

theorem Stage.cap_base (s : Stage c k) (ha : a.Ok) : Ball c k a (cap c s.base) (p.a 881.15) :=
  (s.sup.sh_inv.order s.limit).slot s.ok ha.zero_le

theorem Pose.around (hx : Pose s a X) : Duo s a X s.base (p.a 883.9)⁻¹ :=
  ⟨hx, s.pose hx.ok, hx.bound⟩

theorem Pose.pair (hx : Pose s a X) (hy : Pose s a Y) : Duo s a X Y (p.a 883.8)⁻¹ := by
  refine ⟨hx, hy, ?_⟩
  rw [← sub_sub_sub_cancel_right X Y s.base]
  exact (hx.bound.sub hy.bound s.ok).weaken (by spend [])

theorem Pose.slot (hx : Pose s a X) (hb : b.Ok) (hab : a ≤ b) : Pose s b X :=
  ⟨hb, hx.here, hx.bound.slot s.ok hab⟩

theorem Pose.good (hx : Pose s a X) : Good X := by
  simpa using (hx.bound.good s.ok).add s.moves.good

theorem ij_mul (hy : Moves Y) : ij Y * dx Y = 1 := by
  funext t x
  exact (hy.isInvertible t x).inverse_comp_self

theorem mul_ij (hy : Moves Y) : dx Y * ij Y = 1 := by
  funext t x
  exact (hy.isInvertible t x).self_comp_inverse

theorem changeOf_eq (hy : Moves Y) (X) : 1 + changeOf X Y = dx X * ij Y := by
  rw [changeOf, sub_mul, mul_ij hy, add_sub_cancel]

theorem ij_diff (hx : Moves X) (hy : Moves Y) : ij X - ij Y = -(ij X * changeOf X Y) := by
  rw [changeOf, sub_mul, mul_ij hy, mul_sub, ← mul_assoc, ij_mul hx, one_mul, mul_one, neg_sub]

omit [p.Ready] in
theorem cap_diff (hx : Moves X) (hy : Moves Y) : cap c X - cap c Y = -(cap c X * changeOf X Y) := by
  funext t x
  have e := congrFun (congrFun (ij_diff hx hy) t) x
  simp only [cap, Pi.smul_apply', Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] at *
  rw [← smul_sub, e, smul_neg, smul_mul_assoc]

omit [p.Ready] [CompleteSpace E] in
theorem shade_here (hc : c.Ok) {f : Film E} (h : c.wall.Here f) : c.wall.shade • f = f :=
  (h.weaken hc.wall_pos (by norm_num)).shutter hc.wall_pos (by norm_num)

namespace Duo

omit [p.Ready] in
theorem nonneg (h : Duo s a X Y d) : 0 ≤ d := h.pay.nonneg

omit [p.Ready] in
theorem ok (h : Duo s a X Y d) : a.Ok := h.left.ok

theorem slot (h : Duo s a X Y d) (hb : b.Ok) (hab : a ≤ b) : Duo s b X Y d :=
  ⟨h.left.slot hb hab, h.right.slot hb hab, h.pay.slot s.ok hab⟩

omit [p.Ready] in
theorem here (h : Duo s a X Y d) : c.wall.Here (X - Y) := by
  rw [← sub_sub_sub_cancel_right X Y s.base]
  exact h.left.here.sub h.right.here

theorem der_diff (h : Duo s a X Y d) : dx (X - Y) = dx X - dx Y := by
  funext t x
  exact fderiv_sub (h.left.good.diff t x) (h.right.good.diff t x)

theorem derivative (h : Duo s a X Y d) : Parcel s a (dx X - dx Y) d := by
  rw [← h.der_diff]
  exact ⟨h.ok, h.pay.grad, h.here.fderiv⟩

theorem derivative_mul (h : Duo s a X Y d) {Z} (hz : Ball c k a (cap c Z) B) :
    Parcel s a ((dx X - dx Y) * ij Z) (p.a 880.15 * (d * B)) := by
  rw [← shade_here s.ok h.derivative.here, smul_mul_assoc, ← mul_smul_comm]
  exact h.derivative.mul hz

end Duo

namespace Pose

private theorem change_base (hx : Pose s a X) :
    Parcel s a (changeOf X s.base) (p.a 883)⁻¹ :=
  (hx.around.derivative_mul (s.cap_base hx.ok)).weaken (by spend [])

theorem moves (hx : Pose s a X) : Moves X where
  good := hx.good
  outer := by
    obtain ⟨r, hr⟩ := s.moves.outer
    exact ⟨max r _, fun t x h =>
      (sub_eq_zero.mp (hx.here t _ (max_lt_iff.mp h).2)).trans (hr t x (max_lt_iff.mp h).1)⟩
  pos := by
    obtain ⟨ε, hε, hd⟩ := s.moves.pos
    have e : (1 + changeOf X s.base) * dx s.base = dx X := by
      rw [changeOf_eq s.moves, mul_assoc, ij_mul s.moves, mul_one]
    refine ⟨1 / 2 * ε, by positivity, fun t x => ?_⟩
    change _ ≤ (dx X t x).det
    rw [← e, Pi.mul_apply, Pi.mul_apply, mat_det_mul]
    have d := hx.change_base.determinant t x
    exact mul_le_mul d (hd t x) hε.le ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans d)

theorem inv (hx : Pose s a X) : Ball c k a (cap c X) (p.a 881.2) := by
  have hd : Good (cap c X) := (Wall.shutter_good ..).smul hx.moves.good_inverse_jac
  obtain ⟨_, hs⟩ := hd.strong (isCompact_closedBall ..)
    (((Wall.shade_kept s.ok.wall_pos).smul (ij X)).support) p k
  refine Ball.absorb (A := p.a 881.15) hs (fun M h => ?_) (by spend [])
  have h₁ := h.mat_mul hx.change_base.ball s.ok hx.ok s.lo
  rw [show cap c X = cap c s.base - cap c X * changeOf X s.base from by
    rw [sub_eq_add_neg, add_comm, ← sub_eq_iff_eq_add, cap_diff hx.moves s.moves]]
  exact ((s.cap_base hx.ok).sub h₁).weaken (add_le_add le_rfl (by spend [h.nonneg]))

end Pose

namespace Duo

theorem change (h : Duo s a X Y d) : Parcel s a (changeOf X Y) (p.a 881.21 * d) :=
  (h.derivative_mul h.right.inv).weaken (by spend [h.nonneg])

theorem crude (h : Duo s a X Y d) : Parcel s a (changeOf X Y) 1 :=
  (h.left.pair h.right).change.weaken (by spend [])

theorem inv_diff (h : Duo s a X Y d) :
    Ball c k a (cap c X - cap c Y) (p.a 881.3 * d) := by
  rw [cap_diff h.left.moves h.right.moves]
  exact (h.left.inv.mat_mul h.change.ball s.ok h.ok s.lo).neg.weaken (by spend [h.nonneg])

end Duo

theorem Stage.standard (s : Stage c k) (ha : a.Ok) : Pose s a s.nominal :=
  ⟨ha, s.sup.here,
    ((s.sup.difference.order s.limit).slot s.ok ha.zero_le).weaken (by spend [])⟩

theorem Stage.posed (s : Stage c k) (ha : a.Ok)
    (h : Displacement c k a s.nominal X d) : Pose s a X := by
  have bound : PlusBall c k a (s.nominal - s.base) (p.a 884)⁻¹ :=
    (s.sup.difference.order s.limit).slot s.ok ha.zero_le
  refine ⟨ha, ?_, ?_⟩
  · rw [← sub_add_sub_cancel X s.nominal s.base]
    exact h.here.add s.sup.here
  · rw [← sub_add_sub_cancel X s.nominal s.base]
    exact (h.bound.add bound s.ok).weaken (by spend [h.bound.nonneg, h.small])

theorem Stage.duo (s : Stage c k) (ha : a.Ok)
    (h : Displacement c k a s.nominal X d) : Duo s a X s.nominal d :=
  ⟨s.posed ha h, s.standard ha, h.bound⟩

end Pose

/-!
## Absorption with finite wall margins
-/

section Gap

variable [CompleteSpace E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

def rounds (p : CostBounds) := ⌈p.S ^ 2⌉₊

theorem rounds_pos (p : CostBounds) [p.Ready] : 0 < rounds p := Nat.ceil_pos.mpr (by spend [])

theorem rounds_small (p : CostBounds) [p.Ready] : (rounds p : ℝ) ≤ p.S ^ 3 :=
  (Nat.ceil_lt_add_one (show 0 ≤ p.S ^ 2 by spend [])).le.trans (by spend [])

/-- Fee schedule for the absorption argument and ambient induction. -/
def fee (p : CostBounds) (A B : ℝ) (i : ℕ) := 2 * A + Real.exp (-(i : ℝ)) * (p.x 1.2 * B)

theorem fee_zero (p : CostBounds) (ha : 0 ≤ A) (B) : p.x 1.2 * B ≤ fee p A B 0 := by
  simp [fee, ha]

theorem fee_step (p : CostBounds) [p.Ready] (ha : 0 ≤ A) (hb : 0 ≤ B) (i) :
    A + fee p A B i / 8 ≤ fee p A B (i + 1) := by
  have hl : 1 / 8 ≤ Real.exp (-1) := by
    have h := mul_self_le_mul_self (by norm_num) (Real.add_one_le_exp (-(1 / 2)))
    rw [← Real.exp_add] at h
    norm_num at h
    linarith
  simp only [fee, Nat.cast_add, Nat.cast_one, neg_add, Real.exp_add]
  linarith only [ha, mul_le_mul_of_nonneg_right hl
    (show 0 ≤ Real.exp (-(i : ℝ)) * (p.x 1.2 * B) from
      mul_nonneg (Real.exp_pos _).le (by spend [hb]))]

theorem fee_last (p : CostBounds) [p.Ready] (A) (hb : 0 ≤ B) :
    fee p A B (rounds p) ≤ 2 * A + B / 2 := by
  have h : Real.exp (-(rounds p : ℝ)) ≤ (p.x 2)⁻¹ := by
    rw [CostBounds.Ready.x_eq, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    spend [show p.S ^ 2 ≤ (rounds p : ℝ) from Nat.le_ceil _]
  exact add_le_add le_rfl (by spend [hb, h, (Real.exp_pos (-(rounds p : ℝ))).le])

/-- Enough room for n steps in loss slots. -/
structure Path (p : CostBounds) (a b : Slot) (n : ℕ) : Prop where
  src : a.Ok
  dst : b.Ok
  le : a ≤ b
  room : a.loss + (n : ℝ) * (8 * p.tick) ≤ b.loss

/-- Enough room for n applications of the absorption argument. -/
abbrev Gap (p : CostBounds) (a b : Slot) (n : ℕ) := Path p a b (n * rounds p)

variable {n m : ℕ}

theorem Path.weaken (h : Path p a b n) (hm : m ≤ n) : Path p a b m :=
  { h with room := (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (by spend []))).trans h.room }

omit [p.Ready] in
theorem Path.hop (h : Path p a b 1) :
    a.loss + 8 * p.tick ≤ b.loss := by simpa using h.room

theorem Path.split (h : Path p a b (n + m)) :
    ∃ d, Path p a d n ∧ Path p d b m := by
  let d := {a with loss := a.loss + (n : ℝ) * (8 * p.tick)}
  have lo : a.loss ≤ d.loss :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by spend []))
  have hi : d.loss ≤ b.loss := (h.weaken (Nat.le_add_right n m)).room
  have ok : d.Ok := ⟨h.src.1.trans lo, hi.trans h.dst.2⟩
  exact ⟨d, ⟨h.src, ok, ⟨le_rfl, lo⟩, le_rfl⟩, ok, h.dst, ⟨h.le.1, hi⟩,
    by simpa [d, add_mul, ← add_assoc] using h.room⟩

theorem Gap.shorter (h : Gap p a b n) (hm : m ≤ n) : Gap p a b m :=
  h.weaken (Nat.mul_le_mul_right _ hm)

theorem Gap.step (h : Gap p a b 1) : Path p a b 1 :=
  h.weaken (by rw [one_mul]; exact rounds_pos p)

theorem Gap.cut (h : Gap p a b n) (i j : ℕ) (hn : i + j ≤ n := by decide) :
    ∃ d, Gap p a d i ∧ Gap p d b j :=
  Path.split (by rw [← add_mul]; exact h.shorter hn)

theorem gap_five (ha : a.Ok) (hb : b.Ok) (hle : a ≤ b)
    (h : a.loss + (p.S ^ 20)⁻¹ ≤ b.loss) : Gap p a b 5 :=
  ⟨ha, hb, hle, (add_le_add le_rfl (by
    push_cast; spend [rounds_small p, Nat.cast_nonneg (α := ℝ) (rounds p)])).trans h⟩

/-- Pay for feedback that both contracts and consumes some of the margin.
To repay at a lower slot, one can always use the bad atom — expensive,
but it may be paid back in a fixed number of steps. -/
theorem Stage.absorb (s : Stage c k) (gap : Gap p a b 1)
    {f : Film E} (hf : Strong p k f B)
    (ha : 0 < A)
    (step : ∀ {d e}, a ≤ d → Path p d e 1 →
      ∀ {R}, Ball c k d f R → Ball c k e f (A + R / 8)) :
    Ball c k b f (5 * A) := by
  refine Ball.absorb (A := 2 * A) hf (fun R h => ?_) (by linarith)
  have aux (n) {d} (hd : Path p a d n) : Ball c k d f (fee p A R n) := by
    induction n generalizing d with
    | zero =>
      refine Ball.weaken ?_ (fee_zero p ha.le R)
      exact .bad ((h.strong s.ok gap.dst s.lo).weaken (by spend [h.nonneg, hd.dst.le_eps p]))
    | succ n ih =>
      obtain ⟨e, l, r⟩ := Path.split (n := n) (m := 1) hd
      exact (step l.le r (ih l)).weaken (fee_step p ha.le h.nonneg n)
  refine (aux (rounds p) ?_).weaken (fee_last p A h.nonneg)
  simpa [Gap] using gap

end Gap

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
