import OAI.Geometry.Skein.CouponArray.VertexLabels
import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
Iterated radial contraction shrinks a disk into any prescribed neighborhood of its center. A family
of such contractions gives the shrinking homotopies used for placements.
-/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open CylinderMovie
open OAI.Topology.Prism (interval left right unit)

abbrev Interior := diskCylinder.inside.X

abbrev Axis := CouponArray.Plane × ℝ

def coords (x : Interior) : Axis := (x.1.val, x.2.val)

theorem embedded : IsEmbedding coords :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem reaches (v : Axis) : v ∈ range coords ↔ ‖v‖ < 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
  have i (x : CouponArray.Plane) : x ∈ Metric.ball (0 : CouponArray.Plane) 1 ↔ ‖x‖ < 1 :=
    by rw [Metric.mem_ball,dist_zero_right]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(i p.1.val).mp p.1.prop, p.2.prop⟩
  · rintro ⟨a, b, c⟩
    exact ⟨(⟨_, (i v.1).mpr a⟩, ⟨_, b, c⟩), rfl⟩

theorem norm_lt (x : Interior) : ‖coords x‖ < 1 := (reaches _).mp (mem_range_self ..)

def center : Interior := ((reaches 0).mpr (by norm_num)).choose

theorem center_zero : coords center = 0 := ((reaches 0).mpr (by norm_num)).choose_spec

theorem inner_compact {r : ℝ} (h : r < 1) :
    IsCompact {x : Interior | ‖coords x‖ ≤ r} := by
  apply embedded.isCompact_iff.mpr
  refine (congrArg IsCompact ?_).mp (isCompact_closedBall (0 : Axis) r)
  ext v
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun m => by
    obtain ⟨x, rfl⟩ := (reaches v).mpr (m.trans_lt h)
    exact ⟨x,m,rfl⟩, by rintro ⟨x,m,rfl⟩; exact m⟩

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

theorem unary_right {b c : Background h M} (f : Unary b c) :
    nest f (selfOp b) = f := by
  refine Insertion.ext ?_ ?_ rfl rfl
  · rintro ⟨⟩
    rw [nest_e]; rfl
  · funext ⟨⟩
    rw [nest_g]
    exact mul_one _

def iterateUnary {b : Background h M} (f : Unary b b) : ℕ → Unary b b
  | 0 => selfOp b
  | n+1 => nest f (iterateUnary f n)

theorem iterateUnary_id (b : Background h M) (n : ℕ) :
    iterateUnary (selfOp b) n = selfOp b := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iterateUnary,ih,unary_right]

theorem iterateUnary_plotSmooth {P : Topology.Prism} {b : P → Background h M}
    {f : ∀ p, Unary (b p) (b p)} (s : InsertionPlot f) (n : ℕ) :
    InsertionPlot (fun p => iterateUnary (f p) n) := by
  induction n with
  | zero => exact .unit () s.cod
  | succ n ih =>
    exact s.subst _ wholeSplitter (fun p _ => iterateUnary (f p) n) (fun _ => ih)

variable {c : Background h diskCylinder}

/-- A path of slot operations starting at identity, ending at central contraction. -/
structure ShrinkHomotopy (c : Background h diskCylinder) where
  op : interval → Unary c c
  plotSmooth : InsertionPlot op
  start : op 0 = selfOp c
  fixed (t) : ((op t).placements ()).f center = center
  finish (x) : coords (((op 1).placements ()).f x) = (1/2 : ℝ) • coords x

def HasShrinkHomotopies : Prop :=
  ∀ (h : PhaseMode) (c : Background h diskCylinder), Nonempty (DecoratedTangle c) →
    Nonempty (ShrinkHomotopy c)

namespace ShrinkHomotopy

abbrev pow (T : ShrinkHomotopy c) (n : ℕ) := iterateUnary (T.op 1) n

theorem pow_coords (T : ShrinkHomotopy c) (n : ℕ) (x) :
    coords (((T.pow n).placements ()).f x) = ((1/2 : ℝ)^n) • coords x := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ', mul_smul, ← ih, ← T.finish, pow, iterateUnary, nest_e]
    rfl

theorem compact (T : ShrinkHomotopy c) :
    IsCompact (closure (range ((T.op 1).placements ()).f)) := by
  have k := inner_compact (r := 1/2) (by norm_num)
  refine k.of_isClosed_subset isClosed_closure (closure_minimal ?_ k.isClosed)
  rintro _ ⟨x, rfl⟩
  show ‖coords _‖ ≤ _
  rw [T.finish, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith [norm_lt x]

theorem eventually_radius_subset (U : Set Interior) (m : U ∈ 𝓝 center) :
    ∀ᶠ n in atTop, {x : Interior | ‖coords x‖ < (1/2 : ℝ)^n} ⊆ U := by
  rw [embedded.nhds_eq_comap, center_zero, Filter.mem_comap] at m
  obtain ⟨V, hV, i⟩ := m
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp hV
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [e.eventually (gt_mem_nhds hr)] with n en x hx

  exact i (s (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hx en))

theorem pow_small (T : ShrinkHomotopy c) (n : ℕ) :
    range ((T.pow n).placements ()).f ⊆ {x : Interior | ‖coords x‖ < (1/2 : ℝ)^n} := by
  rintro _ ⟨x, rfl⟩
  show ‖coords _‖ < _
  rw [T.pow_coords, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_lt_of_lt_one_right (by positivity) (norm_lt x)

theorem small (T : ShrinkHomotopy c) {U : Set Interior} (m : U ∈ 𝓝 center) :
    ∀ᶠ n in atTop, range ((T.pow n).placements ()).f ⊆ U := by
  filter_upwards [eventually_radius_subset U m] with n e
  exact (T.pow_small n).trans e

end ShrinkHomotopy

structure ShrinkFamily {P : Topology.Prism} (c : P → Background h diskCylinder) where
  get (p) : ShrinkHomotopy (c p)
  plotSmooth : InsertionPlot (fun z : P.prod interval => (get (left z)).op (right z))
  rect : CouponArray.Rectangular (fun z : P.prod interval => ((get (left z)).op (right z)).placements ())

def HasShrinkFamilies : Prop :=
  ∀ {P : Topology.Prism} {c : P → Background .bare diskCylinder}, BackgroundPlot c →
    (∀ p, Nonempty (DecoratedTangle (c p))) →
    Nonempty (ShrinkFamily c)

theorem HasShrinkFamilies.gives (k : HasShrinkFamilies) (s : Background .bare diskCylinder)
    (m : Nonempty (DecoratedTangle s)) :
    Nonempty (ShrinkHomotopy s) := by
  obtain ⟨T⟩ := k (P := unit) (.const s) (fun _ => m)
  exact ⟨T.get unit.point⟩

end

end OAI.Geometry.Skein.FramedDisk
