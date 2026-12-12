import OAI.Geometry.ExoticSphere.SeparatingCollar
import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.BallOperations.UnaryComposition

/-!
A split pair of inputs can be placed in an ambient ball to compare its evaluation with the two
half-ball evaluations.
-/

/-! ## Existence of a place to run the ball theorems -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open ArityExtension SeparatingCut

theorem metrizableSpace (w : Ambient) : TopologicalSpace.MetrizableSpace w.X :=
  Manifold.metrizableSpace (𝓡 4) w.X

variable {S : Ambient}

private theorem exists_positive_chart (x : S.X) (V : Set S.X) (u : IsOpen V) (k : x ∈ V) :
    ∃ c : Manifold.SmoothChart AmbientSpace S.X, x ∈ c.source ∧ c.source ⊆ V ∧
      S.orientation.PreservesOrientation ℬ c := by
 let g := ofChartAt AmbientSpace S.X x; have a : x ∈ g.source := mem_ofChartAt_source ..
 obtain ⟨d, h⟩ := exists_negative_det AmbientSpace
 have h :
     ∃ c : Manifold.SmoothChart AmbientSpace S.X, x ∈ c.source ∧ S.orientation.positive c x := by
   by_cases v : S.orientation.positive g x
   · exact ⟨_, a, v⟩
   exact ⟨g.trans (ofLinearEquiv d), ⟨a, trivial⟩,
       (S.orientation.positive_trans_negative_det_iff g x a d h).mpr v⟩
 obtain ⟨c, i, s⟩ := h
 obtain ⟨W, t, e, m⟩ := mem_nhds_iff.mp ((S.orientation.local_const c x i).mono fun _ h => h.mpr s)
 let f := c.restrSource (V ∩ W) (u.inter e)
 exact ⟨f, ⟨i, k, m⟩, fun x i => i.2.1, S.orientation.chart_preservesOrientation f
     (fun x u => (S.orientation.positive_congr u.1 u (EventuallyEq.refl ..)).1 (t u.2.2))⟩

private lemma exists_ball_in (U : Set S.X) (p : IsOpen U) (x : S.X) (i : x ∈ U) :
    ∃ B : EmbeddedBall S.orientation, B.body ⊆ U ∧ x ∈ B.inside := by
 obtain ⟨c, d, f, qg⟩ := exists_positive_chart x U p i
 let g := (ProductCharts.translate AmbientSpace (c x)).toPartialDiffeomorph
 have t : ℬ.PreservesOrientation ℬ g := ℬ.chart_preservesOrientation _ (fun t i => by
   change 0 < (g.tangent _).det; rw [tangent, mfderiv_eq_fderiv, show (g : AmbientSpace→AmbientSpace) = (fun y => id y+c x) from rfl, fderiv_add_const, fderiv_id, show (ContinuousLinearMap.id ℝ AmbientSpace).det = 1 from LinearMap.det_id]; norm_num)
 let P := g.trans c.symm; have o : g 0 = c x := zero_add _; have q : 0 ∈ P.source := ⟨trivial, (show g (0 : AmbientSpace) ∈ c.target from o.symm ▸ c.mem_target d)⟩
 obtain ⟨ε, a, h⟩ := Metric.mem_nhds_iff.mp (P.open_source.mem_nhds q)
 obtain ⟨s, p, j⟩ := exists_between a
 have k : (roundPort (Real.log s)).body ⊆ P.source:= by rw [body_roundPort,Real.exp_log p]; exact (Metric.closedBall_subset_ball j).trans h
 let B :=
   (roundPort (Real.log s)).place P (ℬ.preservesOrientation_comp t
       (S.orientation.preservesOrientation_symm qg)) k
 refine ⟨B, fun x p => ?_, ⟨0, by simp [disk], ?_⟩⟩
 · obtain ⟨y, k, rfl⟩ := p; exact f (c.symm.mem_target (B.disk_subset_source k).2.2)
 change c.symm (g ((roundPort _).chart 0)) = x
 simp only [roundPort_apply, radialDilation_apply, smul_zero, o, c.symm_apply_apply d]

structure TestManifold where
  cut : Ambient
  embedding : AmbientBall cut

open ExoticSphere.Cap

theorem exists_testManifold {H : BallOperations} (i : Reparametrization.PreservesIdentity H) :
    Nonempty TestManifold := by
  let S := Collar.stage i
  let y : S.X := tube.chart ((1, 1), 0)
  let ⟨f, _, _⟩ := exists_ball_in univ isOpen_univ y (mem_univ _)
  exact ⟨S, f⟩

variable {V : GradedSpaces}

def testManifold (m : Axioms.LowArityOperations V) :=
  Classical.choice (exists_testManifold m.unary_reparam_id)

end

end OAI.Geometry.Skein.BallOperations

/-! Split (strict half-space negative goes first). -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms ArityExtension
variable {q : ArityExtension.Normal} {H : BallOperations} {K A B : FramedLink}

/-- Actual split two-input operation, negative side first. -/
structure SplitPair (d : DiskReading.Filling H K) (q : ArityExtension.Normal)
    (a : DiskReading.Filling H A) (b : DiskReading.Filling H B) (s u : Slot H) : Prop where
  inputs : d.holes=[s, u]
  left : OnOneSide q s.port
  right : OnOneSide (-q) u.port
  avoidsPlane : ∀ x ∈ closedDisk 4, x ∈ d.sheet.support → q x ≠ 0
  left_input : a.holes = [s]
  right_input : b.holes = [u]
  left_frame : ∀ x ∈ closedDisk 4, a.sheet.frame x =
    if q x < 0 then d.sheet.frame x else 0
  right_frame : ∀ x ∈ closedDisk 4, b.sheet.frame x =
    if (-q) x < 0 then d.sheet.frame x else 0

namespace SplitPair

lemma originalFilling {r : EvaluationChange H}
    {d : DiskReading.Filling r.ballOperations K} {a : DiskReading.Filling r.ballOperations A}
    {b : DiskReading.Filling r.ballOperations B} {s u : Slot r.ballOperations}
    (i : SplitPair d q a b s u) :
    SplitPair (r.originalFilling d) q (r.originalFilling a) (r.originalFilling b) (r.originalSlot s)
      (r.originalSlot u) where
  inputs := by rw [r.holes_originalFilling,i.inputs]; rfl
  left := i.left
  right := i.right
  avoidsPlane := i.avoidsPlane
  left_input := by rw[r.holes_originalFilling,i.left_input];rfl
  right_input := by rw[r.holes_originalFilling,i.right_input];rfl
  left_frame := i.left_frame
  right_frame := i.right_frame

open SeparatingCut
variable {S : Ambient} (f : AmbientBall S)

lemma image_subset_half {s : DiskReading.Slot S.ballData} (h : InsideDisk s.port)
    (i : Axioms.OnOneSide q s.port) :
    (pushSlot f s).port.body ⊆ negativeHalf f q := by
  rw [← (CorrespondingSlot.pushSlot (u := s) h).image_body]
  rintro _ ⟨x, y, rfl⟩
  exact ⟨⟨_,h y,rfl⟩, by rw [mem_ofPred_eq, LowArity.signedHeight_apply (Metric.ball_subset_closedBall (h y))]
                         exact i _ y⟩

variable {d : DiskReading.Filling S.ballData K} {a : DiskReading.Filling S.ballData
    (negativeLink q K)} {b : DiskReading.Filling S.ballData (negativeLink (-q) K)}
    {s u : DiskReading.Slot S.ballData}
    (i : SplitPair d q a b s u)
include i

theorem cleanSplit :
    SeparatedPair (pushFilling f d) (pushSlot f s) (pushSlot f u) q := by
  refine ⟨by rw[show (pushFilling f d).slots=d.holes.map (pushSlot f) from rfl,i.inputs];rfl,
    image_subset_half f (d.valid.fits s (by simp[i.inputs])) i.left,
    image_subset_half f (d.valid.fits u (by simp[i.inputs])) i.right,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨⟨x, k, rfl⟩, w⟩ z
  exact i.avoidsPlane x k (((corresponds_pushFilling f d).mem_support_iff k).mpr z)
    ((LowArity.signedHeight_apply k).symm.trans w)

omit i in
private lemma realizes_part {t : ArityExtension.Normal} (p : DiskReading.Filling S.ballData
      (negativeLink t K))
    {l m : List (SeparatingCut.Slot S)} (h : HalfSplit (pushFilling f d) t l m)
    (pair : ∀ x ∈ closedDisk 4, p.sheet.frame x =
      if t x < 0 then d.sheet.frame x else 0)
    (r : (pushFilling f p).slots = l) :
    CorrespondingFilling h.negativeFilling p := by
  refine ⟨r ▸ (corresponds_pushFilling f p).slots_match, ?_⟩
  intro x k
  rw[pair x k]
  change _ = ((negativeSheet (pushFilling f d).sheet f t).frame _).comp _
  rw [frame_negativeSheet _ (f.chart.mem_target (f.disk_subset_source k)),
      LowArity.signedHeight_apply k]
  split
  · exact (corresponds_pushFilling f d).pullback_frame x k
  · rfl

theorem realizes_left : CorrespondingFilling (i.cleanSplit f).halfSplit.negativeFilling a :=
  realizes_part f a _ i.left_frame (by
    rw[show (pushFilling f a).slots = a.holes.map (pushSlot f) from rfl, i.left_input];rfl)

theorem realizes_right : CorrespondingFilling (i.cleanSplit f).halfSplit.neg.negativeFilling b :=
  realizes_part f b _ i.right_frame (by
    rw [show (pushFilling f b).slots = b.holes.map (pushSlot f) from rfl, i.right_input];rfl)

end SplitPair

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
namespace BinaryDrawing
open LowArityDrawing (labeledUnary)
variable {L R K : FramedLink} (p : BinaryDrawing L R K)

lemma left_frame (x : AmbientSpace) :
    p.left.surface.frame x =
      if p.normal x < 0 then p.sheet.frame x else 0 := by
  split
  · rename_i h; exact (p.right_supported.sheet.by_left h).self_of_nhds.symm
  · rename_i h
    exact p.left.surface.frame_zero_off_support x fun v => h (p.left_supported.sheet _ v)

lemma splitPair (H : BallOperations) (i j : Bidegree) (x : H.Label L i) (y : H.Label R j) :
    SplitPair (p.labeledDrawing H i j x y).list p.normal
      (labeledUnary p.left H i x).list (labeledUnary p.right H j y).list
      ⟨p.left.ball 0, L, i, x⟩ ⟨p.right.ball 0, R, j, y⟩ :=
  ⟨rfl, p.left_supported.inputs 0, p.right_supported.inputs 0,
    fun x _ h => ((show x ∈ p.sheet.support from h) |> (p.support ▸ ·) :
        x ∈ p.left.surface.support ∪ p.right.surface.support).elim
      (fun h => (p.left_supported.sheet _ h).ne)
      (fun h => (pos_of_neg_neg (p.right_supported.sheet _ h)).ne'),
    rfl, rfl,
    fun x _ => p.left_frame x,
    fun z _ =>
      show p.right.surface.frame z = if (-p.normal) z < 0 then p.drawing.surface.frame z else 0
      from p.swap_sheet ▸ p.swap.left_frame z⟩

end BinaryDrawing

end

end OAI.Geometry.Skein.BallOperations
