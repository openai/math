import OAI.Geometry.Skein.BallOperations.Extension
import OAI.Geometry.Skein.BallOperations.SplitDrawings

/-!
An inductive evaluation relation describes the extended ball operations by composition, splitting,
permutations and linearity.
-/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

variable {K L R : FramedLink} {H : BallOperations}
namespace BallChart

lemma forall₂_mono_on_mem {α β : Type*} {u v : α → β → Prop} {l r}
    (w : List.Forall₂ u l r)
    (d : ∀ a ∈ l, ∀ b ∈ r, u a b → v a b) :
    List.Forall₂ v l r :=
  List.forall₂_iff_get.mpr
    ⟨w.length_eq, fun n i j =>
      d _ (List.get_mem l ⟨n, i⟩) _ (List.get_mem r ⟨n, j⟩)
        ((List.forall₂_iff_get.mp w).2 n i j)⟩

variable {b : BallChart}

lemma image_bodies {l r : List (Slot H)} (p : List.Forall₂ b.RelatesInputs l r) :
    b.chart '' holeBodies l = holeBodies r ∧ b.chart '' slotInteriors l = slotInteriors r := by
  induction p with
  | nil=> simp [holeBodies,slotInteriors]
  | cons h _ ih =>
    obtain ⟨z⟩ := h
    rw [Decomposition.bodies_cons, Decomposition.interiors_cons, Decomposition.bodies_cons,
        Decomposition.interiors_cons, image_union, image_union,
      ih.1, ih.2,
      ← EmbeddedBall.place_body _ _ b.preserves_orientation z.subset_source,
      ← EmbeddedBall.place_inside _ _ b.preserves_orientation z.subset_source,
      z.compatible.body, z.compatible.inside]
    exact ⟨rfl, rfl⟩

variable {c : LinkEquiv L R} {s : DiskReading.Filling H L} {t : DiskReading.Filling H R}
  (p : b.TransportsScript c s t)
  {B : AmbientBall} (v : Within B K s.holes [] s)

include p
lemma frame_pushforward {x} (i : x ∈ closedDisk 4 \ slotInteriors s.holes) :
    t.sheet.frame (b.chart x) = (s.sheet.pushforward b.chart).frame (b.chart x) := by
  ext v : 1
  obtain ⟨w, rfl⟩ := (b.chart.tangentIso (b.disk_subset_source i.1)).surjective v
  exact (DFunLike.congr_fun (p.frame _ i) w).trans (s.sheet.pushforward_frame_apply _
      (b.disk_subset_source i.1) w).symm

include v

def pushBall : AmbientBall := B.place b.chart b.preserves_orientation
  ((v.in_disk.trans Metric.ball_subset_closedBall).trans b.disk_subset_source)

lemma push_enclosure : Within (pushBall (b := b) v) K t.holes [] t := by
  have m : B.body ⊆ b.chart.source :=
    (v.in_disk.trans Metric.ball_subset_closedBall).trans b.disk_subset_source
  refine ⟨?_, by simp, ?_, by simp [holeBodies], ?_⟩
  · exact (EmbeddedBall.place_body B _ b.preserves_orientation m).symm ▸
      ((image_mono v.in_disk).trans p.boundary.inside.subset)
  · rw [pushBall, EmbeddedBall.place_inside, ← (image_bodies p.inputs).1]
    exact image_mono v.holes_subset_inside
  intro z h
  rw [pushBall, EmbeddedBall.place_boundary] at h
  obtain ⟨z, y, rfl⟩ := h
  refine (b.chart.eventually_iff_comp (m (B.boundary_sub y))).mpr ?_
  have f : z ∉ holeBodies s.holes :=
    fun h => B.inside_disj_boundary.le_bot ⟨v.holes_subset_inside h, y⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (v.in_disk (B.boundary_sub y)),
    (Puncture.isClosed_holeBodies _).isOpen_compl.mem_nhds f, v.on_rim _ y]
    with x h j l
  have a := b.chart.map_source (b.disk_subset_source (Metric.ball_subset_closedBall h))
  change t.sheet.frame (b.chart x) = (K.cone.pushforward (B.chart.trans b.chart)).frame (b.chart x)
  rw [frame_pushforward p ⟨Metric.ball_subset_closedBall h,
        mt (fun q => Puncture.interiors_subset_bodies _ q) j⟩,
    ← FramedSubmanifold.pushforward_pushforward, FramedSubmanifold.pushforward_frame _ b.chart a, FramedSubmanifold.pushforward_frame _ b.chart a,
    b.chart.symm_apply_apply (b.disk_subset_source (Metric.ball_subset_closedBall h)), l]

variable (u : Within (pushBall (b := b) v) K t.holes [] t)
include u

omit p
private lemma reparam_pullbackInput {a j : Slot H} (ha : a ∈ s.holes) (hj : j ∈ t.holes)
    (h : b.InputMatch a j) :
    (Decomposition.pullbackInput B a).Reparam (Decomposition.pullbackInput
        (pushBall (b := b) v) j) := by
  rw [pullbackInput_eq B a (v.body_subset_target ha), pullbackInput_eq (pushBall (b := b) v) j
      (u.body_subset_target hj)]
  let Y :=
    j.port.place (pushBall (b := b) v).chart.symm (ℬ.preservesOrientation_symm
        (pushBall (b := b) v).preserves_orientation) (u.body_subset_target hj)
  refine ⟨h.reparam, ?_, congrArg (fun t : Slot H => t.rechart Y) h.label_eq⟩
  have l :
      EqOn ((pushBall (b := b) v).chart.symm ∘ b.chart) (B.chart.symm : AmbientSpace→AmbientSpace)
        a.port.body :=
    fun x w => congrArg B.chart.symm (b.chart.symm_apply_apply (h.subset_source w))
  refine ⟨?_, ?_, fun x => ?_⟩
  · simp only [Slot.rechart_port]; erw [EmbeddedBall.place_body, EmbeddedBall.place_body,
        ←h.compatible.body, EmbeddedBall.place_body]; rw [image_image]
    exact l.symm.image_eq
  · simp only [Slot.rechart_port]; erw [EmbeddedBall.place_inside, EmbeddedBall.place_inside,
        ←h.compatible.inside, EmbeddedBall.place_inside]; rw [image_image]
    exact (l.symm.mono a.port.inside_sub).image_eq
  change B.chart.symm (a.port.chart x.val) = (pushBall (b := b) v).chart.symm
    (j.port.chart (h.reparam.map x).val)
  rw [←h.compatible.boundary_eq x]
  exact l.symm (show a.port.chart x.val ∈ a.port.body from
    mem_image_of_mem _ (Metric.sphere_subset_closedBall x.prop))

include p

lemma restrictions_equivalent : v.restrictedDiagram.Reparam u.restrictedDiagram := by
  refine ⟨?_, fun x h => ?_⟩
  · rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]
    apply List.forall₂_map_left_iff.mpr ∘ List.forall₂_map_right_iff.mpr
    exact forall₂_mono_on_mem p.inputs fun _ i _ j ⟨z⟩ => reparam_pullbackInput v u i j z
  by_cases w : x ∈ disk 4
  swap; · exact ((v.restrictedDiagram.valid.outerCollar _ w).trans (u.restrictedDiagram.valid.outerCollar _ w).symm).self_of_nhds
  let i := Metric.ball_subset_closedBall w
  rw [(Decomposition.rim_frame v i).self_of_nhds, (Decomposition.rim_frame u i).self_of_nhds,
      s.sheet.pushforward_frame B.chart.symm (B.disk_subset_source i), t.sheet.pushforward_frame (pushBall (b := b) v).chart.symm
        ((pushBall (b := b) v).disk_subset_source i)]
  ext d : 1
  change s.sheet.frame (B.chart x) (B.chart.tangent x d) =
    t.sheet.frame (b.chart (B.chart x)) ((B.chart.trans b.chart).tangent x d)
  rw[tangent_trans _ _ ((pushBall (b := b) v).disk_subset_source i)]
  exact (DFunLike.congr_fun (p.frame _ ⟨Metric.ball_subset_closedBall
    (v.in_disk (mem_image_of_mem _ i)), mt (v.mem_holes_iff i).mp h⟩) _).symm

lemma reparam_parent (k : Reparametrization.PreservesIdentity H) {j} (x : H.Label K j) :
    b.TransportsScript c (Decomposition.insertParent v x) (Decomposition.insertParent u x) where
  boundary := p.boundary
  inputs := List.Forall₂.cons ⟨LinkEquiv.refl K,
      (v.in_disk.trans Metric.ball_subset_closedBall).trans b.disk_subset_source,
      ⟨rfl, rfl, fun _ => rfl⟩, congrArg (Slot.mk _ _ _) ((DFunLike.congr_fun (k K j) x).symm)
    ⟩ .nil
  frame x h := by
    have z : x ∉ B.inside :=
      (slotInteriors_one (Slot.mk B K _ _)) ▸ h.2
    have w : b.chart x ∉ (pushBall (b := b) v).inside := by
      rw[pushBall, EmbeddedBall.place_inside]
      rintro ⟨y, i, e⟩
      exact z (b.chart.injOn_source
        (b.disk_subset_source (Metric.ball_subset_closedBall (v.in_disk (B.inside_sub i)))) (b.disk_subset_source h.1) e ▸ i)
    change ((Decomposition.outerSheet u).frame (b.chart x)).comp _ =
      (Decomposition.outerSheet v).frame x
    rw[(Decomposition.outerSheet_exterior v _ z).self_of_nhds,
        (Decomposition.outerSheet_exterior u _ w).self_of_nhds]
    exact p.frame x ⟨h.1, mt (fun m => Decomposition.interiors_subset v m) z⟩

lemma reparam_evaluatedParent (k : Reparametrization.PreservesIdentity H) (g : HasEulerShift H)
    (σ : DiskReading.EvaluationLaws H) :
    b.TransportsScript c (Decomposition.insertParent v v.restrictedDiagram.label)
      (Decomposition.insertParent u u.restrictedDiagram.label) := by
  have a := restrictions_equivalent p v u
  have e := GradedPermutation.degree_reparam g a
  have w :=
    (GradedPermutation.include_eq_iff e v.restrictedDiagram.label u.restrictedDiagram.label).mp
      (σ.reparam a)
  have J : ∀ {i j} (f : i = j) (x : H.Label K i),
      Decomposition.insertParent u (GradedPermutation.castLabel f x) = Decomposition.insertParent u x :=
    fun f _ => by cases f; rfl
  erw [←w, J e v.restrictedDiagram.label]
  exact reparam_parent p v u k _

end BallChart

end

end OAI.Geometry.Skein.BallOperations

/-! Generic `Ambient` transport. Formulas on actual extract, pullback. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open SeparatingCut ArityExtension
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open ArityExtension.BallPullback BallIsotopy.EnclosingCut

noncomputable section

namespace LowArity
variable {S : Ambient} {L A : FramedLink} {f a : AmbientBall S} {s u : SeparatingCut.Slot S}
variable {q : Normal} {F : BallFilling f L} (h : SeparatedPair F s u q)
include h

lemma splitsAs :
    SplitsAs q (BallPullback.filling F)
      (BallPullback.filling h.halfSplit.negativeFilling)
        (BallPullback.filling h.halfSplit.neg.negativeFilling) := by
  have l :
      (BallPullback.filling h.halfSplit.negativeFilling).holes=[BallIsotopy.EnclosingCut.pullSlot f
          s] :=
    holes_filling _
  have r :
      (BallPullback.filling
          h.halfSplit.neg.negativeFilling).holes=[BallIsotopy.EnclosingCut.pullSlot f u] :=
    holes_filling _
  have neg {b : SeparatingCut.Slot S} {v : FramedLink} {q : Normal} (A : BallFilling f v)
      (h : A.slots = [b]) (e : b.port.body ⊆ negativeHalf f q) :
      Axioms.OnOneSide q (BallIsotopy.EnclosingCut.pullSlot f b).port := by
    obtain ⟨a, L, j, x⟩ := b
    have k := input_correspondence A h
    intro u t
    change u ∈ (pullBall f a).body at t
    have i : u ∈ closedDisk 4 := Metric.ball_subset_closedBall (k.insideDisk t)
    exact signedHeight_apply i (q := q) (f := f) ▸ (e (k.image_body ▸ mem_image_of_mem _ t)).2

  refine ⟨by rw [holes_filling,h.slots_eq,l,r];rfl,fun w j =>?_,fun w j => ?_,
    fun _ i => avoidsPlane _ h.halfSplit i,
    fun _ i => left_frame_extracted _ h.halfSplit i, fun _ i => left_frame_extracted _ h.halfSplit.neg i⟩
  · obtain rfl := List.mem_singleton.mp (l ▸ j)
    exact neg h.halfSplit.negativeFilling rfl h.first_negative
  obtain rfl := List.mem_singleton.mp (r ▸ j)
  exact neg h.halfSplit.neg.negativeFilling rfl h.second_positive

lemma rimSplit : RimSplit q L (negativeLink q L) (negativeLink (-q) L) :=
  let k := splitsAs h
  OrderedCut.rimSplit ⟨k.inputs, k.left, k.right, k.avoidsPlane⟩ h.normal_ne_zero

omit h

variable {r l : List (SeparatingCut.Slot S)} (v : SubballCut F r l a A)
include v
theorem substitution (x : S.ballData.Label A v.innerOperation.degree) :
    BallInsertion (BallPullback.filling (v.collapse _ x)) (BallPullback.filling F) v.innerOperation
      (pullBall f a) [] (l.map (BallIsotopy.EnclosingCut.pullSlot f)) x where
  collapsed_slots := by rw [holes_filling,v.slots_collapse];rfl
  expanded_slots := by rw[List.append_assoc];exact v.insertion.second
  frame_outside := by
    have w : (BallPullback.filling (v.collapse _ x)).sheet = v.collapsedFilling.sheet :=
      BallLawsUpTo.pullback_sheet_congr (v.sheet_collapse_congr _ _ rfl)
    rw[w]; exact v.insertion.unchange
  frame_inside := v.insertion.within

end LowArity

end

end OAI.Geometry.Skein.BallOperations

/-! ## Parallel rule on arbitrary-arity balls -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
open OAI.Geometry.Skein.SeparatingCut (koszulSign)
open OAI.Geometry.Skein.ArityExtension (EvaluationChange)

variable {V : GradedSpaces} {H : BallOperations} {K A B : FramedLink} {q : Axioms.Normal}

namespace Axioms.LowArityOperations.ValidExtension
variable {m : LowArityOperations V} {r : EvaluationChange m.unaryData}
  {d : DiskReading.Filling r.ballOperations K}
    {a : DiskReading.Filling r.ballOperations A} {b : DiskReading.Filling r.ballOperations B}
variable (g : m.ValidExtension r) (e : RimSplit q K A B) (p : SplitsAs q d a b)
include g e p

private lemma split_singletons (l : a.holes.length = 1) (h : b.holes.length = 1) :
    d.evaluation = e.product m.toSplitProduct a.evaluation b.evaluation := by
  obtain ⟨s,f⟩ : ∃ s, a.holes = [s] := (nil_or_singleton l.le).resolve_left fun h => by rw [h] at l; contradiction
  obtain ⟨u,j⟩ : ∃ s, b.holes = [s] := (nil_or_singleton h.le).resolve_left fun l => by rw [l] at h; contradiction
  exact g.evaluation_split e (s:=s) (u:=u) ⟨by rw[p.inputs,f,j];rfl,
    p.left s (by simp[f]), p.right u (by simp[j]), p.avoidsPlane, f,j,p.left_frame,p.right_frame⟩

private lemma split_with_right_singleton (h : b.holes.length = 1) :
    d.evaluation = e.product m.toSplitProduct a.evaluation b.evaluation := by
  obtain ⟨_, _, v, t, i, l⟩ := p.exists_reduction e.normal_ne_zero g.evaluationLaws
  rw [i, l]
  exact split_singletons g e v t h

private lemma split_with_left_singleton (l : a.holes.length = 1) :
    d.evaluation = e.product m.toSplitProduct a.evaluation b.evaluation := by
  have y :
      d.evaluation = koszulSign a.degree.1 b.degree.1 • (d.perm _ p.swapPerm.perm).evaluation :=
    g.evaluationLaws.exchange p.swapPerm rfl
  rw[y, split_with_right_singleton g e.swap p.swap l]
  exact (e.graded_swap _ (show V.HasDegree a.degree a.evaluation from V.hasDegree_include ..)
    (show V.HasDegree b.degree b.evaluation from V.hasDegree_include ..)).symm

theorem split_evaluation :
    d.evaluation = e.product m.toSplitProduct a.evaluation b.evaluation := by
  obtain ⟨_, _, v, t, i, l⟩ := p.exists_reduction e.normal_ne_zero g.evaluationLaws
  rw [i, l]
  exact split_with_left_singleton g e v t

end Axioms.LowArityOperations.ValidExtension

end

end OAI.Geometry.Skein.BallOperations

/-! The signed computations themselves as specifications. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (BallInsertion)
open _root_.OAI.Geometry.Skein.SeparatingCut (SignedPerm)

structure Generators where
  nullary {K} : NullaryDrawing K → Prop
  unary {L K} : UnaryDrawing L K → Prop

inductive EvaluatesTo {V : GradedSpaces} (m : LowArityOperations V) (e : Generators) :
    ∀ {K : FramedLink}, DiskReading.Filling m.unaryData K → V.Total K → Prop where

  | nullary {K} (d : NullaryDrawing K) :
      e.nullary d →
      EvaluatesTo m e (LowArityDrawing.labeledNullary d m.unaryData).list (m.nullaryValue d)
  | unary {L K} (d : UnaryDrawing L K) (i) (x) :
      e.unary d →
      EvaluatesTo m e (LowArityDrawing.labeledUnary d m.unaryData i x).list (m.unaryMap d (V.includeComponent _ _ x))
  | linear {K a b} {p s t : DiskReading.Filling m.unaryData K} {x y} :
      Filling.LinearAt a b p s t →
      EvaluatesTo m e s x → EvaluatesTo m e t y →
      EvaluatesTo m e p (a • x + b • y)

  | reparam {c : BallChart} {L K} {b : LinkEquiv L K}
      {p : DiskReading.Filling m.unaryData L} {g : DiskReading.Filling m.unaryData K} {x} :
      c.TransportsScript b p g →
      EvaluatesTo m e p x →
      EvaluatesTo m e g (m.reparam b x)
  /-- Compute after reorder, with sign (Koszul). -/
  | gradedPerm {K c} {p g : DiskReading.Filling m.unaryData K} {x} :
      SignedPerm DiskReading.Slot.h p.holes g.holes c → p.sheet = g.sheet →
      EvaluatesTo m e g x →
      EvaluatesTo m e p (c • x)

  /-- Evaluate in two groups. -/
  | parallel {q : Axioms.Normal} {K L R} (h : RimSplit q K L R)
      {d : DiskReading.Filling m.unaryData K} {a : DiskReading.Filling m.unaryData L} {b : DiskReading.Filling m.unaryData R} {x y} :
      SplitsAs q d a b →
      EvaluatesTo m e a x → EvaluatesTo m e b y →
      EvaluatesTo m e d (h.product m.toSplitProduct x y)
  /-- Evaluate by substitution (realized). All arities. -/
  | substitute {L K} {p g : DiskReading.Filling m.unaryData K} {u : DiskReading.IndexedFilling m.unaryData L}
      {c l r x} {y} :
      BallInsertion p g u c l r x →
      EvaluatesTo m e u.list (V.includeComponent L u.degree x) →
      EvaluatesTo m e p y →
      EvaluatesTo m e g y

variable {V : GradedSpaces} {m : LowArityOperations V} {e : Generators} {K : FramedLink}

def Computes (m : LowArityOperations V) (e : Generators) {n : ℕ} {l : Fin n → FramedLink}
    (d : BallDiagram l K) (i : Fin n → Bidegree)
    (x : ∀ j, V.Component (l j) (i j)) (y : V.Component K (outputDegree i (ballShift d))) : Prop :=
  EvaluatesTo m e (IndexedFilling.list ⟨_, _, _, d, x⟩) (V.includeComponent _ _ y)

def Generators.all : Generators :=
  ⟨fun _ => True, fun _ => True⟩

/-- Unary core already generates. -/
structure Generates (m : LowArityOperations V) (e : Generators) : Prop where
  nullary {K : FramedLink} (d : NullaryDrawing K) : EvaluatesTo m e (LowArityDrawing.labeledNullary d m.unaryData).list (m.nullaryValue d)
  unary {K L : FramedLink} (d : UnaryDrawing K L) (i x) : EvaluatesTo m e (LowArityDrawing.labeledUnary d m.unaryData i x).list
    (m.unaryMap d (V.includeComponent _ _ x))

lemma generates_all (m : LowArityOperations V) : Generates m .all :=
  ⟨fun d => .nullary d trivial, fun d i x => .unary d i x trivial⟩

end

end OAI.Geometry.Skein.BallOperations

/-! ## Whole-disk naturality follows -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

open Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (EvaluationChange)
variable {L R : FramedLink} {b : BallChart} {c : LinkEquiv L R}

lemma reparametrizes_originalFilling {H : BallOperations} {r : ArityExtension.EvaluationChange H}
    {s : DiskReading.Filling r.ballOperations L} {t : DiskReading.Filling r.ballOperations R}
    (p : b.TransportsScript c s t) :
    b.TransportsScript c (r.originalFilling s) (r.originalFilling t) where
  boundary := p.boundary
  inputs := by
    rw [ArityExtension.EvaluationChange.holes_originalFilling, ArityExtension.EvaluationChange.holes_originalFilling]
    apply List.forall₂_map_left_iff.mpr ∘ List.forall₂_map_right_iff.mpr
    exact p.inputs.imp fun _ _ ⟨i⟩ => ⟨i.reparam, i.subset_source, i.compatible,
        congrArg r.originalSlot i.label_eq⟩
  frame x z := p.frame x (by rwa [r.holes_originalFilling, r.holes_map_originalSlot] at z)

variable {V : GradedSpaces} {m : LowArityOperations V} {r : ArityExtension.EvaluationChange m.unaryData}
  {s : DiskReading.Filling r.ballOperations L} {t : DiskReading.Filling r.ballOperations R}

namespace Axioms.LowArityOperations.AgreesOnGenerators

lemma reparam_unary (g : m.AgreesOnGenerators r) (p : b.TransportsScript c s t)
    (n : s.holes.length ≤ 1) :
    m.reparam c s.evaluation = t.evaluation := by
  rw[r.eval_originalFilling g.retains_unary s n, r.eval_originalFilling g.retains_unary t
      ((p.inputs.length_eq).symm.trans_le n)]
  exact m.reparam_unary (reparametrizes_originalFilling p) (by simp [n])

end Axioms.LowArityOperations.AgreesOnGenerators

namespace Axioms.LowArityOperations.ValidExtension
variable (g : m.ValidExtension r)
include g

theorem reparam_evaluation (p : b.TransportsScript c s t) :
    m.reparam c s.evaluation = t.evaluation := by
  obtain ⟨j, z, v, h⟩ := ParallelProduct.exists_radial_bound s
  have u := BallChart.push_enclosure p (v : Within _ _ _ _ _)
  rw [← ParallelProduct.evaluation_contract g.evaluationLaws (v : Within _ _ _ _ _)
      (List.append_nil _).symm, ← ParallelProduct.evaluation_contract g.evaluationLaws u
      (List.append_nil _).symm]
  exact g.reparam_unary (BallChart.reparam_evaluatedParent p v u m.unary_reparam_id
      (fun _ => rfl) g.evaluationLaws) le_rfl

end Axioms.LowArityOperations.ValidExtension

end

end OAI.Geometry.Skein.BallOperations

/-! Also forms for concrete graded labels. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open _root_.OAI.Geometry.Skein.ArityExtension (BallInsertion EvaluationChange)

noncomputable section

open Axioms
variable {V : GradedSpaces} {m : LowArityOperations V} {e : Generators}
variable {L K : FramedLink}

namespace Evaluation
variable {H : BallOperations} (r : ArityExtension.EvaluationChange H)
open _root_.OAI.Geometry.Skein.SeparatingCut (SignedPerm)

lemma linear {p s t : DiskReading.Filling r.ballOperations K} {a b}
    (h : Filling.LinearAt a b p s t) :
    Nonempty (Filling.LinearAt a b (r.originalFilling p) (r.originalFilling s)
        (r.originalFilling t)) :=
  ⟨{l := h.l.map r.originalSlot
    r := h.r.map r.originalSlot
    port := h.port
    L := h.L
    j := h.j
    x := h.x
    y := h.y
    first := by rw[ArityExtension.EvaluationChange.holes_originalFilling,h.first,List.map_append];rfl
    second := by rw[ArityExtension.EvaluationChange.holes_originalFilling,h.second,List.map_append];rfl
    third := by rw[ArityExtension.EvaluationChange.holes_originalFilling,h.third,List.map_append];rfl
    fg := h.fg
    fk := h.fk }⟩

lemma gradedPerm {p g : DiskReading.Filling r.ballOperations K} {x}
    (h : SignedPerm DiskReading.Slot.h p.holes g.holes x) :
    SignedPerm DiskReading.Slot.h (r.originalFilling p).holes (r.originalFilling g).holes x := by
  rw[r.holes_originalFilling, r.holes_originalFilling]
  exact SignedPerm.map _ _ h

lemma graft {p g : DiskReading.Filling r.ballOperations K}
    {u : DiskReading.IndexedFilling r.ballOperations L} {c l d x}
    (i : ArityExtension.BallInsertion p g u c l d x)
    (h : includeLabel H _ u.degree x = (r.originalFilling u.list).evaluation) :
    Nonempty ((r.originalFilling p).Substitution (r.originalFilling g)) := by
  rw [r.originalFilling_list, Filling.evaluation_list] at h
  have k : x = H.enclose u.ball u.deg u.labels :=
    (show Injective (includeLabel H _ _) from DFinsupp.single_injective) h
  refine ⟨_, r.originalOperation u, c, l.map r.originalSlot, d.map r.originalSlot, ?_, ?_,
      i.frame_outside, i.frame_inside⟩
  · rw[r.holes_originalFilling, i.collapsed_slots, List.map_append, k]
    rfl
  rw[r.holes_originalFilling, ←List.append_assoc]
  have h := r.forall₂_same_originalSlot i.expanded_slots
  rw [List.map_append, List.map_append, IndexedFilling.children, List.map_ofFn] at h
  exact h

end Evaluation

namespace EvaluatesTo
open BallContraction
variable {r : ArityExtension.EvaluationChange m.unaryData}

theorem evaluation_eq {s : DiskReading.Filling m.unaryData K} {x} (h : EvaluatesTo m e s x)
    (g : m.ValidExtension r) :
    x = (r.inverse.originalFilling s).evaluation := by
  induction h with
  | nullary d _ =>
    erw[ArityExtension.EvaluationChange.originalFilling_list, Filling.evaluation_list]
    exact (g.nullary_eq d ..).symm
  | unary d i x _ =>
    erw[ArityExtension.EvaluationChange.originalFilling_list, Filling.evaluation_list]
    exact (g.unary_eq d (fun _ => i) (fun _ => x)).symm
  | linear i _ _ p w =>
    rw [p, w]
    exact (g.evaluationLaws.linear (Evaluation.linear r.inverse i).some).symm

  | reparam i _ p =>
    rw [p]
    exact g.reparam_evaluation (reparametrizes_originalFilling (r := r.inverse) i)
  | gradedPerm i e _ p =>
    rw[p]
    exact (g.evaluationLaws.exchange (Evaluation.gradedPerm r.inverse i) (by exact e)).symm
  | parallel q i _ _ p w =>
    rw [p, w]
    exact (g.split_evaluation q (SplitsAs.originalFilling (r := r.inverse) i)).symm
  | substitute i _ _ p w =>
    exact w.trans (g.evaluationLaws.substitute (Evaluation.graft r.inverse i p).some)

theorem value_eq {u : IndexedFilling m.unaryData K} {y} (h : EvaluatesTo m e u.list y)
    (g : m.ValidExtension r) :
    V.includeComponent K _ (r.eval u.ball u.deg u.labels) = y := by
  rw[h.evaluation_eq g]
  erw[ArityExtension.EvaluationChange.originalFilling_list, Filling.evaluation_list]
  rfl

end EvaluatesTo

end

end OAI.Geometry.Skein.BallOperations

/-! From unary generation. Use the concrete parallel + turn geometry, only splitting
**two**-holed balls and arbitrary-arity turns. No assumption of a prescription/presentation
in higher arity. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open SeparatingCut ArityExtension
open Sector Sector.Region Sector.Region.Filling
open ArityExtension.BallPullback BallIsotopy.EnclosingCut

noncomputable section

open Axioms

variable {V : GradedSpaces} {m : LowArityOperations V} {e : Generators}
namespace Generates

variable (p : Generates m e)
include p

lemma lowArity {L} (d : DiskReading.Filling m.unaryData L) (h : d.holes.length ≤ 1) :
    ∃ y, EvaluatesTo m e d y := by
  rcases nil_or_singleton h with a | ⟨z,a⟩
  · have t := p.nullary (LowArityDrawing.nullary d a)
    rw [LowArityDrawing.reconstruct_nullary d a]
    exact ⟨_, t⟩
  have t := p.unary (LowArityDrawing.unary d z a) z.deg z.label
  rw [LowArityDrawing.reconstruct_unary d a]
  exact ⟨_, t⟩

section
variable {f : AmbientBall m.testCut}

lemma of_clean {s t q} {L} (F : BallFilling f L) (a : SeparatedPair F s t q) :
    ∃ y, EvaluatesTo m e (BallPullback.filling F) y := by
  obtain ⟨_, h⟩ := p.lowArity (BallPullback.filling a.halfSplit.negativeFilling) (by rw[holes_filling];exact le_rfl)
  obtain ⟨_, k⟩ := p.lowArity (BallPullback.filling a.halfSplit.neg.negativeFilling) (by rw [holes_filling];exact le_rfl)
  exact ⟨_, EvaluatesTo.parallel (LowArity.rimSplit a) (LowArity.splitsAs a) h k⟩

omit p in
lemma of_substitution {L} (F : BallFilling f L) {r l a A} (v : SubballCut F r l a A)
    (base : ∃ y, EvaluatesTo m e (BallPullback.filling v.inner) y)
    (step : ∀ x, ∃ y, EvaluatesTo m e (BallPullback.filling (v.collapse v.innerOperation.degree x))
        y) :
    ∃ y, EvaluatesTo m e (BallPullback.filling F) y := by
  obtain ⟨y, h⟩ := base
  obtain ⟨z, w⟩ := m.exists_extension
  rw[← EvaluatesTo.value_eq (u := v.innerOperation) h w] at h
  obtain ⟨_, b⟩ := step (z.eval v.innerOperation.ball v.innerOperation.deg v.innerOperation.labels)
  exact ⟨_, EvaluatesTo.substitute (LowArity.substitution v _) h b⟩

lemma bounded (n : ℕ) {L} (F : BallFilling f L) (i : F.slots.length ≤ n) :
    ∃ y, EvaluatesTo m e (BallPullback.filling F) y := by
  induction n generalizing f L with
  | zero=>exact p.lowArity _ (by erw [holes_filling,List.length_map];omega)
  | succ n ih =>
    by_cases l : F.slots.length ≤ 1
    · exact p.lowArity _ (by erw [holes_filling, List.length_map]; exact l)
    rcases h:F.slots with _|⟨s,_|⟨t,_|⟨a,r⟩⟩⟩ <;> simp[h] at i l
    · obtain ⟨_, _, v, d⟩ := exists_separating_cut h
      exact of_substitution F v (p.of_clean _ (separated_inner v d))
        (fun _ => p.lowArity _ (by rw[holes_filling];exact le_rfl))
    obtain ⟨_, _, v⟩ := exists_cut_prefix (r := [s, t]) (l := a::r) h
    exact of_substitution F v (ih _ (by change [s, t].length ≤ _;simp;omega))
      (fun _ => ih _ (by rw[v.slots_collapse];simp;omega))

end

/-- Same actual ball with the same labels. -/
theorem exists_evaluation {K} (d : DiskReading.Filling m.unaryData K) :
    ∃ y, EvaluatesTo m e d y := by
  let f : AmbientBall m.testCut := (testManifold m).embedding
  let F := pushFilling f d
  obtain ⟨_, y⟩ := p.bounded _ F le_rfl
  have k : (BallPullback.filling F).Reparam d :=
    (CorrespondingFilling.reparam_iff (corresponds_filling F) (corresponds_pushFilling f d)).mpr
      ⟨List.forall₂_refl _, fun _ _ => rfl⟩
  exact ⟨_, EvaluatesTo.reparam (BallChart.transports_of_switch k) y⟩

variable {K : FramedLink}

/-- The computed relation exactly. -/
theorem evaluatesTo_iff {u : DiskReading.IndexedFilling m.unaryData K} {y}
    {r : EvaluationChange m.unaryData} (g : m.ValidExtension r) :
    EvaluatesTo m e u.list y ↔
    V.includeComponent K _ (r.eval u.ball u.deg u.labels) = y := by
  refine ⟨fun i => EvaluatesTo.value_eq i g, fun w => ?_⟩
  obtain ⟨z, h⟩ := p.exists_evaluation u.list
  exact ((EvaluatesTo.value_eq h g).symm.trans w) ▸ h

theorem computes_iff {n : ℕ} {l : Fin n → FramedLink} {d : BallDiagram l K} {i x y}
    {r : EvaluationChange m.unaryData} (g : m.ValidExtension r) :
    Computes m e d i x y ↔
    r.eval d i x = y :=
  Iff.trans (p.evaluatesTo_iff g) (V.include_injective K _).eq_iff

end Generates

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.Khovanov.DiagramOperations

noncomputable section

open scoped ContDiff _root_.Manifold _root_.Topology DirectSum
open Skein DiskReading Khovanov
open EulerShift
open BallOperations

abbrev MovieData := Axioms.LowArityOperations (gradedSpaces Diagram.chooseDiagram)

variable (m : MovieData)

abbrev reconstruct : DiagramChoice.BallOperations Diagram.chooseDiagram := m.operations

abbrev ballOperations : BallOperations := DiagramChoice.labels Diagram.chooseDiagram (reconstruct m)

theorem disk_compatible : EvaluationLaws (ballOperations m) := m.evaluationLaws

theorem hasEulerShift : HasEulerShift (ballOperations m) := m.hasEulerShift

theorem splitFillingsSpan : BallSplitting.SplitFillingsSpan (ballOperations m) := m.spansBySplits

theorem computes_iff_eval_eq {n : ℕ} {l : Fin n → FramedLink} {K : FramedLink}
    (d : BallDiagram l K) (i : Fin n → Bidegree)
    (x : ∀ j, (gradedSpaces Diagram.chooseDiagram).Component (l j) (i j))
    (y : (gradedSpaces Diagram.chooseDiagram).Component K (outputDegree i (ballShift d))) :
    Computes m Generators.all d i x y ↔ (reconstruct m).enclose d i x = y :=
  (generates_all m).computes_iff m.validExtension

end

end OAI.Geometry.Skein.Khovanov.DiagramOperations
