import OAI.Geometry.Skein.SpatialAlgebra.CalibratedEvaluation
import OAI.Geometry.Skein.WeightedTangle.DiskComparison
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction
import OAI.Geometry.Skein.WeightedTangle.PortAction.ScaledFrames

/-!
Comparing the actions of a dot on two parallel strands distinguishes the corresponding marked arcs.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily PhasedTangle
open TangleCategory (Frame support pullFrame Euclidean)
open Crossing SignedDisk FramedInsertion

namespace ParallelArcs

def span : ScaledFrame :=
  ⟨1/8, by norm_num, (1/8 : ℝ) • standardFrame, rfl⟩

abbrev center (i : Bool) := straightEnds.pt i

lemma footprint_center (i) :
    (center i).val = footprint false i :=
  endpoints_y standardFraming false i

lemma norm_center (i) : ‖(center i).val‖ = span.r := by
  rw [footprint_center, ← sq_eq_sq₀ (norm_nonneg _) span.hr.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    footprint, pair_fst, pair_snd]
  cases i <;> norm_num [span]

def focus (i : Bool) (v : Plane) :=
  (center i).val + span.r • v

lemma sees_oval (i) (x : Manifold.Collars.DiskPoint) : focus i x.val ∈ oval := by
  rw [ovals_ball,focus]
  refine (norm_add_le ..).trans_lt ?_
  rw [norm_center, norm_smul, Real.norm_eq_abs, abs_of_pos span.hr]
  have h := ovals_ball.mp x.prop
  norm_num [span]; linarith

def scaledFrame := span.r • ContinuousLinearMap.id ℝ Plane

lemma d_focus (i) (x : Plane) :
    derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (focus i) x = scaledFrame :=
  (d_self (TangleCategory.Euclidean 2).atlas.dim (TangleCategory.Euclidean 2).atlas.dim _ _).trans
    (scaledFrame.hasFDerivAt.const_add (center i).val).fderiv

lemma focus_positive (i) :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation (Manifold.Collars.euclidean 2).orientation (focus i) := by
  apply Manifold.Orientation.positive_of
  intro x
  refine plane_positive ((smoothAt_const _).add
    (smoothAt_id.post _ scaledFrame.contDiff (TangleCategory.Euclidean 2).atlas.dim)) ?_
  erw [d_focus]
  change 0 < LinearMap.det (span.r • (LinearMap.id : Plane →ₗ[ℝ] Plane))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos span.hr _

def see (i : Bool) :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk where
  f x := ⟨focus i x.val,sees_oval i x⟩
  preservesOrientation := oval_positive.of_comp_left Subtype.val_injective
    (oval_positive.comp (focus_positive i))
  inj := fun _ _ h => Subtype.ext
    (smul_right_injective Plane span.hr.ne'
      (add_left_cancel (congrArg Subtype.val h)))

lemma d_see (i) (x) : derivAt DiskManifold DiskManifold (see i).f x = scaledFrame := by
  have h :=
    (LocalDiffeoAt.smoothAt (oval_here _)).d_comp (LocalDiffeoAt.smoothAt
        ((see i).preservesOrientation.regular x))
  have k :=
    (LocalDiffeoAt.smoothAt ((focus_positive i).regular _)).d_comp
      (LocalDiffeoAt.smoothAt (oval_here x))
  erw [d_oval] at h
  erw [d_oval, d_focus] at k
  exact h.symm.trans k

lemma bound (x : Manifold.Collars.DiskPoint) : |x.val 0| < 1 :=
  (PiLp.norm_apply_le x.val 0).trans_lt (ovals_ball.mp x.prop)

lemma yc_see (i) (x : Manifold.Collars.DiskPoint) :
    yc ((see i).f x) = (if i = false then 1/8 else -(1/8)) + span.r * x.val 0 := by
  change (center i).val 0 + _ = _
  rw [footprint_center, footprint, pair_fst]
  rfl

lemma order (x y) : yc ((see true).f x) < yc ((see false).f y) := by
  rw [yc_see, yc_see]
  norm_num [span]
  linarith [(abs_lt.mp (bound x)).2, (abs_lt.mp (bound y)).1]

def prism : OrderedPair where
  l := see true
  r := see false
  lo := ⟨_, _, span.hr, fun _ => rfl⟩
  hi := ⟨_, _, span.hr, fun _ => rfl⟩
  order := order
  disjointRanges := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact (order x y).ne (congrArg yc e.symm))

lemma see_center (i) : (see i).f ScaledFrame.center = center i :=
  Subtype.ext (by
    change (center i).val + span.r • (0 : Plane) = _
    simp)

lemma see_focus {i j} {x} (h : (see i).f x = center j) :
    x = ScaledFrame.center := by
  rw [← see_center] at h
  rcases i with (_|_) <;> rcases j with (_|_)
  · exact (see _).inj h
  · exact ((order _ _).ne (congrArg yc h.symm)).elim
  · exact ((order _ _).ne (congrArg yc h)).elim
  · exact (see _).inj h

lemma long_eval (i) (t : Band) :
    frame straight (center i, t) = Crossing.standardFrame.comp (.fst ..) := by
  erw [realizes_straight.eval]
  have e : (straightEnds.constantBraid.strands i).slope t.val = 0 :=
    fderiv_const_apply _
  rw [Strand.jet, e]
  erw [ContinuousLinearMap.zero_comp, sub_zero]
  rfl

lemma long_zero {x} (h : x ≠ ScaledFrame.center) (t : Band) (i) :
    frame straight ((see i).f x, t) = 0 := by
  by_contra a
  obtain ⟨_, e⟩ := (realizes_straight.support t _).mp a
  exact h (see_focus e.symm)

def side (i : Bool) : Manifold.Collars.DiskPoint × Band → Manifold.Collars.DiskPoint × Band :=
  Prod.map (see i).f id

lemma axis (i) (t : Band) : side i (ScaledFrame.center, t) = (center i, t) :=
  Prod.ext (see_center i) rfl

lemma pull_long (i) :
    TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) (B := Inner Manifold.Collars.planeCylinder)
      (side i) (frame straight) =
      TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) Prod.fst span.spots.w := by
  funext w
  rcases w with ⟨x, t⟩
  erw [pullFrame_fst, TangleCategory.pullFrame]
  dsimp only
  by_cases h : x = ScaledFrame.center
  · subst x
    rw [ParallelArcs.axis, long_eval, span.bareSiteFamily_w]
    let w := (ScaledFrame.center, t)
    have a : SmoothAt (Inner Manifold.Collars.planeCylinder) DiskManifold Prod.fst w := smoothAt_fst
    have b : SmoothAt (Inner Manifold.Collars.planeCylinder) _ Prod.snd w := smoothAt_snd
    have c := LocalDiffeoAt.smoothAt ((see i).preservesOrientation.regular w.1)
    change (Crossing.standardFrame.comp (.fst ..)).comp
      (derivAt (Inner Manifold.Collars.planeCylinder) (Inner Manifold.Collars.planeCylinder)
        (side i) w) = _
    erw [(c.comp a).d_pair b, c.d_comp a, d_see, d_fst]
    rw [span.eq]
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul Crossing.standardFrame _ _
  erw [long_zero h]
  rw [TangleCategory.FramedPoints.w, dite_eq_right (by exact mt Finset.mem_singleton.mp h)]
  rfl

end ParallelArcs

namespace ScaledFrame
variable (s : ScaledFrame)

lemma vertical_positive :
    0 < s.g vertical 0 ∧ s.g vertical 1 = 0 := by
  rw [s.eq]
  change 0 < s.r * vertical 1 ∧ s.r * -(vertical 0) = 0
  simp [vertical, s.hr]

def centralSites : OrderedConfig :=
  ⟨s.spots, 1, fun _ => center, fun _ => Finset.mem_singleton.trans
    ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, e⟩ => e.symm⟩,
    fun {_ _} h => (h.ne (Subsingleton.elim ..)).elim, fun _ _ => s.vertical_positive⟩

abbrev intervalSite := BoundarySite s.centralSites s.centralSites

def arcTangle : s.intervalSite.obj := s.verticalArc.tangle

lemma arcTangle_eq (T : TangleCategory.TangleOperations) :
    s.arcTangle = T.unit s.centralSites.config :=
  tangle_ext (s.verticalArc_frame.trans (T.isUnit s.centralSites.config).symm)

lemma regularOp :
    unphasedDecoratedTangle (unphased s.intervalSite) s.arcTangle = s.verticalArc :=
  DecoratedTangle.unphased_ext rfl

def arcChart : AxisCoordinates (unphasedDecoratedTangle (unphased s.intervalSite) s.arcTangle) :=
  ⟨_, s.axisCoordinates.pos, s.axisCoordinates.inj, _, s.axisCoordinates.subdivisionTransport,
      s.axisCoordinates.all, s.axisCoordinates.exact⟩

lemma arcChart_toe (t) : s.arcChart.axisPreimage t = (center, t) :=
  s.toe t

end ScaledFrame

namespace ParallelArcs

open TangleCategory (TangleOperations BinaryPlacement)

abbrev reach (T : TangleOperations) :=
  T.union prism.toSplitPlace span.spots span.spots

abbrev twoArcSite (T : TangleOperations) := TangleCategory.spanSite Manifold.Collars.planeDisk (reach T) (reach T)

abbrev parallelArcPlacement (T : TangleOperations) :
    BinaryPlacement span.intervalSite span.intervalSite (twoArcSite T) :=
  T.beside prism.toSplitPlace span.spots span.spots span.spots span.spots

variable (T : TangleOperations)

lemma left : (parallelArcPlacement T).l.f = side true :=
  (T.beside_eq ..).1

lemma right : (parallelArcPlacement T).r.f = side false :=
  (T.beside_eq ..).2.1

lemma bare : (parallelArcPlacement T).bare :=
  (T.beside_eq ..).2.2

def intertwines := (parallelArcPlacement T).obj span.arcTangle span.arcTangle

lemma long_supported :
    TangleCategory.support (frame straight) ⊆ range (parallelArcPlacement T).l.f ∪ range (parallelArcPlacement T).r.f := by
  rw [left, right]
  rintro ⟨x, t⟩ m
  obtain ⟨i, rfl⟩ := (realizes_straight.support t x).mp m
  cases i
  · exact .inr ⟨_, ParallelArcs.axis false t⟩
  · exact .inl ⟨_, ParallelArcs.axis true t⟩

theorem realizes_parallel_arcs : (intertwines T).w = frame straight := by
  funext w
  by_cases h : w ∈ range (parallelArcPlacement T).l.f ∪ range (parallelArcPlacement T).r.f
  · rcases h with ⟨x,rfl⟩|⟨x,rfl⟩
    · apply (LocalDiffeoAt.cancel ((parallelArcPlacement T).l.preservesOrientation.regular _)).mp
      unfold intertwines
      rw [(parallelArcPlacement T).innerL, left, pull_long]
      exact congrFun span.verticalArc_frame x
    · apply (LocalDiffeoAt.cancel ((parallelArcPlacement T).r.preservesOrientation.regular _)).mp
      unfold intertwines
      rw [(parallelArcPlacement T).innerR, right, pull_long]
      exact congrFun span.verticalArc_frame x
  have v : (intertwines T).w w = 0 :=
    by_contra fun n => h (bare T span.arcTangle span.arcTangle n)
  have v' : frame straight w = 0 :=
    by_contra fun n => h (long_supported T n)
  exact v.trans v'.symm

end ParallelArcs

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily PhasedTangle
open TangleCategory (Frame support pullFrame)
open Crossing CylinderMovie OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N Q : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Boundary M}
  {n : WeightedTangle.Boundary N} {c : WeightedTangle.Boundary Q}
variable {x : DecoratedTangle a} {y : DecoratedTangle n} {z : DecoratedTangle c}
variable (A : CylinderAlgebra .bare)

def portData {y : DecoratedTangle a} (e : x = y) :
    Morita.CohomologyMap ((A.cat a).homComplex x x) ((A.cat a).homComplex y y) :=
      e ▸ Morita.CohomologyMap.id _

def transport (f : Unary a n) (e : applyUnary f x = y) :
    Morita.CohomologyMap ((A.cat a).homComplex x x) ((A.cat n).homComplex y y) :=
  (portData A e).comp (A.send f)

lemma transport_nest (f : Unary a n) (e : applyUnary f x = y)
    (g : Unary n c) (d : applyUnary g y = z)
    (u : A.Hom x x) :
    transport A g d (transport A f e u) =
      transport A (nest g f) ((congrArg (applyUnary g) e).trans d) u := by
  subst e d
  exact (A.nested ..).symm

lemma portData_parameterProjection {x' x'' : DecoratedTangle a}
    (e : x' = x) (d : x'' = x)
    (j : ObjectPath x' x'') (c : ∀ t, j.curve t = x)
    {u : A.Hom x' x'} {v : A.Hom x'' x''}
    (s : A.trace j ⋄ u = v ⋄ A.trace j) :
    portData A e u = portData A d v := by
  subst x' x''
  rw [show A.trace j = _ from
    (A.agrees (j' := .constant x) (fun {t} _ => c t)).trans (A.constant x),
    Morita.id_cohomComp, Morita.cohomComp_id] at s
  exact s

lemma transport_parameterProjection (f : Unary a n) (e : applyUnary f x = y)
    (g : Unary a n) (d : applyUnary g x = y)
    (r : OperationPath f g) (c : ∀ t, applyUnary (r.curve t) x = y)
    (u : A.Hom x x) :
    transport A f e u = transport A g d u :=
  portData_parameterProjection A e d (r.onAct x) c (A.natural r u)

namespace TanglePlacement

variable (p : TanglePlacement x y)

def seed : InsertionSample (fun _ : Unit => a) n :=
  ⟨fun _ => p.e, fun _ _ h => (h rfl).elim, fun _ => x, y, fun _ => p.exact⟩

def op : Unary a n := p.seed.insertion

lemma hit : applyUnary p.op x = y := p.seed.insert_inputs

lemma sole {f : Unary a n} (e : applyUnary f x = y) (h : f.placements () = p.e) : f = p.op :=
  Insertion.insertionSample_ext (funext fun _ => h) (fun _ => x) (e.trans p.hit.symm)

def ofHit (f : Unary a n) (e : applyUnary f x = y) : TanglePlacement x y where
  f := (f.placements ()).f
  pos := (f.placements ()).preservesOrientation
  inj := (f.placements ()).inj
  exact := by
    rw [← e]
    exact congrArg Field.frame (f.pull_insert (fun _ => x) ())

def path (p : ℝ → TanglePlacement x y) (h : Smooth p) :
    OperationPath (p 0).op (p 1).op where
  curve t := (p t).op
  start := rfl
  finish := rfl
  smoothFamily := InsertionSmooth.familyOn
    (fun _ w _ => (h w).smoothGermWithin)
    (fun _ _ => x)
    (fun _ => .const x)
    (by
      change DecoratedTangleFamilyOn R _ (fun t => applyUnary (p t).op x)
      simp_rw [hit]
      exact .const y)

def mapEnd : Morita.CohomologyMap ((A.cat a).homComplex x x) ((A.cat n).homComplex y y) :=
  transport A p.op p.hit

lemma transport_eq {f : Unary a n} (e : applyUnary f x = y) (h : f.placements () = p.e)
    (u : A.Hom x x) :
    transport A f e u = p.mapEnd A u := by
  obtain rfl := p.sole e h
  rfl

lemma mapEnd_ofHit (f : Unary a n) (e : applyUnary f x = y)
    (u : A.Hom x x) :
    (ofHit f e).mapEnd A u = transport A f e u :=
  (transport_eq A (ofHit f e) e rfl u).symm

lemma mapEnd_id (u : A.Hom x x) : (id x).mapEnd A u = u :=
  (transport_eq A _ (f := selfOp a) rfl rfl u).symm.trans (A.self u)

lemma mapEnd_after (q : TanglePlacement y z) (u : A.Hom x x) :
    (q.after p).mapEnd A u = q.mapEnd A (p.mapEnd A u) := by
  unfold mapEnd
  rw [transport_nest]
  exact (transport_eq A _ _ (nest_e ..) u).symm

end TanglePlacement

lemma Isotopic.mapEnd {p q : TanglePlacement x y} (s : Isotopic p q) (u : A.Hom x x) :
    p.mapEnd A u = q.mapEnd A u := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | path p h =>
    exact transport_parameterProjection A _ _ _ _ (TanglePlacement.path p h) (fun t => (p t).hit) u

namespace AxisCoordinates

variable (C : AxisCoordinates x) (D : AxisCoordinates y)

lemma injective_bridge
    (p : TanglePlacement x y) (h : ∀ t, p.f (C.axisPreimage t) = D.axisPreimage t) :
    Injective (p.mapEnd A) := by
  obtain ⟨q, g⟩ := D.bridge C
  have : LeftInverse (q.mapEnd A) (p.mapEnd A) := by
    intro u
    rw [← TanglePlacement.mapEnd_after]
    exact ((C.share (q.after p) (.id x) 0 0
      ((congrArg q.f (h _)).trans (g _))).mapEnd A u).trans (TanglePlacement.mapEnd_id _ _)
  exact this.injective

end AxisCoordinates

def Distinct (p q : TanglePlacement x y) : Prop :=
  ∀ d : A.Hom x x, Morita.Homogeneous (0, 2) d → d ≠ 0 → p.mapEnd A d ≠ q.mapEnd A d

def DistinguishedStrands (C : AxisCoordinates x) (y : DecoratedTangle n)
    (leg : Bool → Band → N.inside.X) : Prop :=
  ∃ p : Bool → TanglePlacement x y, (∀ i t, (p i).f (C.axisPreimage t) = leg i t) ∧
    Distinct A (p false) (p true)

def TanglePlacement.over {n' : WeightedTangle.Boundary N} {y' : DecoratedTangle n'}
    (e : frame y = frame y') : TanglePlacement y y' :=
  ⟨_root_.id, .identity _, injective_id, (pullFrame_id _).trans e.symm⟩

namespace DistinguishedStrands

variable {A} {C : AxisCoordinates x} {leg : Bool → Band → N.inside.X}

lemma transport {n' : WeightedTangle.Boundary N} {y' : DecoratedTangle n'}
    (h : DistinguishedStrands A C y leg) (e : frame y = frame y') :
    DistinguishedStrands A C y' leg := by
  obtain ⟨p, t, w⟩ := h
  let z := TanglePlacement.over e
  refine ⟨fun i => z.after (p i), t, fun d gd nd eq => w d gd nd ?_⟩
  have f := congrArg ((TanglePlacement.over e.symm).mapEnd A) eq
  rw [← TanglePlacement.mapEnd_after, ← TanglePlacement.mapEnd_after] at f
  exact f

lemma lower (h : DistinguishedStrands A C y leg) (D : AxisCoordinates z) :
    DistinguishedStrands A D y leg := by
  obtain ⟨p, t, w⟩ := h
  obtain ⟨f, g⟩ := D.bridge C
  refine ⟨fun i => (p i).after f,
    fun i u => (congrArg (p i).f (g u)).trans (t _ _),
    fun d gd nd => ?_⟩
  rw [TanglePlacement.mapEnd_after, TanglePlacement.mapEnd_after]
  exact w _ ((f.mapEnd A).map_degree gd)
    ((map_ne_zero_iff _ (D.injective_bridge A C f g)).mpr nd)

end DistinguishedStrands

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily PhasedTangle
open TangleCategory (Frame support pullFrame)
open Crossing CylinderMovie OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N Q : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Boundary M}
  {n : WeightedTangle.Boundary N} {c : WeightedTangle.Boundary Q}
variable {x : DecoratedTangle a} {y : DecoratedTangle n} {z : DecoratedTangle c}
variable (A : CylinderAlgebra .bare)

open SpatialAlgebra
variable {F : GlobalDiagram .bare} (s : IsLocal F)

lemma modelAdjunction_eq (f : PhasedTangle.Unary a n) (e : applyUnary f x = y) :
    CategoryTheory.StrictBar.mapClass (push F f) e = transport s.cylinderAlgebra f e := by
  subst y
  rfl

lemma letter_eq {t : WeightedTangle.Boundary Manifold.Collars.planeCylinder} {y : DecoratedTangle t}
    (p : ArcInsertion y) (d : ThroughStrand.End F) :
    p.dotImage d = (TanglePlacement.ofHit p.op p.exact).mapEnd s.cylinderAlgebra d := by
  rw [ArcInsertion.dotImage, TanglePlacement.mapEnd_ofHit, modelAdjunction_eq s]
  rfl

def dual (i : Bool) (t : Band) : Manifold.Collars.DiskPoint × Band :=
  (straightEnds.pt i, t)

lemma separatesStrands (h : DistinguishedStrands s.cylinderAlgebra ScaledFrame.strandAxisCoordinates
      straight dual) (d : ThroughStrand.End F)
    (gr : Morita.Homogeneous (0, 2) d) (ne : d ≠ 0) : SeparatesStrands d := by
  obtain ⟨p, g, m⟩ := h
  have root_toe (t) : root t = ScaledFrame.strandAxisCoordinates.axisPreimage t :=
    (ScaledFrame.toe .unitScale t).symm
  refine ⟨fun f e => ?_, (fun i => (p i).mapEnd s.cylinderAlgebra d), m _ gr ne,
    fun f i e => ?_⟩
  · rw [letter_eq s]
    apply Eq.trans _ (TanglePlacement.mapEnd_id s.cylinderAlgebra d)
    apply Isotopic.mapEnd
    apply ScaledFrame.strandAxisCoordinates.share _ _ 0 (f.top 0).2
    rw [← root_toe, ← root_toe]
    exact Prod.ext e rfl

  · rw [letter_eq s]
    apply Isotopic.mapEnd
    apply ScaledFrame.strandAxisCoordinates.share _ _ 0 (f.top 0).2
    rw [g, ← root_toe]
    exact Prod.ext e rfl

open scoped TensorProduct

lemma twins_ne {I : Type} (B : Morita.IndexedCategory I) (i : I) (d : B.cohomHom i i)
    (gd : Morita.Homogeneous (0, 2) d) (nd : d ≠ 0) :
    Morita.crossProduct d (B.one i) ≠ Morita.crossProduct (B.one i) d := by
  intro h
  let g := (B.homComplex i i).coh.cx.proj (0, 2)
  have e : d ⊗ₜ[ℂ] (B.one i) = B.one i ⊗ₜ[ℂ] d :=
    (Morita.Kunneth.tensorComparison_bijective (X := B.homComplex i i) (Y := B.homComplex i i)).injective h
  have u := congrArg (TensorProduct.lift (B.mul (i := i) (j := i) (k := i) |>.comp g)) e
  have a : g d = d := (B.homComplex i i).coh.cx.mem_component.mp gd
  have b : g (B.one i) = 0 :=
    (B.homComplex i i).coh.cx.toGrading.proj_eq_zero_of_ne (by decide) (B.one_degree _)
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    LinearMap.comp_apply, LinearMap.comp_apply,
    a, b, Morita.cohomComp_id, map_zero, LinearMap.zero_apply] at u
  exact nd u

variable {R T : TangleCategory.Site}

abbrev bareTangle (R : TangleCategory.Site) (x : R.obj) : DecoratedTangle (unphased R) :=
  unphasedDecoratedTangle (unphased R) x

lemma wires_ne (p : TangleCategory.BinaryPlacement R R T) (x : R.obj) (ff : (s.places.binaryOp p).FullyFaithful)
    (d : s.cylinderAlgebra.Hom (bareTangle R x) (bareTangle R x))
    (gd : Morita.Homogeneous (0, 2) d) (nd : d ≠ 0) :
    s.cylinderAlgebra.send (slotL (ordinaryBinary p) (bareTangle R x)) d ≠
      s.cylinderAlgebra.send (slotR (ordinaryBinary p) (bareTangle R x)) d := by
  intro e
  rw [← s.cylinderAlgebra.send₂_one, ← s.cylinderAlgebra.one_send₂] at e
  apply twins_ne (s.places.C R) x d gd nd
  apply (ff (x, x) (x, x)).injective
  exact (s.places_two_h p ..).trans (e.trans (s.places_two_h p ..).symm)

lemma distinguishedStrands (p : TangleCategory.BinaryPlacement R R T) (x : R.obj)
    (ff : (s.places.binaryOp p).FullyFaithful)
    (C : AxisCoordinates (bareTangle R x)) (leg : Bool → Band → T.m.inside.X)
    (left : ∀ t, p.l.f (C.axisPreimage t) = leg true t)
    (right : ∀ t, p.r.f (C.axisPreimage t) = leg false t) :
    DistinguishedStrands s.cylinderAlgebra C (bareTangle T (p.obj x x)) leg := by
  let l := slotL (ordinaryBinary p) (bareTangle R x)
  let r := slotR (ordinaryBinary p) (bareTangle R x)
  refine ⟨fun
    | false => TanglePlacement.ofHit r rfl
    | true => TanglePlacement.ofHit l rfl,
    fun
    | false => right
    | true => left,
    fun d gd nd => ?_⟩
  dsimp only
  rw [TanglePlacement.mapEnd_ofHit, TanglePlacement.mapEnd_ofHit]
  exact (wires_ne s p x ff d gd nd).symm

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Function PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open SignedDisk Crossing SpatialAlgebra OAI.CategoryTheory.StrictBar
open TangleCategory (TangleOperations)
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

def HasNonzeroDot (X : Cochain) : Prop :=
  ConcentratedCohomology X ∧ ∃ d : Morita.Cohomology X, Morita.Homogeneous (0, 2) d ∧ d ≠ 0

lemma HasNonzeroDot.back {X Y : Cochain} (f : Morita.CohomologyMap X Y) (hf : Bijective f)
    (h : HasNonzeroDot Y) :
    HasNonzeroDot X := by
  obtain ⟨p, d, g, n⟩ := h
  obtain ⟨d, rfl⟩ := hf.2 d
  refine ⟨fun i hi x hx => hf.1 ?_, d, f.reflects_degree hf.1 g, ?_⟩
  · rw [map_zero]
    exact p _ hi _ (f.map_degree hx)
  · rintro rfl; exact n (map_zero _)

lemma HasNonzeroDot.iso {U : Morita.BundledCategory} {x y : U}
    (h : HasNonzeroDot (U.homComplex x x)) (i : U.Iso x y) : HasNonzeroDot (U.homComplex y y) :=
  HasNonzeroDot.back
    (Y := U.homComplex x y)
    ⟨U.underlying.mul.flip i.val,
     fun g _ hx => add_zero g ▸ hx.mul i.degree⟩
    (i.pre_bijective y)
    (HasNonzeroDot.back
      ⟨Morita.BundledCategory.postH i.inv x, fun g _ hx => zero_add g ▸ i.inv_degree.mul hx⟩
      (i.symm.post_bijective x) h)

open Skein

variable {K : BallOperations} {T : TangleOperations} {S : Sector} {V : TangleAction K T S}
variable {p q r t i j : OrderedConfig}
variable {F : GlobalDiagram .bare} {s : IsLocal F}
  (g : ExoticSphere.Disk.Matching.DiskComparison V s.places)

include g

lemma hasNonzeroDot_strand (c : ScaledFrame)
    (h : HasNonzeroDot ((S.cell c.centralSites.boundaryList c.centralSites.boundaryList).homComplex
          (S.through _) (S.through _))) :
    HasNonzeroDot ((actual F _).homComplex c.verticalArc c.verticalArc) := by
  rw [← c.regularOp]
  refine HasNonzeroDot.back _ (g.fullyFaithful c.centralSites c.centralSites c.arcTangle
      c.arcTangle) ?_
  rw [c.arcTangle_eq T]
  exact h.iso (V.unit c.centralSites)

open DiskComparison

lemma binary_fullyFaithful (m : Composition V.juxtaposition p q r t i j)
    (h : (Morita.toQuasiFunctor (m.functor S)).FullyFaithful) :
    (s.places.binaryOp m.actual).FullyFaithful := by
  have k := (right_duo g m).symm.fullyFaithful
    (((closedPath g p q).tensor (closedPath g r t)).fullyFaithful.compose h)
  intro x y
  apply (Bijective.of_comp_iff' (g.fullyFaithful i j _ _) _).mp
  erw [show _ ∘ _ = _ from
    (funext ((right g i j).after_h (sourceCategoryDuo s m.actual) (x := x) (x' := y))).symm]
  exact k x y

open ParallelArcs

structure DotSeparation (S : Sector) : Prop where
  hasNonzeroDot : let r := ScaledFrame.unitScale.centralSites.boundaryList; HasNonzeroDot ((S.cell r r).homComplex (S.through r) (S.through r))
  ff {T : TangleOperations} (J : Juxtaposition T) (e : OrderedPair) (a b c d : OrderedConfig) :
    (Morita.toQuasiFunctor ((Composition.beside (J := J) e a b c d).functor S)).FullyFaithful

lemma distinguishes_parallel_arcs (vol : DotSeparation S) :
    DistinguishedStrands s.cylinderAlgebra ScaledFrame.strandAxisCoordinates straight dual := by
  have a :=
    binary_fullyFaithful g (.beside prism span.centralSites span.centralSites span.centralSites
        span.centralSites)
    (vol.ff _ _ _ _ _ _)
  have b := distinguishedStrands s (ParallelArcs.parallelArcPlacement T) span.arcTangle a span.arcChart dual
    (fun t => by rw [ParallelArcs.left, ScaledFrame.arcChart_toe]; exact ParallelArcs.axis true t)
    (fun t => by rw [ParallelArcs.right, ScaledFrame.arcChart_toe]; exact ParallelArcs.axis false t)
  exact (b.lower ScaledFrame.strandAxisCoordinates).transport (realizes_parallel_arcs T)

theorem exists_strandDot (vol : DotSeparation S) :
    ∃ a : StrandDot F, a.EvaluatesGenerators := by
  obtain ⟨p, d, gd, nd⟩ := hasNonzeroDot_strand g ScaledFrame.unitScale vol.hasNonzeroDot
  exact ⟨⟨d, gd, p⟩, counts (separatesStrands s (distinguishes_parallel_arcs g vol) d gd nd)⟩

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation
