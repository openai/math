import OAI.Geometry.ExoticSphere.Annulus.CornerComparison
import OAI.Geometry.ExoticSphere.PageCuts.BoundaryConditions
import OAI.Geometry.ExoticSphere.PageCuts.FramedMerge
import OAI.Geometry.ExoticSphere.PageCuts.RelativeCompression

/-!
Use extension by zero for unary placements to compare the corner actions with stacking on a plate.
-/

/-!
## `TangleRealization` and unary placement comparisons

Bare unary placement calculus at `TangleCategory` (actual tangles).
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.PlanarLines

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
open Skein.EnhancedSewing Decomposition Skein.SpatialAlgebra Skein.Collar Skein.SeamAction PageCuts
  Skein.PhasedTangle Skein.Cylinder Skein.TangleCategory

variable {Y Y' : Manifold.Collars.OrientedManifold 2} {F : GlobalDiagram .bare}
variable {L : EndpointPairings} {C C' : SeparatingDiagram L}

open Skein.CylinderMovie
variable {M N K : Manifold.Collars.CollaredPiece 2}
variable {a : Background .bare M} {b : Background .bare N} {d : Background .bare K}

structure PushesForward (i : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (p : Skein.PhasedTangle.Unary a b) :
    Prop where
  leg : p.placements () = i
  models (x) : Skein.FramedCurve.PushesFrame i x.tangle.w (applyUnary p x).tangle.w

namespace PushesForward
variable {i : Manifold.Collars.OrientedEmbedding M.inside N.inside}
  {j : Manifold.Collars.OrientedEmbedding N.inside K.inside}

lemma uniq {p q : Skein.PhasedTangle.Unary a b} (u : PushesForward i p) (v : PushesForward i q) :
    p = q := by
  have e (x) := act_eq ((u.models x).unique (v.models x))
  refine Insertion.unphased_ext (fun _ => congrArg Manifold.Collars.OrientedEmbedding.f
      (u.leg.trans v.leg.symm)) ?_
  funext x
  exact (p.underlying_insert (fun k => unphasedDecoratedTangle a (x k))).symm.trans <|
    (congrArg DecoratedTangle.tangle (e (unphasedDecoratedTangle a (x ())))).trans (q.underlying_insert _)

lemma nest {p : Skein.PhasedTangle.Unary a b} {q : Skein.PhasedTangle.Unary b d}
    (u : PushesForward i p) (v : PushesForward j q) :
    PushesForward (i.comp j) (Skein.CylinderMovie.nest q p) where
  leg := by rw [nest_e,u.leg,v.leg]
  models x := by
    rw [nest_applyUnary, (v.models _).eq, (u.models x).eq, ← Skein.FramedCurve.pushesFrame_then]
    exact .canonical ..

lemma of_surj (p : Skein.PhasedTangle.Unary a b) (hi : p.placements () = i)
    (s : Function.Surjective i.f) :
    PushesForward i p :=
  ⟨hi, fun x =>
    ⟨by rw [← hi]; exact congrArg Field.frame (p.pull_insert (fun _ => x) ()),
     fun z h => (h (s z)).elim⟩⟩

end PushesForward

abbrev TangleCategory (F : GlobalDiagram .bare) (a : Background .bare M) := (actual F a).indexed

abbrev pushFunctor (F : GlobalDiagram .bare) (p : Skein.PhasedTangle.Unary a b) :
    TangleCategory F a ⟶ TangleCategory F b :=
  strict (push F p)

lemma pushFunctor_nest (p : Skein.PhasedTangle.Unary a b) (q : Skein.PhasedTangle.Unary b d) :
    pushFunctor F (nest q p) = pushFunctor F p ≫ pushFunctor F q := by
  rw [pushFunctor, push_nest, strict_comp]

lemma pushFunctor_self :
    pushFunctor F (selfOp a) = 𝟙 (TangleCategory F a) := by rw [pushFunctor,push_self,strict_id]

def IsPushFunctor (i : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (r : TangleCategory F a ⟶ TangleCategory F b) :
    Prop :=
  ∃ p, PushesForward i p ∧ pushFunctor F p = r

namespace IsPushFunctor
variable {i : Manifold.Collars.OrientedEmbedding M.inside N.inside}
  {j : Manifold.Collars.OrientedEmbedding N.inside K.inside}

lemma uniq {r r' : TangleCategory F a ⟶ TangleCategory F b} :
    IsPushFunctor i r → IsPushFunctor i r' → r = r' := by
  rintro ⟨p, u, rfl⟩ ⟨q, v, rfl⟩
  rw [u.uniq v]

lemma seq {r : TangleCategory F a ⟶ TangleCategory F b} {s : TangleCategory F b ⟶
      TangleCategory F d} :
    IsPushFunctor i r → IsPushFunctor j s → IsPushFunctor (i.comp j) (r ≫ s) := by
  rintro ⟨p, u, rfl⟩ ⟨q, v, rfl⟩
  exact ⟨_, u.nest v, pushFunctor_nest ..⟩

lemma models {r : TangleCategory F a ⟶ TangleCategory F b} (h : IsPushFunctor i r) (x) :
    Skein.FramedCurve.PushesFrame i x.tangle.w (r.obj x).tangle.w := by
  obtain ⟨_, u, rfl⟩ := h
  exact u.models x

lemma refl : IsPushFunctor (.refl _) (𝟙 (TangleCategory F a)) :=
  ⟨_, PushesForward.of_surj (selfOp a) rfl Function.surjective_id, pushFunctor_self⟩

lemma inv {r : TangleCategory F a ⟶ TangleCategory F b} {s : TangleCategory F b ⟶
      TangleCategory F a}
    {k : Manifold.Collars.OrientedEmbedding N.inside M.inside} (u : IsPushFunctor i r)
      (v : IsPushFunctor k s)
    (l : (i.comp k).f = id) (h : (k.comp i).f = id) :
    IsIso r := by
  refine ⟨s, ?_, ?_⟩
  · have t := u.seq v
    rw [show i.comp k = .refl _ from Manifold.Collars.OrientedEmbedding.ext_fun l] at t
    exact t.uniq refl
  · have t := v.seq u
    rw [show k.comp i = .refl _ from Manifold.Collars.OrientedEmbedding.ext_fun h] at t
    exact t.uniq refl

lemma of_spanning {p q : BoundaryColor .bare} (r : UnaryEmbedding p q) (s : r.Spans) :
    IsPushFunctor r.ambient (actualFunctor F r.unaryExpression) := by
  refine ⟨_, ?_, rfl⟩
  rw [unaryOp_eq]
  exact ⟨rfl, r.carries s⟩

lemma placementFunctor {p q : Skein.TangleCategory.Configuration Y}
    {p' q' : Skein.TangleCategory.Configuration Y'} (i : Manifold.Collars.OrientedEmbedding Y Y')
    (l : pushConfig i p = p') (r : pushConfig i q = q') :
    IsPushFunctor i.onCylinder (PlanarLines.placementFunctor i l r F) := by
  refine ⟨_, ⟨Manifold.Collars.OrientedEmbedding.ext_fun (placeWire_place i l r), ?_⟩, rfl⟩
  intro x
  have f := placeWire_transportsFrame i l r x
  exact ⟨f.read, fun _ h => by_contra fun k => h (f.reach k)⟩

end IsPushFunctor

def retag {a' : Background .bare M} (ha : a = a') : Skein.PhasedTangle.Unary a a' :=
  ha ▸ selfOp a

lemma isPushFunctor_retag {a' : Background .bare M} (ha : a = a') :
    IsPushFunctor (.refl _) (pushFunctor F (retag ha)) := by
  subst a'; rw [show retag (a := a) rfl = selfOp a from rfl, pushFunctor_self]
  exact .refl

lemma iso_retag {a' : Background .bare M} (ha : a = a') :
    IsIso (pushFunctor F (retag ha)) :=
  (isPushFunctor_retag ha).inv (isPushFunctor_retag ha.symm) rfl rfl

lemma boundary_sig_eq (p q : SurfacePoints .bare Y) :
    (intervalColor p q).background = (Boundary.bare p.points q.points).signature :=
  Background.unphased_ext (ends_p p q)

def retagTangle (p q : SurfacePoints .bare Y) :=
  retag (boundary_sig_eq p q)

abbrev retagFunctor (F : GlobalDiagram .bare) (p q : SurfacePoints .bare Y) :
    actualCategory F (intervalColor p q) ⟶ EdgeCategory F p.points q.points :=
  pushFunctor F (retagTangle p q)

lemma isoRetagFunctor (F : GlobalDiagram .bare) (p q : SurfacePoints .bare Y) :
    IsIso (retagFunctor F p q) := iso_retag _

def CornerLabels.tangleRealization (x : CornerLabels C) (u : SideOperations)
    (F : GlobalDiagram .bare) :
    TangleRealization F C (x.stackingCategories u F) where
  read ν μ := retagFunctor F (C.endpointsAt ν) (C.endpointsAt μ)
  fullyFaithful ν μ := by
    have := isoRetagFunctor F (C.endpointsAt ν) (C.endpointsAt μ)
    exact qff_of_iso (retagFunctor ..)
  surj ν μ := by
    have := isoRetagFunctor F (C.endpointsAt ν) (C.endpointsAt μ)
    exact (obj_bij_of_iso (retagFunctor ..)).surjective

lemma planarMatching_square {i : Manifold.Collars.OrientedEmbedding Y Y'}
    {p q : SurfacePoints .bare Y} {p' q' : SurfacePoints .bare Y'}
    (hp : PushesMarking i p p') (hq : PushesMarking i q q')
    (l : pushConfig i p.points = p'.points) (r : pushConfig i q.points = q'.points) :
    actualFunctor F (cylinderRoute hp hq).unaryExpression ≫ retagFunctor F p' q' =
      retagFunctor F p q ≫ placementFunctor i l r F :=
  ((IsPushFunctor.of_spanning _ (fun _ => Function.surjective_id)).seq
    (isPushFunctor_retag (boundary_sig_eq ..))).uniq
    ((isPushFunctor_retag (boundary_sig_eq ..)).seq (IsPushFunctor.placementFunctor i l r))

lemma send_models (i : Manifold.Collars.OrientedEmbedding Y Y')
    (p : Skein.TangleCategory.Configuration Y) :
    Skein.FramedCurve.PushesFrame i p.w (pushConfig i p).w :=
  ⟨pushConfig_read .., fun _ h => pushConfig_off h p⟩

lemma GeometricComparison.row_eq {c : DiagramEmbedding C C'} (g : GeometricComparison c) (ν) :
    pushConfig c.port.inc (C.endpoints.endpoints ν) = C'.endpoints.endpoints ν :=
  Skein.FramedFamily.spot_ext ((send_models ..).unique (g.ok.carries_row g.src g.tgt ν))

lemma GeometricComparison.readoutCompatibility {c : DiagramEmbedding C C'}
    (g : GeometricComparison c)
    (x : CornerLabels C) (u : SideOperations) (F : GlobalDiagram .bare) :
    ReadoutCompatibility (x.tangleRealization u F) ((g.move x).tangleRealization u F)
      (g.realizedStackingMap x u F) c where
  row_eq := g.row_eq
  square ν μ := planarMatching_square (g.route ν) (g.route μ) (g.row_eq ν) (g.row_eq μ)

variable {P : Topology.Prism}

private lemma same_retraction {A B : MarkedDG} {i : A ⟶ B} {p q : B ⟶ A}
    (d : DKEquivalence i) (m : i ≫ p = 𝟙 A) (n : i ≫ q = 𝟙 A) :
    NaturallyIso p q := by
  obtain ⟨g, -, u, -⟩ := backExists d
  have v := u.post p
  have w := u.post q
  rw [assoc, m, id_comp] at v
  rw [assoc, n, id_comp] at w
  exact v.symm.trans w

lemma sample_const (s : IsLocal F) (a : Background .bare M) (u v : P) :
    NaturallyIso (strict (sample F (Skein.SpatialAlgebra.constantFamily P a) u))
      (strict (sample F (Skein.SpatialAlgebra.constantFamily P a) v)) := by
  apply same_retraction ((dk_strict _).mpr (s.extendConstant a P)) <;>
    rw [←strict_comp, extendConstant_sample, strict_id]

lemma comparisonPP (s : IsLocal F) {f : P → Skein.PhasedTangle.Unary a b} (w : InsertionPlot f)
    (u v : P) :
    NaturallyIso (pushFunctor F (f u)) (pushFunctor F (f v)) := by
  let g :
      Skein.SpatialAlgebra.Unary (Skein.SpatialAlgebra.constantFamily P a)
        (Skein.SpatialAlgebra.constantFamily P b) :=
    plainOperationFamily f w
  have e (t : P) :
      strict (Skein.SpatialAlgebra.extendConstant F a P ≫ fiberUnary F g) ≫ strict (sample F (Skein.SpatialAlgebra.constantFamily P b) t) =
        pushFunctor F (f t) := by
    rw [←strict_comp, assoc, ←sample_push, ←assoc, extendConstant_sample, id_comp]
    rfl
  rw [←e u, ←e v]
  exact (sample_const s b u v).pre _

private lemma ppEdge :
    Reparam (Skein.FramedFamily.vec ℝ) Skein.FramedFamily.R (id : unitInterval → unitInterval) :=
  SmoothChangeOn.reparam (show SmoothChangeOn (Skein.FramedFamily.vec ℝ) Skein.FramedFamily.R
      unitInterval unitInterval id from
    ⟨Set.mapsTo_id _, fun x _ => (Skein.FramedFamily.smoothAt_id (A := Skein.FramedFamily.R) (x := x)).smoothGermWithin⟩)

lemma comparisonWide (s : IsLocal F) {f : ℝ → Skein.PhasedTangle.Unary a b}
    (w : InsertionFamilyOn Skein.FramedFamily.R unitInterval f) :
    NaturallyIso (pushFunctor F (f 0)) (pushFunctor F (f 1)) :=
  comparisonPP s (P := Topology.Prism.interval) (f := fun u => f u.val)
    (w.family.reparam ppEdge).plot 0 1

private lemma warpedFullyFaithful {A B : MarkedDG} {f : A ⟶ B} {g : B ⟶ A}
    (l : NaturallyIso (𝟙 A) (f ≫ g)) (r : NaturallyIso (𝟙 B) (g ≫ f)) :
    QuasiFullyFaithful f := by
  have h x y := l.fullyFaithful (qff_of_iso _) x y
  have k x y := (r.fullyFaithful (qff_of_iso _) x y).1
  intro x y
  constructor
  · intro a b e
    apply (h x y).1
    rw [comp_map, comp_map, e]
  · intro z
    obtain ⟨a, h⟩ := (h x y).2 (g.map z)
    refine ⟨a, k _ _ ?_⟩
    rw [comp_map] at h
    rw [comp_map, comp_map, h]

lemma comparisonStays (s : IsLocal F) (p : Skein.PhasedTangle.Unary a a)
    (x : DecoratedTangle a) (hx : applyUnary p x = x)
    (g : AdmitsCollarMotion.Stays x.tangle.w (p.placements ())) :
    NaturallyIso (𝟙 _) (pushFunctor F p) := by
  obtain ⟨f, h0, h1, w, r⟩ := g
  let d (t : ℝ) : InsertionSample (fun _ : Unit => a) a :=
    ⟨fun _ => f t, fun _ _ e => (e rfl).elim, fun _ => x, x, fun _ => r t⟩
  have dw : InsertionFamilyOn Skein.FramedFamily.R unitInterval (fun t => (d t).insertion) := by
    refine InsertionSmooth.familyOn (fun _ => w) (fun _ _ => x) (fun _ => .const _) ?_
    erw [show (fun t => (d t).insertion.insert (fun _ => x)) = fun _ => x from
      funext fun t => (d t).insert_inputs]
    exact .const x
  have v := comparisonWide s dw
  have v0 : (d 0).insertion = selfOp a :=
    Insertion.insertionSample_ext (funext fun _ => h0) _ (d 0).insert_inputs
  have v1 : (d 1).insertion = p :=
    Insertion.insertionSample_ext (funext fun _ => h1) _ ((d 1).insert_inputs.trans hx.symm)
  rwa [v0, v1, pushFunctor_self] at v

lemma IsPushFunctor.retrim (s : IsLocal F) {i : Manifold.Collars.OrientedEmbedding M.inside
      N.inside}
    {r : TangleCategory F a ⟶ TangleCategory F b}
    (h : IsPushFunctor i r) (x : DecoratedTangle a) (g : AdmitsCollarMotion i
        (support x.tangle.w)) :
    QuasiFullyFaithful r := by
  obtain ⟨p, u, rfl⟩ := h
  obtain ⟨j, k, v, w⟩ := g.inverse (u.models x)
  let z := applyUnary p x
  let d : InsertionSample (fun _ : Unit => b) a :=
    ⟨fun _ => j, fun _ _ e => (e rfl).elim, fun _ => z, x, fun _ => k⟩
  apply warpedFullyFaithful (g := pushFunctor F d.insertion)
  · rw [← pushFunctor_nest]
    apply comparisonStays s _ x d.insert_inputs
    rw [nest_e, u.leg]; exact v
  · rw [← pushFunctor_nest]
    apply comparisonStays s _ z (congrArg (applyUnary p) d.insert_inputs)
    rw [nest_e, u.leg]; exact w

abbrev nearConf (e : Bool) (p : Skein.TangleCategory.Configuration Y) :=
  cond e p (emptyConfig Y)

abbrev farConf (e : Bool) (p : Skein.TangleCategory.Configuration Y) :=
  cond e (emptyConfig Y) p

abbrev oneSidedSite (e : Bool) (p : Skein.TangleCategory.Configuration Y) :=
  (Boundary.bare (nearConf e p) (farConf e p)).signature

lemma end_site_eq (e : Bool) (p : Skein.TangleCategory.Configuration Y) :
    (endpointAction e (endpointConfiguration p)).background = oneSidedSite e p :=
  (boundary_sig_eq ..).trans (by cases e <;> rfl)

def endPlacement (e : Bool) (p : Skein.TangleCategory.Configuration Y) :
    Skein.PhasedTangle.Unary (endpointDiagram e (endpointConfiguration p)).background
      (oneSidedSite e p) :=
  nest (retag (end_site_eq ..)) (endpointUnary ..)

abbrev endFunctor (F : GlobalDiagram .bare) (e : Bool) (p : Skein.TangleCategory.Configuration Y) :
    actualCategory F (endpointDiagram e (endpointConfiguration p)) ⟶ TangleCategory F
      (oneSidedSite e p) :=
  pushFunctor F (endPlacement e p)

lemma endPlacement_isPushFunctor (e : Bool) (p : Skein.TangleCategory.Configuration Y) :
    IsPushFunctor ((endpointUnary e (endpointConfiguration p)).placements ())
      (endFunctor F e p) := by
  unfold endFunctor endPlacement
  rw [pushFunctor_nest]
  exact (IsPushFunctor.seq ⟨_, PushesForward.of_surj (endpointUnary e (endpointConfiguration p)) rfl
        Function.surjective_id, rfl⟩
    (isPushFunctor_retag (end_site_eq ..)))

lemma send_blank (i : Manifold.Collars.OrientedEmbedding Y Y') :
    pushConfig i (emptyConfig Y) = emptyConfig Y' :=
  Skein.FramedFamily.spot_ext ((send_models i _).unique ⟨rfl, fun _ _ => rfl⟩)

lemma send_then {Y'' : Manifold.Collars.OrientedManifold 2}
    (i : Manifold.Collars.OrientedEmbedding Y Y') (j : Manifold.Collars.OrientedEmbedding Y' Y'')
    (p : Skein.TangleCategory.Configuration Y) :
    pushConfig j (pushConfig i p) = pushConfig (i.comp j) p :=
  Skein.FramedFamily.spot_ext (by rw [(send_models j _).eq, (send_models i _).eq,
    (send_models (i.comp j) _).eq, Skein.FramedCurve.pushesFrame_then])

lemma send_near (i : Manifold.Collars.OrientedEmbedding Y Y')
    {p : Skein.TangleCategory.Configuration Y} {q : Skein.TangleCategory.Configuration Y'}
    (e : Bool) (h : pushConfig i p = q) :
    pushConfig i (nearConf e p) = nearConf e q := by
  cases e; exact send_blank i; exact h

lemma send_far (i : Manifold.Collars.OrientedEmbedding Y Y')
    {p : Skein.TangleCategory.Configuration Y} {q : Skein.TangleCategory.Configuration Y'}
    (e : Bool) (h : pushConfig i p = q) :
    pushConfig i (farConf e p) = farConf e q := by
  cases e; exact h; exact send_blank i

namespace CornerRealization
variable (C : SeparatingDiagram L) (e : Bool)

abbrev mergedPortConfig (ν) := placedConfig C.endpoints (C.sectorMerge e).mergedPort ν

abbrev mid (ν) := pushConfig (C.sectorMerge e).entry.inc (C.endpoints.endpoints ν)

abbrev targetEmbedding := (C.sectorMerge e).sink.plateMap

lemma route (ν) :
    PushesMarking (C.sectorMerge e).mergedPort.plateMap (C.endpointsAt ν)
      (endpointConfiguration (mergedPortConfig C e ν)) :=
  endpointConfiguration_routed (send_models ..)

abbrev enter (ν) :
    UnaryEmbedding (C.endpointAction e ν) (endpointDiagram e (endpointConfiguration (mid C e ν))) :=
  (C.sideExtension e).route e (endpointConfiguration_routed (send_models ..))

abbrev land (ν) :
    UnaryEmbedding (C.endpointAction e ν) (endpointDiagram e (endpointConfiguration
          (mergedPortConfig C e ν))) :=
  (C.extendToSlab e).route e (route C e ν)

abbrev mergeMap (F : GlobalDiagram .bare) (ν) :
    actualCategory F (C.endpointAction e ν) ⟶ OneSidedCategory F e (mergedPortConfig C e ν) :=
  actualFunctor F (land C e ν).unaryExpression ≫ endFunctor F e _

abbrev cornerFunctor (F : GlobalDiagram .bare) (ν) :=
  actualFunctor F (CornerRealization.enter C e ν).unaryExpression ≫ endFunctor F e _

abbrev cornerPlacement (ν) :=
  (CornerRealization.enter C e ν).ambient.comp
    ((endpointUnary e (endpointConfiguration (mid C e ν))).placements ())

abbrev mergeSlot (ν) :=
  (land C e ν).ambient.comp ((endpointUnary e (endpointConfiguration
          (mergedPortConfig C e ν))).placements ())

lemma isPushFunctor_cornerFunctor (ν) : IsPushFunctor (cornerPlacement C e ν) (cornerFunctor C e F ν) :=
  (IsPushFunctor.of_spanning _ (fun _ => Function.surjective_id)).seq
    (endPlacement_isPushFunctor ..)

lemma merge_isPushFunctor (ν) : IsPushFunctor (mergeSlot C e ν) (mergeMap C e F ν) :=
  (IsPushFunctor.of_spanning _ (fun _ => Function.surjective_id)).seq
    (endPlacement_isPushFunctor ..)

lemma mergeFullyFaithful {s : IsLocal F} (w : PlacementLaws s) (ok : C.Compatible) (ν) :
    QuasiFullyFaithful (mergeMap C e F ν) := by
  have m : pushConfig (targetEmbedding C e) (mid C e ν) = mergedPortConfig C e ν :=
    send_then ..
  have f : mergeMap C e F ν = cornerFunctor C e F ν ≫
      placementFunctor (targetEmbedding C e) (send_near _ e m) (send_far _ e m) F :=
    (merge_isPushFunctor ..).uniq ((isPushFunctor_cornerFunctor ..).seq (IsPushFunctor.placementFunctor _ _ _))
  rw [f]
  refine QuasiFullyFaithful.comp ?_ (w.placementFunctor_fullyFaithful (C.sectorMerge e).mid _ _ _)
  apply (isPushFunctor_cornerFunctor ..).retrim s (ok.sleeve e ν)
  cases e
  · exact ok.admitsCollarMotion false ν
  · exact ok.admitsCollarMotion true ν

lemma merge_frame (ok : C.Compatible) (ν) :
    let w := ((mergeMap C e F ν).obj (ok.sleeve e ν)).tangle.w
    PlanarProjection w ∧ MatchesNearEnds w {x | x.1 = ν} (placedPoint C.endpoints (C.sectorMerge e).mergedPort) (fun _ => !e)
      (baseChangeMapPair L e) := by
  apply ok.skin
  have c := (merge_isPushFunctor (F := F) C e ν).models (ok.sleeve e ν)
  cases e <;> exact c

end CornerRealization

abbrev endSite (e : Bool) (p : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) :=
  endpointDiagram e (endpointConfiguration p)

abbrev boundaryChamber (p q : Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) :=
  intervalColor (endpointConfiguration p) (endpointConfiguration q)

def chamberAction (u : SideOperations) (b : Bool → Skein.TangleCategory.Configuration
      Manifold.Collars.planeDisk) (e ν μ : Bool) :
    BinaryExpression (boundaryChamber (b ν) (b μ))
      (endSite e (b (inRow e ν μ))) (endSite e (b (outRow e ν μ))) :=
  match e with
  | false => (standardPage false Manifold.Collars.planeDisk).leftAttachment _ _ (u false)
  | true => (standardPage true Manifold.Collars.planeDisk).rightAttachment _ _ (u true)

def ComparisonWithStack (s : IsLocal F) (u : SideOperations) :=
  ∀ (b : Bool → Skein.TangleCategory.Configuration Manifold.Collars.planeDisk) (e ν μ : Bool)
    (z : ClosedExpression (endSite e (b (inRow e ν μ)))),
    NaturallyIso
      (actualFunctor F ((chamberAction u b e ν μ).right z) ≫ endFunctor F e _)
      (retagFunctor F (endpointConfiguration (b ν)) (endpointConfiguration (b μ)) ≫
        actionFunctor s b e ν μ ((endFunctor F e _).obj (decoratedTangle z.wire)))

namespace CornerRealization

variable {s : IsLocal F} {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
variable (S : ComparisonSpan F E)
variable (x : CornerLabels C) {u : SideOperations}

private lemma paste
    {A B C D X Y : MarkedDG}
    {s : A ⟶ X} {t : B ⟶ Y} {d : A ⟶ B} {l : X ⟶ Y}
    {b : B ⟶ D} {p : Y ⟶ C} {k : D ⟶ C}
    {r : A ⟶ D}
    (a : NaturallyIso (s ≫ l) (d ≫ t))
    (h : NaturallyIso (t ≫ p) (b ≫ k))
    (e : d ≫ b = r) :
    NaturallyIso (s ≫ l ≫ p) (r ≫ k) := by
  rw [← assoc]
  refine (a.post p).trans ?_
  rw [assoc, ←e, assoc]
  exact h.pre d

private lemma match_chamberAction (C : SeparatingDiagram L) (e ν μ) :
    IsIntertwiner (CornerLabels.load C u e ν μ) (chamberAction u (mergedPortConfig C e) e ν μ)
      (cylinderRoute (route C e ν) (route C e μ))
      (land C e _) (land C e _) := by
  cases e
  · exact (C.extendToSlab false).shearWest (route C false ν) (route C false μ) _
  · exact (C.extendToSlab true).shearEast (route C true ν) (route C true μ) _

private lemma read_stub (e ν : Bool) :
    (mergeMap C e F ν).obj (decoratedTangle (x e ν).wire) =
      (endFunctor F e _).obj (decoratedTangle ((land C e ν).sendClosedExpression
            (x e ν)).wire) := by
  rw [(land C e ν).sendClosedExpression_wire]
  rfl

include S

lemma square (B : ComparisonWithStack s u) (e ν μ) :
    NaturallyIso
      (actualFunctor F (x.toSide u e ν μ) ≫ mergeMap C e F _)
      ((retagFunctor F (C.endpointsAt ν) (C.endpointsAt μ) ≫
          placementFunctor (C.sectorMerge e).mergedPort.plateMap rfl rfl F) ≫
        actionFunctor s (mergedPortConfig C e) e ν μ
          ((mergeMap C e F _).obj (decoratedTangle (x e _).wire))) := by
  rw [read_stub]
  exact paste
    (slash_naturallyIso S ((match_chamberAction C e ν μ).right (x e _)))
    (B _ e ν μ _)
    (planarMatching_square (route C e ν) (route C e μ) rfl rfl)

def sideCalibration (B : ComparisonWithStack s u) (w : PlacementLaws s) {ok : C.Compatible}
    (hx : x.Fits ok) (e : Bool) : SideCalibration s (x.tangleRealization u F) e where
  mergedPort := (C.sectorMerge e).mergedPort
  merge := mergeMap C e F
  fullyFaithful := mergeFullyFaithful C e w ok
  tag ν := by
    have h := merge_frame (F := F) C e ok ν
    rw [←hx] at h
    exact h
  square := square S x B e

end CornerRealization

theorem plateComparisonCriterion_comparisonWithStack [BarBaseChange] {S : PhasePair}
    (R : S.Reflection)
    {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
    (p : ComparisonSpan (S.globalDiagram .bare) E) (b : CornerBaseChange E)
    (Q : DiskCalibration (S.isLocal .bare))
    {u : SideOperations} (B : ComparisonWithStack (S.isLocal .bare) u) :
    PlateComparisonCriterion R.diskAction := by
  intro M w hw
  have g : GeometricComparison M.embed := ⟨M.src, M.tgt, M.ok⟩
  obtain ⟨x, h⟩ := CornerLabels.has M.src
  apply GeometricComparison.barComparison R g x h u w hw
  exact StackingMap.barComparison M (g.readoutCompatibility x u _) (g.bent x u p)
    (g.preservesCalibration x u p b) Q (CornerRealization.sideCalibration p x B Q.placementLaws h)
    (CornerRealization.sideCalibration p (g.move x) B Q.placementLaws (g.fits h))

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
