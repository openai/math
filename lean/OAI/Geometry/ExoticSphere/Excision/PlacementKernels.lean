import OAI.Geometry.ExoticSphere.Excision.LiftedSquares

/-!
Labeled unary and binary placements realize the associated kernels on chamber diagrams.
-/

/-! `LabeledContext` over a unit `Skein.SpatialAlgebra.Index`, with `ObjectTuple` specified. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.EnhancedSewing Skein.PhasedTangle Skein.SpatialAlgebra CollarSlots

structure LabeledContext (h : PhaseMode) where
  list : TermContext (Color (allSignatures h) Topology.Prism.unit)
  labels : ObjectTuple (Index.atCell list)

variable {h : PhaseMode}

namespace LabeledContext

abbrev chamberSpace (x : LabeledContext h) : Index (allSignatures h) := Index.atCell x.list

abbrev space (x : LabeledContext h) : ManifoldFamily :=
  ⟨x.chamberSpace.Pos, fun i => (x.chamberSpace.colors i).chamber.inside⟩

abbrev minus (x : LabeledContext h) : LabeledContext h :=
  ⟨((Skein.SpatialAlgebra.minus h).obj x.chamberSpace).fiber, fun i => (x.labels i).minus⟩

def Unframed (x : LabeledContext h) : Prop := ∀ i p, ((x.labels i).get p).tangle.w = 0

lemma Unframed.minus {x : LabeledContext h} (u : x.Unframed) : x.minus.Unframed := fun i => u i

end LabeledContext

open Skein.SpatialAlgebra.Index

structure RealizesPlacement (x y : LabeledContext h) (f : x.chamberSpace ⟶ y.chamberSpace) (d : x.space ⟶ y.space) :
    Prop where
  leg_eq : actOnObjects f x.labels = y.labels
  used (i) : i ∈ (operations f (d.next i)).used
  place (p i) : (operations f (d.next i)).placement p (used i) = d.leg i

namespace RealizesPlacement

variable {x y z : LabeledContext h} {f f' : x.chamberSpace ⟶ y.chamberSpace} {g : y.chamberSpace ⟶ z.chamberSpace}
  {d : x.space ⟶ y.space} {e : y.space ⟶ z.space}

lemma active (u : RealizesPlacement x y f d) : Active f :=
  (active_iff _).mpr fun i => ⟨_, u.used i⟩

lemma oppositeSquare (u : RealizesPlacement x y f d) (i j) :
    i ∈ (operations f j).used ↔ d.next i = j :=
  ⟨fun a => disjointUses f (u.used i) a, fun b => b ▸ u.used i⟩

lemma minus (u : RealizesPlacement x y f d) :
    RealizesPlacement x.minus y.minus ((Skein.SpatialAlgebra.minus h).map f) d.minus where
  used := u.used
  place p i := congrArg Manifold.Collars.OrientedEmbedding.neg (u.place p i)
  leg_eq := funext fun i => congrArg ObjectFamily.minus (congrFun u.leg_eq i)

lemma comp (u : RealizesPlacement x y f d) (v : RealizesPlacement y z g e) :
    RealizesPlacement x z (f ≫ g) (d ≫ e) where
  leg_eq := by rw [actOnObjects_comp,u.leg_eq,v.leg_eq]
  used i := ⟨⟨_, v.used (d.next i)⟩, u.used i⟩
  place p i := by
    refine (congrArg Leg.embedding ((operations g (e.next (d.next i))).leg_sub
      _ (disjointUses f) p (v.used _) (u.used i))).trans ?_
    exact congrArg₂ Manifold.Collars.OrientedEmbedding.comp (u.place (g.base.unop p) i)
      (v.place p (d.next i))

private lemma determines {ι : Type} [Finite ι]
    {P} {b : ι → Color (allSignatures h) P} {c : Color (allSignatures h) P}
    {m n : Operation b c} (u : m.used = n.used)
    (a : ∀ i, ObjectFamily (b i)) (w : m.evaluate a = n.evaluate a)
    (legs : ∀ p i (h₁ : i ∈ m.used) (h₂ : i ∈ n.used), m.placement p h₁ = n.placement p h₂) :
    m = n := by
  cases m; cases n; cases u
  congr 1
  refine OperationFamily.ext (fun p => Insertion.insertionSample_ext
      (funext fun i => legs p i i.prop i.prop)
      (fun i => (a i).get p) (congrArg (fun z => z.get p) w))
    (funext fun _ => funext fun _ => (Subsingleton.elim (α := Unit) ..))

lemma unique (u : RealizesPlacement x y f d) (v : RealizesPlacement x y f' d) : f = f' := by
  have t : f.base = f'.base :=
    Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
  obtain ⟨p, _⟩ := f; obtain ⟨_, _⟩ := f'; cases t
  refine Index.ext rfl fun j => determines
    (Set.ext fun i => (u.oppositeSquare i j).trans (v.oppositeSquare i j).symm)
    (fun i => (x.labels i).pull p.unop)
    (congrFun (u.leg_eq.trans v.leg_eq.symm) j) ?_
  intro q i h₁ _
  cases (u.oppositeSquare i j).mp h₁
  exact (u.place q i).trans (v.place q i).symm

lemma covers (u : RealizesPlacement x y f d) (hd : d.Bijective) (p : Topology.Prism.unit) :
    Covers f p where
  occupied i := ⟨(x.labels i).get _⟩
  total j z := by
    obtain ⟨⟨i, t⟩, w⟩ := hd.2 ⟨j, z⟩
    change (⟨_, (d.leg i).f t⟩ : Σ j, (y.space.chamberSpace j).X) = ⟨j, z⟩ at w
    cases w
    exact ⟨⟨i, u.used i⟩, t, congrArg (fun e => e.f t) (u.place p i)⟩

variable (x y) (d : x.space ⟶ y.space)
variable (a : x.Unframed) (b : y.Unframed) (hd : d.Bijective)

private def leg (j : y.chamberSpace.Pos) (i : x.chamberSpace.Pos) (e : d.next i = j) :
    Manifold.Collars.OrientedEmbedding (x.space.chamberSpace i) (y.space.chamberSpace j) :=
  e ▸ d.leg i

private lemma leg_send (j : y.chamberSpace.Pos) (i : x.chamberSpace.Pos) (e : d.next i = j) (t) :
    d.send ⟨i, t⟩ = ⟨j, (leg x y d j i e).f t⟩ := by
  cases e; rfl

private abbrev fiber (j : y.chamberSpace.Pos) : Set x.chamberSpace.Pos := {i | d.next i = j}

include a b hd

private def kernel (j : y.chamberSpace.Pos) (p : Topology.Prism.unit) :
    InsertionSample (fun i : RealizesPlacement.fiber x y d j => (x.chamberSpace.colors i).signature p)
      ((y.chamberSpace.colors j).signature p) where
  placements i := leg x y d j i i.property
  disjoint_ranges i k n := Set.disjoint_left.mpr (by
    rintro _ ⟨t, rfl⟩ ⟨s, e⟩
    have q : d.send ⟨k, s⟩ = d.send ⟨i, t⟩ := by
      rw [leg_send x y d j k k.property, leg_send x y d j i i.property, e]
    exact n (Subtype.ext (congrArg Sigma.fst (hd.1 q)).symm))
  inputs i := (x.labels i).get p
  output := (y.labels j).get p
  frame i := by rw [b,a]; rfl

omit a b hd in
private lemma regular_family {ι : Type} [Finite ι] {M : ι → Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.CollaredPiece 2}
    {s : Topology.Prism.unit → ∀ i, Background h (M i)} {t : Topology.Prism.unit → Background h N}
    (o : ∀ p, Insertion (s p) (t p)) : InsertionPlot o := by
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s = fun _ => s₀ :=
    ⟨s _, funext fun p => congrArg s (Topology.Prism.unit_eq p Topology.Prism.unit.point)⟩
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t = fun _ => t₀ :=
    ⟨t _, funext fun p => congrArg t (Topology.Prism.unit_eq p Topology.Prism.unit.point)⟩
  obtain ⟨o₀, rfl⟩ : ∃ o₀, o = fun _ => o₀ :=
    ⟨o _, funext fun p => congrArg o (Topology.Prism.unit_eq p Topology.Prism.unit.point)⟩
  exact (InsertionFamily.const o₀).plot

def realize : x.chamberSpace ⟶ y.chamberSpace :=
  event (𝟙 _) (fun j => ⟨RealizesPlacement.fiber x y d j, plainOperationFamily
    (fun p => (kernel x y d a b hd j p).insertion) (regular_family _)⟩)
    (fun _ _ _ hi hk => Eq.trans (Eq.symm hi) hk)

lemma realizes_of_placement : RealizesPlacement x y (RealizesPlacement.realize x y d a b hd) d where
  used _ := rfl
  place _ _ := rfl
  leg_eq := funext fun j => ObjectFamily.ext fun p => (kernel x y d a b hd j p).insert_inputs

end RealizesPlacement
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.Collar Skein.EnhancedSewing Skein.PhasedTangle

variable {h : PhaseMode}

lemma muted {b : BoundaryColor h} (k : b.boundaryData = 0)
    (t : Placement ctx⟦⟧.color b) :
    (Expression.configuration (ι := Fin 0) t.expression).field = 0 := by
  have e : b.Flat := by unfold BoundaryColor.Flat; rw [k]; rfl
  rw [←Placement.vac_eq t e (Set.ext fun i => Fin.elim0 i)]
  refine (Placement.vac_expression_field (ι := Fin 0) e).trans ?_
  rw [k]; exact b.region.baseline_zero

variable (F : GlobalDiagram h)

abbrev labels (x : VacuumContext h) : LabeledContext h :=
  ⟨((ComparisonSpan.projectAtUnit h).obj x.placement).fiber, index (contextDiagram F) x⟩

theorem unframed (x : VacuumContext h) : (labels F x).Unframed := by
  intro i p
  have e : ((labels F x).labels i).get p =
      Expression.configuration (ι := Fin 0) (x.emptyPlacements.term i).expression :=
    Expression.operation_act (ι := Fin 0) _ p _
  rw [e]
  exact congrArg Field.frame (muted (x.keys_zero i) (x.emptyPlacements.term i))

open Skein.SpatialAlgebra.Index
variable {x y : VacuumContext h}

private lemma traces_leg (f : RealizedMap x y) (i) :
    let n := operations ((ComparisonSpan.projectAtUnit h).map f.placement) (f.familyMap.next i)
    ∃ k : i ∈ n.used, ∀ p, n.placement p k = f.familyMap.leg i := by
  have eqn : operations ((ComparisonSpan.projectAtUnit h).map f.placement) (f.familyMap.next i) =
      (f.placementFamily.term (f.familyMap.next i)).operation Topology.Prism.unit :=
    Placement.expression_operation ..
  rw [eqn]
  obtain ⟨k, e⟩ := f.maps i
  exact ⟨k, fun _ => e⟩

theorem traces (f : RealizedMap x y) :
    RealizesPlacement (labels F x) (labels F y) ((ComparisonSpan.projectAtUnit h).map f.placement)
      f.familyMap where
  used i := (traces_leg f i).choose
  place p i := (traces_leg f i).choose_spec p
  leg_eq := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker ((chosenLift F x).arrow (chosenLift F y) f)

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.Collar Skein.EnhancedSewing

variable {h : PhaseMode} (F : GlobalDiagram h)

abbrev LabeledContext.pointedValue (x : LabeledContext h) : PointedCategory :=
  pointedCategory ((HasObjectLabels.labelledDiagram F).obj x.chamberSpace) x.labels

variable {x y z : LabeledContext h} {f : x.chamberSpace ⟶ y.chamberSpace} {d : x.space ⟶ y.space}

abbrev RealizesPlacement.map (c : RealizesPlacement x y f d) :
    x.pointedValue F ⟶ y.pointedValue F :=
  pointedMap _ _ ((HasObjectLabels.labelledDiagram F).map c.active) c.leg_eq

variable {F}

def Trace (x y : LabeledContext h) (d : x.space ⟶ y.space) (a : x.pointedValue F ⟶
      y.pointedValue F) :=
  ∃ f, ∃ c : RealizesPlacement x y f d, c.map F = a

variable {a a' : x.pointedValue F ⟶ y.pointedValue F}

lemma Trace.unique (h : Trace x y d a) (k : Trace x y d a') : a = a' := by
  obtain ⟨_, c, rfl⟩ := h
  obtain ⟨_, t, rfl⟩ := k
  cases c.unique t
  rfl

lemma Trace.comp {b e} (h : Trace x y d a) (k : Trace y z e b) :
    Trace x z (d ≫ e) (a ≫ b) := by
  obtain ⟨_, c, rfl⟩ := h
  obtain ⟨_, t, rfl⟩ := k
  exact ⟨_, c.comp t, Under.UnderMorphism.ext
    ((HasObjectLabels.labelledDiagram F).map_comp c.active t.active)⟩

lemma Trace.morita (sun : CoverGeneratedLocal (HasObjectLabels.labelledDiagram F)) (h : Trace x y d a)
    (hd : d.Bijective) : DGCat.MoritaEquivalence a.right := by
  obtain ⟨_, c, rfl⟩ := h
  exact (sun c.active (c.covers hd Topology.Prism.unit.point)).morita

variable (M : Mirror F)

abbrev reflect (x : LabeledContext h) :
    x.pointedValue F ⟶ opposite.obj (x.minus.pointedValue F) :=
  pointedMap _ _ (M.image.component x.chamberSpace) rfl

def NegativeTrace (x y : LabeledContext h) (d : x.minus.space ⟶ y.space)
    (a : x.pointedValue F ⟶ opposite.obj (y.pointedValue F)) :=
  ∃ b, Trace x.minus y d b ∧ ChamberSquare.reflect M x ≫ opposite.map b = a

variable {M}
section

variable {p q : x.pointedValue F ⟶ opposite.obj (y.pointedValue F)}
  {e : x.minus.space ⟶ y.space}

lemma NegativeTrace.unique (u : NegativeTrace M x y e p) (v : NegativeTrace M x y e q) : p = q := by
  obtain ⟨_, a, rfl⟩ := u
  obtain ⟨_, b, rfl⟩ := v
  rw [a.unique b]

lemma NegativeTrace.comp_opposite {b d} (u : NegativeTrace M x y e p) (v : Trace y z d b) :
    NegativeTrace M x z (e ≫ d) (p ≫ opposite.map b) := by
  obtain ⟨_, a, rfl⟩ := u
  exact ⟨_, a.comp v, by rw [opposite.map_comp, assoc]⟩

lemma NegativeTrace.morita (tn : DerivesOpposite) (sun : CoverGeneratedLocal (HasObjectLabels.labelledDiagram F))
    (u : NegativeTrace M x y e p) (he : e.Bijective) : DGCat.MoritaEquivalence p.right := by
  obtain ⟨b, a, rfl⟩ := u
  exact WeakEq.comp (WeakEq.iso (M.image.component x.chamberSpace)) (tn (a.morita sun he))

end

lemma Trace.comp_opposite {q e} (u : Trace x y d a) (v : NegativeTrace M y z e q) :
    NegativeTrace M x z (d.minus ≫ e) (a ≫ q) := by
  obtain ⟨_, c, rfl⟩ := u
  obtain ⟨b, t, rfl⟩ := v
  have w :
      c.map F ≫ ChamberSquare.reflect M y = ChamberSquare.reflect M x ≫
        opposite.map (c.minus.map F) :=
    Under.UnderMorphism.ext (M.image_map c.active)
  have k : Trace x.minus y.minus d.minus (c.minus.map F) := ⟨_, c.minus, rfl⟩
  exact ⟨_, k.comp t, by rw [opposite.map_comp, ←assoc (c.map F), w, assoc]⟩

variable {i j k l : VacuumContext h}

abbrev stageArrow (F : GlobalDiagram h) (g : RealizedMap i j) :
    (labels F i).pointedValue F ⟶ (labels F j).pointedValue F :=
  (chosenLift F i).arrow (chosenLift F j) g

lemma trace_arrow (F : GlobalDiagram h) (g : RealizedMap i j) :
    Trace (labels F i) (labels F j) g.familyMap (stageArrow F g) :=
  ⟨_, traces F g, rfl⟩

variable (M)
variable (tn : DerivesOpposite) (sun : CoverGeneratedLocal (HasObjectLabels.labelledDiagram F))

def oppositeMap (i j : VacuumContext h) (d : i.space.minus ⟶ j.space) (hd : d.Bijective) :
    (chosenLift F i).atPointedCategory ⟶ opposite.obj (chosenLift F j).atPointedCategory :=
  ChamberSquare.reflect M (labels F i) ≫ opposite.map
    ((RealizesPlacement.realizes_of_placement _ _ d (unframed F i).minus (unframed F j) hd).map F)

lemma negativeTrace (i j : VacuumContext h) (d : i.space.minus ⟶ j.space) (hd : d.Bijective) :
    NegativeTrace M (labels F i) (labels F j) d (oppositeMap M i j d hd) :=
  ⟨_, ⟨_, RealizesPlacement.realizes_of_placement _ _ d (unframed F i).minus (unframed F j) hd,
        rfl⟩, rfl⟩

lemma oppositeMap_commutes (g : RealizedMap i j) (r : RealizedMap k l)
    {d : i.space.minus ⟶ k.space} {e : j.space.minus ⟶ l.space}
    (hd : d.Bijective) (he : e.Bijective)
    (w : g.familyMap.minus ≫ e = d ≫ r.familyMap) :
    stageArrow F g ≫ oppositeMap M j l e he = oppositeMap M i k d hd ≫
      opposite.map (stageArrow F r) := by
  apply ((trace_arrow F g).comp_opposite (negativeTrace M j l e he)).unique
  rw [w]
  exact (negativeTrace M i k d hd).comp_opposite (trace_arrow F r)

include tn sun

lemma m_oppositeMap (i j : VacuumContext h) (d : i.space.minus ⟶ j.space) (hd : d.Bijective) :
    DGCat.MoritaEquivalence (oppositeMap M i j d hd).right :=
  (negativeTrace M i j d hd).morita tn sun hd

abbrev comparisonIso (i j : VacuumContext h) (d : i.space.minus ⟶ j.space) (hd : d.Bijective) :
    DerivedIso (chosenLift F i).atPointedCategory (opposite.obj
        (chosenLift F j).atPointedCategory) :=
  certify (f := oppositeMap M i j d hd) (m_oppositeMap M tn sun i j d hd).1

variable {p q : GeometricSquare h} (r : ReversedComparison p q)

abbrev lift : MoritaSquareMap (canonicalPointedSquare F p) (canonicalPointedSquare F q).op where
  A := oppositeMap M _ _ r.armMap r.arm_bijective
  T := oppositeMap M _ _ r.slotMap r.slot_bijective
  L := oppositeMap M _ _ r.vertexMap r.vertex_bijective
  Z := oppositeMap M _ _ r.unionMap r.union_bijective
  north := oppositeMap_commutes M p.north q.north _ _ r.north
  east := oppositeMap_commutes M p.east q.east _ _ r.east
  south := oppositeMap_commutes M p.south q.south _ _ r.south
  west := oppositeMap_commutes M p.west q.west _ _ r.west
  moritaTopLeft := m_oppositeMap M tn sun ..
  moritaTopRight := m_oppositeMap M tn sun ..
  moritaBottomLeft := m_oppositeMap M tn sun ..
  moritaBottomRight := m_oppositeMap M tn sun ..

theorem equivalent_of_cover :
    SquareEquivalence (canonicalPointedSquare F p) (canonicalPointedSquare F q).op
      (comparisonIso M tn sun p.slots q.slots r.slotMap r.slot_bijective)
      (comparisonIso M tn sun p.whole q.whole r.unionMap r.union_bijective) :=
  .step (lift M tn sun r)

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.Collar Skein.EnhancedSewing

lemma Trace.id {h} (F : GlobalDiagram h) (x : LabeledContext h) :
    Trace x x (𝟙 _) (𝟙 (x.pointedValue F)) :=
  ⟨𝟙 _, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, Under.UnderMorphism.ext ((HasObjectLabels.labelledDiagram F).map_id _)⟩

structure Singleton (h : PhaseMode) where
  site : PhasedSite h
  tangle : PhasedTangle site

variable {h : PhaseMode} (F : GlobalDiagram h)

namespace Singleton

variable (x y z : Singleton h)

abbrev chamberSpace := x.site.piece.inside

abbrev labeledContext : LabeledContext h :=
  ⟨(singleton (vertex (Skein.PhasedTangle.site x.site))).fiber,
    (ofObject (Skein.PhasedTangle.decoratedTangle x.tangle)).singleton⟩

abbrev pointedPhasedFiber : PointedCategory := pointedCategory (phasedFiber F x.site).toCategory x.tangle

abbrev minus : Singleton h := ⟨x.site.minus, x.tangle.minus⟩

abbrev compareWithContext : x.pointedPhasedFiber F ⟶ x.labeledContext.pointedValue F :=
  pointedMap _ _ (ComparisonSpan.includeGeometricFiber F x.site) rfl

abbrev singlePlacement (p : Manifold.Collars.OrientedEmbedding x.chamberSpace y.chamberSpace) :
    x.labeledContext.space ⟶ y.labeledContext.space :=
  ⟨id, fun _ => p⟩

abbrev unary (p : UnaryOp x.site y.site) (e : p.obj x.tangle = y.tangle) :
    x.pointedPhasedFiber F ⟶ y.pointedPhasedFiber F :=
  pointedMap _ _ (phasedUnary F p) e

variable {F}

abbrev flip (M : Mirror F) :
    x.pointedPhasedFiber F ⟶ opposite.obj (x.minus.pointedPhasedFiber F) :=
  pointedMap _ _ (M.rev x.site) rfl

end Singleton

variable {F} (M : Mirror F)
variable (x y z : Singleton h)

def Transfer (p : Manifold.Collars.OrientedEmbedding x.chamberSpace y.chamberSpace) (f : x.pointedPhasedFiber F ⟶ y.pointedPhasedFiber F) :=
  ∃ b, Trace x.labeledContext y.labeledContext (x.singlePlacement y p) b ∧ f ≫
    y.compareWithContext F = x.compareWithContext F ≫ b

def OppositeTransfer (p : Manifold.Collars.OrientedEmbedding x.chamberSpace.neg y.chamberSpace)
    (f : x.pointedPhasedFiber F ⟶ opposite.obj (y.pointedPhasedFiber F)) :=
  ∃ b, NegativeTrace M x.labeledContext y.labeledContext (x.minus.singlePlacement y p) b ∧
    f ≫ opposite.map (y.compareWithContext F) = x.compareWithContext F ≫ b

lemma flip_oppositeTransfer : OppositeTransfer M x x.minus (.refl _) (x.flip M) := by
  refine ⟨ChamberSquare.reflect M x.labeledContext,
    ⟨_,Trace.id F x.minus.labeledContext,by erw [opposite.map_id,comp_id]⟩,?_⟩
  apply Under.UnderMorphism.ext
  rfl

lemma unary_transfer (F : GlobalDiagram h) (p : UnaryOp x.site y.site)
    (e : p.obj x.tangle = y.tangle) :
    Transfer x y p.embedding (x.unary F y p e) := by
  let s := vertexUnary (Skein.PhasedTangle.phasedUnary p)
  have c :
      RealizesPlacement x.labeledContext y.labeledContext s.toArrow
        (x.singlePlacement y p.embedding) := {
    leg_eq := congrArg (fun u => (ofObject (Skein.PhasedTangle.decoratedTangle u)).singleton) e
    used := fun i => s.mem_atInput (u := x.labeledContext.chamberSpace.colors) i
    place := fun q i => congrArg Leg.embedding (s.leg_atInput (u := x.labeledContext.chamberSpace.colors) i q)
  }
  refine ⟨c.map F, ⟨_, c, rfl⟩, ?_⟩
  apply Under.UnderMorphism.ext
  rfl

variable {x y z M}

lemma Transfer.comp_opposite {p q f g}
    (u : Transfer x y p f) (v : OppositeTransfer M y z q g) :
    OppositeTransfer M x z (p.neg.comp q) (f ≫ g) := by
  obtain ⟨a, t, e⟩ := u
  obtain ⟨b, r, d⟩ := v
  exact ⟨_, t.comp_opposite r, by rw [assoc, d, ←assoc, e, assoc]⟩

namespace EmptySite
variable (F : GlobalDiagram h) (q : EmptySite h)

abbrev singleton (u : PhasedTangle q.a.site) : Singleton h := ⟨q.a.site, u⟩

abbrev singletonMap (u) (hu : q.inducedLabel.wire = u) :
    (labels F q.emptyContext).pointedValue F ⟶ (q.singleton u).labeledContext.pointedValue F :=
  pointedMap _ _ ((HasObjectLabels.labelledDiagram F).map (ComparisonSpan.representative_active q.a)) (by
    subst u
    exact q.pointedCategory_inducedLabel F)

@[reassoc] lemma singletonMap_eq (u hu) :
    q.includeSingleton F u hu ≫ q.singletonMap F u hu = (q.singleton u).compareWithContext F :=
  Under.UnderMorphism.ext (q.includeSingleton_pointedCategory F u hu)

lemma singletonMap_iso (u hu) : IsIso (q.singletonMap F u hu) := by
  have : IsIso (q.singletonMap F u hu).right :=
    ComparisonSpan.map_projects (HasObjectLabels.labelledDiagram F) (ComparisonSpan.representative_active q.a) (ComparisonSpan.representative_projects q.a)
  exact (Under.isoMk (f := (labels F q.emptyContext).pointedValue F)
    (g := (q.singleton u).labeledContext.pointedValue F) (asIso (q.singletonMap F u hu).right)
    (Under.w (q.singletonMap F u hu))).isIso_hom

def center (u : PhasedTangle q.a.site) :
    q.emptyContext.space ⟶ (q.singleton u).labeledContext.space :=
  FamilyMap.reindex (fun _ => (0 : Fin 1)) fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl

lemma singletonMap_trace (u hu) :
    Trace (labels F q.emptyContext) (q.singleton u).labeledContext (q.center u)
      (q.singletonMap F u hu) := by
  refine ⟨ComparisonSpan.representative q.a, ?_, rfl⟩
  exact {
    leg_eq := CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker (q.singletonMap F u hu)
    used i := by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl
    place _ i := by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl
  }

end EmptySite

attribute [local instance] EmptySite.singletonMap_iso

theorem includeSingleton_negativeTrace (i j : EmptySite h) (u v hu hv)
    {p} {b : i.pointedChamber F u ⟶ opposite.obj (j.pointedChamber F v)}
    (s : OppositeTransfer M (i.singleton u) (j.singleton v) p b)
    {d : i.emptyContext.space.minus ⟶ j.emptyContext.space}
    {a} (w : NegativeTrace M (labels F i.emptyContext) (labels F j.emptyContext) d a)
    (e : d.Component (0 : Fin 1) (0 : Fin 1) p) :
    i.includeSingleton F u hu ≫ a = b ≫ opposite.map (j.includeSingleton F v hv) := by
  have c :
      d ≫ j.center v = (i.center u).minus ≫ (i.singleton u).minus.singlePlacement
        (j.singleton v) p := by
    refine FamilyMap.ext fun k => ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    exact ⟨(0 : Fin 1), p, e.comp ((j.center v).component _), rfl⟩
  obtain ⟨_, r, bgo⟩ := s
  have l := w.comp_opposite (j.singletonMap_trace F v hv)
  rw [c] at l
  erw [←cancel_mono (opposite.map (j.singletonMap F v hv)), assoc, assoc, ←opposite.map_comp,
    EmptySite.singletonMap_eq, bgo, l.unique ((i.singletonMap_trace F u hu).comp_opposite r), EmptySite.singletonMap_eq_assoc]

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.Collar Skein.EnhancedSewing

variable {h : PhaseMode} {F : GlobalDiagram h} {E D}
variable (P : Comparison F E) (Q : Comparison F D)
variable (M : Mirror F) (tn : DerivesOpposite) (sun : CoverGeneratedLocal (HasObjectLabels.labelledDiagram F))
variable {i k : VacuumContext h}

def oppositeIso (s : PointLift (pulledDiagram E) i) (t : PointLift (pulledDiagram D) k)
    (d : i.space.minus ⟶ k.space) (hd : d.Bijective) :
    DerivedIso s.atPointedCategory (opposite.obj t.atPointedCategory) :=
  (P.comparisonIso s).symm ≪≫
    comparisonIso M tn sun i k d hd ≪≫ DerivedIso.opposite (Q.comparisonIso t)

theorem equivalent_of_comparison {p q} (s : LiftedSquare (pulledDiagram E) p)
    (t : LiftedSquare (pulledDiagram D) q)
    (r : ReversedComparison p q) :
    SquareEquivalence s.pointedSquare t.pointedSquare.op
      (oppositeIso P Q M tn sun s.T t.T r.slotMap r.slot_bijective)
      (oppositeIso P Q M tn sun s.Z t.Z r.unionMap r.union_bijective) :=
  (P.squareEquivalence s).symm.trans ((equivalent_of_cover M tn sun r).trans
      ((Q.squareEquivalence t).op tn))

lemma oppositeIso_commutes (s : PointLift (pulledDiagram E) i) (t : PointLift (pulledDiagram D) k)
    (d : i.space.minus ⟶ k.space) (hd : d.Bijective) :
    (P.comparisonIso s).hom ≫ (oppositeIso P Q M tn sun s t d hd).hom =
      mapEnd (oppositeMap M i k d hd) ≫ DerivedHom.opp (Q.comparisonIso t).hom :=
  (P.comparisonIso s).hom_inv_id_assoc _

variable (x y : EmptySite h)

lemma finish (t : PointLift (pulledDiagram D) y.emptyContext) (u v hu hv)
    {b : x.pointedChamber F u ⟶ opposite.obj (y.pointedChamber F v)}
    {p} (w : OppositeTransfer M (x.singleton u) (y.singleton v) p b)
    {d : x.emptyContext.space.minus ⟶ y.emptyContext.space}
    {a : x.pointedRow F ⟶ opposite.obj (y.pointedRow F)}
    (r : NegativeTrace M (labels F x.emptyContext) (labels F y.emptyContext) d a)
    (e : d.Component (0 : Fin 1) (0 : Fin 1) p) :
    mapEnd (x.includeSingleton F u hu) ≫ mapEnd a ≫ DerivedHom.opp (Q.comparisonIso t).hom =
      mapEnd b ≫ DerivedHom.opp (Q.label y t v hv).hom := by
  rw [← mapEnd_comp_assoc, includeSingleton_negativeTrace x y u v hu hv w r e,
    mapEnd_comp_assoc, opp_mapEnd, ← DerivedHom.opp_comp, Q.singleton_commutes]

theorem singleton_comparison (s : PointLift (pulledDiagram E) x.emptyContext)
    (t : PointLift (pulledDiagram D) y.emptyContext) (u v hu hv)
    {b : x.pointedChamber F u ⟶ opposite.obj (y.pointedChamber F v)}
    {p} (w : OppositeTransfer M (x.singleton u) (y.singleton v) p b)
    (d : x.emptyContext.space.minus ⟶ y.emptyContext.space) (hd : d.Bijective)
    (e : d.Component (0 : Fin 1) (0 : Fin 1) p) :
    (P.label x s u hu).hom ≫ (oppositeIso P Q M tn sun s t d hd).hom =
      mapEnd b ≫ DerivedHom.opp (Q.label y t v hv).hom := by
  rw [← P.singleton_commutes_assoc, oppositeIso_commutes]
  exact finish Q M x y t u v hu hv w (negativeTrace M x.emptyContext y.emptyContext d hd) e

theorem naturality_at_singleton (s : PointLift (pulledDiagram E) x.emptyContext)
    (z : PointLift (pulledDiagram E) i)
    (r : RealizedMap x.emptyContext i) (t : PointLift (pulledDiagram D) y.emptyContext) (u v hu hv)
    {b : x.pointedChamber F u ⟶ opposite.obj (y.pointedChamber F v)}
    {p} (w : OppositeTransfer M (x.singleton u) (y.singleton v) p b)
    (d : i.space.minus ⟶ y.emptyContext.space) (hd : d.Bijective)
    (e : (r.familyMap.minus ≫ d).Component (0 : Fin 1) (0 : Fin 1) p) :
    ((P.label x s u hu).hom ≫ mapEnd (s.arrow z r)) ≫
        (oppositeIso P Q M tn sun z t d hd).hom =
      mapEnd b ≫ DerivedHom.opp (Q.label y t v hv).hom := by
  rw [assoc, ← P.singleton_commutes_assoc, P.natural_assoc, oppositeIso_commutes,
    ← mapEnd_comp_assoc _ (oppositeMap M i y.emptyContext d hd)]
  exact finish Q M x y t u v hu hv w
    ((trace_arrow F r).comp_opposite (negativeTrace M i y.emptyContext d hd)) e

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
