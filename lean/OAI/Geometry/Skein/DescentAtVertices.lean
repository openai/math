import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.FlaggedSlots.HorizontalTransport
import OAI.Geometry.Skein.CouponArray.AxialIsotopies
import OAI.Geometry.Skein.DiskDensity.Density
import OAI.Geometry.Skein.DiskDescent.RoofCriterion
import OAI.Geometry.Skein.FramedDisk.RadialContraction
import OAI.Geometry.Skein.SpatialAlgebra.CalibratedModel
import OAI.Geometry.Skein.SpatialAlgebra.DiskAction

/-!
The disk action yields agreement of the restricted comparison maps at vertices of a marked surface
diagram.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DiskDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra ExoticSphere.Decomposition
  EnhancedSewing PhasedTangle Cylinder Isotopy
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {F : GlobalDiagram h}

abbrev contextFunctor (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)
    (p : Topology.Prism) :
    Generation.CylinderTerms h Y p ⥤ SurfaceContexts h Y :=
  Grothendieck.fiberInclusion (DiskDensity.contextDiagram h Y) (.op p)

lemma tightContextFunctor (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)
    (p : Topology.Prism) :
    PreservesSlots (contextFunctor h Y p) :=
  (Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots

lemma length_arity (x : SurfaceContexts h Y) : arity x = x.fiber.obj.len :=
  Nat.card_fin _

lemma inducedDiagram_strong (s : IsLocal F) : (InducedDiagram Y F).named.Strong :=
  by
    intro x y z p q d
    have t := s.strong ((IndexedBoundary.directOperationFunctor_tight h Y).cuts d)
    rw [reflect_split] at t
    exact t

lemma empty_contextFunctor (x : SurfaceContexts h Y) (l : arity x = 0) :
    x = (contextFunctor h Y x.base.unop).obj (Generation.empty ..) := by
  rw [length_arity] at l
  obtain ⟨p, ⟨⟨_, color⟩, _⟩⟩ := x
  cases l
  have z : color = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst color
  rfl

lemma pass_step (s : IsLocal F) (x : SurfaceContexts h Y) {p : Topology.Prismᵒᵖ} (r : x.base ⟶ p) :
    WeakEq ((InducedDiagram Y F).map (DiskDensity.pullbackStep ⟨x⟩ r).active) :=
  DiskDensity.stable_evalDiagram s.labelledDiagram.prismLocal r x.fiber

lemma propagate (s : IsLocal F) (c : CoverGeneratedLocal F) (k : ContainsDisks Y)
    (P : SurfaceContexts h Y → Prop)
    (reflect : ∀ ⦃x y : SurfaceContexts h Y⦄ ⦃f : x ⟶ y⦄ (a : Active f),
      WeakEq ((InducedDiagram Y F).map a) → P y → P x)
    (cut : ∀ ⦃x y z : SurfaceContexts h Y⦄ ⦃f : x ⟶ y⦄ ⦃g : x ⟶ z⦄, Cuts f g → P y → P z → P x)
    (sing : ∀ a : Generation.Color h Y Topology.Prism.unit, P (DiskDescent.singleton a))
      (x : SurfaceContexts h Y) :
    P x := by
  have little (x : SurfaceContexts h Y) (l : arity x = 1) : P x := by
    refine reflect _ (pass_step s x (Topology.Prism.const Topology.Prism.unit x.base.unop.point).op)
      ?_
    have all (y : SurfaceContexts h Y) (v : y.base = .op Topology.Prism.unit)
        (k : y.fiber.obj.len = 1) :
        P y := by
      obtain ⟨a, rfl⟩ := is_singleton y v k
      exact sing a
    exact all _ rfl ((length_arity x).symm.trans l)
  induction l : arity x generalizing x with
  | zero =>
    rw [empty_contextFunctor x l]
    obtain ⟨d, hd⟩ := k
    have nv : ∀ z : (Y (d 0)).X, False := by
      rw [show Y (d 0) = DiskDensity.Disks 0 from congrFun hd 0]
      intro z
      exact Fin.elim0 z.1
    let m : DisjointPlacements (fun _ : Fin 0 => Manifold.Collars.planeDisk) (Y (d 0)) :=
      ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
    let p : EndpointFamily h (Y (d 0)) x.base.unop :=
      .stationary _ (m.markedPoint (fun i => Fin.elim0 i))
    let a := (tightContextFunctor h Y _).active (Generation.active_through _ _ p)
    refine reflect a ?_
      (little _ (length_arity _))
    exact c.labelledDiagram s ((IndexedBoundary.directOperationFunctor_tight h Y).active a)
      (p := x.base.unop.point)
      ⟨fun i => Fin.elim0 i, fun _ z => (nv z.1).elim⟩
  | succ n ih =>
    by_cases nil : IsEmpty (Slot x)
    · rw [arity_eq_zero.mpr nil] at l
      cases l
    obtain ⟨i⟩ := not_isEmpty_iff.mp nil
    obtain ⟨p, hp⟩ := ProjectionFrom.exists_live ({i} : Set (Slot x))
    obtain ⟨q, hq⟩ := ProjectionFrom.exists_live (live p.map)ᶜ
    let d : Cuts p.map q.map := ⟨p.good, q.good, hq⟩
    have one : arity p.obj = 1 := by
      rw [← p.inert.ncard_live, hp, Set.ncard_singleton]
    refine cut d (little _ one) (ih _ ?_)
    have sum := d.arity
    omega

lemma AgreesOnDisks.still (s : IsLocal F) (c : CoverGeneratedLocal F) (k : ContainsDisks Y)
    {e : OAI.CategoryTheory.DG.RoofComparison.RoofPair (InducedDiagram Y F)} (r : AgreesOnDisks e) :
    ∀ x, e.VerticalIsoCompatible x :=
  propagate s c k _
    (fun _ _ _ _ => RoofComparison.RoofPair.VerticalIsoCompatible.reflect)
    (fun _ _ _ _ _ => RoofComparison.RoofPair.VerticalIsoCompatible.cut (inducedDiagram_strong s))
    (fun a => (r.concord a).verticalIsoCompatible)

/-! ## Reading a generator -/

open OAI.CategoryTheory.DG.MarkedDG SpatialAlgebra.IsLocal

lemma by_active {C : Type*} [Category C] [HasProjections C] (X : SplitDiagram C MarkedDG)
    {x y : C} {f g : x ⟶ y} (a : Active f) (b : Active g) (e : f = g) :
    X.map a = X.map b := by subst g; rfl

variable {P : Topology.Prism} {J : Type}

abbrev context (x : Generation.CylinderTerms h Y P) : Index (allSignatures h) :=
  (IndexedBoundary.directOperationFunctor h Y).obj ((contextFunctor h Y P).obj x)

abbrev surface (x : Generation.CylinderTerms h Y P) (j : x.obj.Pos) :
    Manifold.Collars.OrientedManifold 2 :=
  Y (x.obj.color j).i

section
variable [Finite J] {x : Generation.CylinderTerms h Y P} {i : I} {b : BoundaryPrism h (Y i) P}
    {e : J ≃ x.obj.Pos} {r : ∀ j, RectPrism P (surface x (e j)) (Y i)} {l : List J}
    {f : x ⟶ Generation.unary Y i b}

lemma directOperation_map_context (fullInputList : (Generation.term f).InputList e r l) :
    (IndexedBoundary.directOperationFunctor h Y).map ((contextFunctor h Y P).map f) =
      operationArrow (context x) e fullInputList.operationFamily := by
  refine Index.ext rfl (fun j => ?_)
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  exact fullInputList.operation

lemma tested {D : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop}
    (s : IsLocal F) (z : DKInvariant D)
    (fullInputList : (Generation.term f).InputList e r l) (a : Active ((contextFunctor h Y P).map f))
      (p : P) :
    D ((InducedDiagram Y F).named.map a) ↔ D (s.insertionMultimap (fullInputList.operationFamily.op p)).hom := by
  rw [s.insertionMultimap_at z, s.action_active z (context x) e fullInputList.operationFamily]
  exact Iff.of_eq (congrArg D (by_active (HasObjectLabels.labelledDiagram F).named
    ((IndexedBoundary.directOperationFunctor_tight h Y).active a) (active_operationArrow (context x) e fullInputList.operationFamily) (directOperation_map_context fullInputList)))

omit [Finite J] in
private lemma rise_route {A B C : Manifold.Collars.OrientedManifold 2} {u : PlacementPrism P A C}
    {v : PlacementPrism P B C}
    (k : A = B) (e : HEq u v) (p : P) : HEq (u.atPt p) (v.atPt p) := by
  subst k; subst_vars; rfl

omit [Finite J] in
lemma jointPlacement_of_commonRoute (fullInputList : (Generation.term f).InputList e r l)
    (cm : CommonRoute (f.hom.term (0 : Fin 1))) (p : P) :
    IsLocal.DisjointPlacements (fun j => (r j).rect p) := by
  intro j k
  have mem (j) : (⟨e j, r j⟩ : InputRect P (surface x) (Y i)) ∈ (Generation.term f).tiles := by
    rw [fullInputList.tiles]
    exact List.mem_map.mpr ⟨j, fullInputList.full j, rfl⟩
  obtain ⟨g, eq⟩ := cm _ (mem j) _ (mem k)
  exact ⟨congrArg Y g, rise_route (congrArg Y g) eq _⟩

lemma coherentEnd_of_commonRoute (round : ∀ i, DiskDecomposition (Y i))
    {s : IsLocal F} (z : s.CoherentDisjointPlacements)
    (fullInputList : (Generation.term f).InputList e r l) (a : Active ((contextFunctor h Y P).map f))
    (cm : CommonRoute (f.hom.term (0 : Fin 1))) :
    CoherentEnd ((InducedDiagram Y F).named.map a) := by
  let p := P.point
  rw [tested s coherentEnd_invariant fullInputList a p]
  by_cases d : ∀ j : J, hasField ((Generation.inputs x (e j)).get p)
  · refine z (fun j => round _) (round _) (l := l)
      ?_ (fullInputList.operationFamily_realizes p) ?_ (jointPlacement_of_commonRoute fullInputList cm p) d
    · rintro rfl
      rw [(Generation.term f).valid.bare, Pi.zero_apply, map_zero]
    · exact orderedStack_of_composableBoundaries
        (c := fun j => (Composition.pushedBoundary (Generation.inputs x) e r j).forget)
        (b := b.forget)
        fullInputList.full (fullInputList.spaced rfl) fullInputList.composableAlong p
  · exact coherentEnd_void ⟨fun t => d (fun j => ⟨tensorComponent t j⟩)⟩ _

lemma tightContextFunctor_coherentEnd (round : ∀ i, DiskDecomposition (Y i))
    {s : IsLocal F} (z : s.CoherentDisjointPlacements)
    (a : Active f) (cm : CommonRoute (f.hom.term (0 : Fin 1))) :
    CoherentEnd ((InducedDiagram Y F).named.map ((tightContextFunctor h Y P).active a)) := by
  let e : (Generation.term f).used ≃ x.obj.Pos :=
    ⟨Subtype.val, fun j => ⟨j, (Generation.usesAll_term f a).used j⟩, fun _ => rfl, fun _ => rfl⟩
  exact coherentEnd_of_commonRoute (e := e) round z (Generation.term f).inputList
    ((tightContextFunctor _ _ _).active a) cm

end

lemma coherentEnd_hasCommonRoutes (round : ∀ i, DiskDecomposition (Y i))
    {s : IsLocal F} (z : s.CoherentDisjointPlacements)
    {x y : SurfaceContexts h Y} (l : arity y = 1) {f : x ⟶ y} (a : Active f)
      (p : HasCommonRoutes f) :
    CoherentEnd ((InducedDiagram Y F).named.map a) := by
  obtain ⟨b, eq⟩ := is_singleton y rfl ((length_arity y).symm.trans l)
  generalize y.base = q at b eq
  subst y
  have ac : Active f.fiber := a
  have cm := p (0 : Fin 1)
  have g := (tightContextFunctor h Y q.unop).active ac
  have k := tightContextFunctor_coherentEnd round z ac cm
  have t := (DiskDensity.pullbackStep ⟨x⟩ f.base).active
  have w : DKEquivalence ((InducedDiagram Y F).named.map t) :=
    (dk_strict _).mpr (pass_step s x f.base)
  rw [by_active _ a (t.comp g) (Grothendieck.factor _ f).symm, SplitDiagram.map_comp _ t g,
      w.coherentEnd_pre]
  exact k

lemma round_coherentOnSingletons (round : ∀ i, DiskDecomposition (Y i))
    {s : IsLocal F} (z : s.CoherentDisjointPlacements) (k : CommonRouteCover h Y) :
    (k.connectedCover.pullObj (InducedDiagram Y F).named).CoherentUnary := by
  intro _ y f a one
  refine coherentEnd_hasCommonRoutes round z ?_ (k.connectedCover.active a) (k.hasCommonRoutes _)
  rw [k.connectedCover.arity_obj]
  obtain ⟨i, _, u⟩ := one
  let : Unique (Slot y) := ⟨⟨i⟩, fun j => u j trivial⟩
  exact Nat.card_unique

abbrev disks := DiskDensity.Disks

abbrev changeRoute {i j : I} (a : BoundaryPrism h (Y i) P) (g : PlacementPrism P (Y i) (Y j)) :=
  (tightContextFunctor h Y P).active (Generation.active_horizontal Y i j a g)

lemma fullyFaithful_changeRoute {s : IsLocal F} (z : DiskActionLaws s)
    {i : ℕ} (a : BoundaryPrism h (disks i) P)
    (g : PlacementPrism P (disks i) (disks 1)) :
    QuasiFullyFaithful ((InducedDiagram disks F).named.map (changeRoute (Y := disks)
          (j := 1) a g)) := by
  let e : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl,
    fun _ => Subsingleton.elim ..⟩
  have fullInputList : (Generation.term (Generation.horizontal disks i 1 a g)).InputList (e : Unit → Fin 1)
      (fun _ => ⟨g, 1⟩) [()] := ⟨by simp, rfl⟩
  rw [tested s qff_invariant (x := Generation.unary disks i a) (e := e) fullInputList
      (changeRoute (Y := disks) (j := 1) a g) P.point,
    ← qff_invariant.unary]
  have play := fullInputList.operationFamily_realizes P.point
  rw [show (Generation.term (Generation.horizontal disks i 1 a g)).phaseLog P.point = 0 from rfl,
      map_zero] at play
  erw [Realizes.unique play (g.realizes a _), s.insertionMultimap_push (g.cast a _)]
  exact (DiskDecomposition.disks i).into_plate z.cover z.fullyFaithfulPlacements _ _

end DiskDescent

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra ExoticSphere.Decomposition
  EnhancedSewing PhasedTangle Cylinder Isotopy
attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.DG.MarkedDG SpatialAlgebra.IsLocal
open scoped MonoidalCategory

variable {h : PhaseMode} {F : GlobalDiagram h}

namespace DiskDescent.SingletonComparison

abbrev V (h : PhaseMode) := SurfaceContexts h disks

section Pair
variable {P : Topology.Prism}

abbrev pairedInputs (a : Bool → BoundaryPrism h Manifold.Collars.planeDisk P) :
    Generation.CylinderTerms h disks P :=
  Generation.line (fun j : Fin 2 => ⟨1, a (j == 1)⟩)

abbrev singletonContext (a : BoundaryPrism h Manifold.Collars.planeDisk P) : V h :=
  DiskDescent.singleton ⟨1, a⟩

abbrev boundaryColor (a : BoundaryPrism h Manifold.Collars.planeDisk P) := a.color

abbrev pairContext (a : Bool → BoundaryPrism h Manifold.Collars.planeDisk P) : V h :=
  (contextFunctor h disks P).obj (pairedInputs a)

variable (a : Bool → BoundaryPrism h Manifold.Collars.planeDisk P)

abbrev west : pairContext a ⟶ singletonContext (a false) :=
  (contextFunctor _ _ _).map (Generation.cut (pairedInputs a) (0 : Fin 2))

abbrev east : pairContext a ⟶ singletonContext (a true) :=
  (contextFunctor _ _ _).map (Generation.cut (pairedInputs a) (1 : Fin 2))

lemma projections : Cuts (west a) (east a) :=
  (tightContextFunctor h disks P).cuts
    ⟨Generation.projects_cut (x := pairedInputs a) (0 : Fin 2), Generation.projects_cut
        (x := pairedInputs a) (1 : Fin 2), by
      rw [Generation.live_cut, Generation.live_cut]
      change ({1} : Set (Fin 2)) = {0}ᶜ
      ext i
      fin_cases i <;> simp⟩

lemma west_map : (IndexedBoundary.directOperationFunctor h disks).map (west a) =
    BinaryArrow.lhs (boundaryColor ∘ a) :=
  Index.ext rfl (fun _ => Composition.operation_var (Generation.inputs (pairedInputs a))
      (0 : Fin 2))

lemma east_map : (IndexedBoundary.directOperationFunctor h disks).map (east a) =
    BinaryArrow.rhs (boundaryColor ∘ a) :=
  Index.ext rfl (fun _ => Composition.operation_var (Generation.inputs (pairedInputs a))
      (1 : Fin 2))

private def inclusionTerm :
    (i : Bool) → Composition .spaced (Generation.inputs (pairedInputs a)) (a i)
  | false => Composition.var _ (0 : Fin 2)
  | true => Composition.var _ (1 : Fin 2)

private lemma constantBoundary_inclusionTerm :
    (fun i => (inclusionTerm a i).operation) = BinaryArrow.inputVar (boundaryColor ∘ a) := by
  funext i
  cases i <;> exact Composition.operation_var ..

private lemma disjoint_inputs : DisjointSupports (fun i => (inclusionTerm a i).used) := by
  change DisjointUses (fun i => (inclusionTerm a i).operation)
  rw [constantBoundary_inclusionTerm]; exact BinaryArrow.disjointUses _

variable {a} {b : BoundaryPrism h Manifold.Collars.planeDisk P}

private lemma exists_active_lift_binaryArrow {t : Composition .spaced a b} {m : Cylinder.OperationFamily a b}
    (order : t.order = [false, true]) (note : t.operation = m.total) :
    ∃ f : pairContext a ⟶ singletonContext b, Active f ∧
      (IndexedBoundary.directOperationFunctor h disks).map f = BinaryArrow.arrow m := by
  have full :
      Generation.UsesAll (pairedInputs a) 1 (t.sub (inclusionTerm a) (disjoint_inputs a)) := by
    refine (InputRect.order_sub _ _).trans ?_
    rw [show InputRect.order t.tiles = _ from order]
    rfl
  refine ⟨(contextFunctor _ _ _).map (Generation.arrow full),
    (tightContextFunctor _ _ _).active full.active, Index.ext rfl (fun _ => ?_)⟩
  change (t.sub (inclusionTerm a) (disjoint_inputs a)).operation = BinaryArrow.binaryOp m
  rw [Composition.operation_sub, note]

  have h (p : ∀ i, SpatialAlgebra.Operation ((context (pairedInputs a)).colors)
        (boundaryColor (a i)))
      (w : DisjointUses p) (e : p = BinaryArrow.inputVar (boundaryColor ∘ a)) :
      m.total.sub p w = BinaryArrow.binaryOp m := by subst p; rfl
  exact h _ _ (constantBoundary_inclusionTerm _)

private lemma by_split {C : Type*} [Category C] [HasProjections C] (X : SplitDiagram C MarkedDG)
    {x y z : C} {f f' : x ⟶ y} {g g' : x ⟶ z}
    (u : Cuts f g) (v : Cuts f' g') (e : f = f') (e' : g = g') :
    X.split u = X.split v := by subst e e'; rfl

lemma doubled {t : Composition .spaced a b} {m : Cylinder.OperationFamily a b}
    (order : t.order = [false, true]) (note : t.operation = m.total)
    (s : IsLocal F)
    (g : (InducedDiagram disks F).named ⟶ (InducedDiagram disks F).named) :
    (g.app (singletonContext (a false)) ⊗ₘ g.app (singletonContext (a true))) ≫
      (s.labeledPair m :) =
      s.labeledPair m ≫ g.app (singletonContext b) := by
  obtain ⟨f, hf, e⟩ := exists_active_lift_binaryArrow order note
  have sp : (InducedDiagram disks F).named.split (projections a) =
      (HasObjectLabels.labelledDiagram F).named.split (BinaryArrow.cuts (boundaryColor ∘ a)) :=
    by_split (HasObjectLabels.labelledDiagram F).named ((IndexedBoundary.directOperationFunctor_tight h disks).cuts (projections a))
      _ (west_map a) (east_map a)
  have k : (InducedDiagram disks F).named.split (projections a) ≫ (s.labeledPair m :) =
      (InducedDiagram disks F).named.map hf := by
    rw [sp]
    exact (s.labeledPair_pre m).trans (by_active (HasObjectLabels.labelledDiagram F).named
        (BinaryArrow.active m)
      ((IndexedBoundary.directOperationFunctor_tight h disks).active hf) e.symm)
  have := inducedDiagram_strong (Y := disks) s (projections a)
  rw [← cancel_epi ((InducedDiagram disks F).named.split (projections a)),
    ← assoc, ← g.split, assoc, k, ← assoc, k, g.natural]

end Pair

section Lift

open CylinderReparam

abbrev Shape (h : PhaseMode) := Cylinder.Boundary h Manifold.Collars.planeDisk

abbrev constantBoundary (a : Shape h) := BoundaryPrism.stationary Topology.Prism.unit a

abbrev halves := Cylinder.both OrderedPair.half.l OrderedPair.half.r

abbrev constantHeight (i : Bool) :=
  CouponArray.PlacementFamily.stationary Topology.Prism.unit (halves i)

abbrev diskPlacement (i : Bool) :
    RectPrism Topology.Prism.unit Manifold.Collars.planeDisk Manifold.Collars.planeDisk :=
  ⟨.refl .., constantHeight i⟩

lemma stack {a : Bool → DiskEdge} {b : DiskEdge} (w : IsHalfStack a b) :
    StackFamily (constantBoundary ∘ a) (constantBoundary b) [false, true] constantHeight :=
  ⟨w.full, by decide, w.order.imp (fun h _ => h),
    (List.map_id (l := [false, true])).symm ▸ w.matchesEnds.map
      (EndpointFamily.stationary _) id (fun _ _ => rfl) (fun _ _ => rfl)⟩

variable {a : Bool → Shape h} {b : Shape h}
    (w : IsHalfStack (fun i => (a i).forget) b.forget)
include w

lemma exists_disk_composition : ∃ t : Composition .spaced (constantBoundary ∘ a) (constantBoundary b),
    t.InputList id diskPlacement [false, true] := by
  cases h with
  | bare =>
    have d : IsHalfStack a b := by
      have e (p : DiskEdge) : p.forget = p := Boundary.bare_ext rfl rfl
      simpa only [e] using w
    exact ⟨_, (stack d).fullInputList⟩
  | lifted =>
    let s := stack w
    obtain ⟨t, eq⟩ :=
      Composition.any_lift (a := constantBoundary ∘ a) (b := constantBoundary b)
        compactSupportH1_disk_subsingleton s.term
    exact ⟨t, w.full, (congrArg Composition.tiles eq).trans s.fullInputList.tiles⟩

lemma comparison :
    ∃ m : Insertion (fun i => (a i).signature) b.signature, ∃ D, (h = .bare → D = 0) ∧
    Cylinder.Realizes (a := a) (b := b) (ramp Manifold.Collars.planeDisk ∘ halves) D m ∧
    ∃ t : Composition .spaced (constantBoundary ∘ a) (constantBoundary b), t.order = [false, true] ∧
      t.operation = (binaryAtVertex m).total := by
  obtain ⟨t, h⟩ := exists_disk_composition w
  let m := h.operationFamily.op Topology.Prism.unit.point
  have e : binaryAtVertex m = h.operationFamily :=
    OperationFamily.ext (fun p => by rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]; rfl) rfl
  refine ⟨m, _, ?_, h.operationFamily_realizes _, t, h.order.trans (List.map_id _),
    h.operation.trans (congrArg OperationFamily.total e).symm⟩
  rintro rfl
  rw [t.valid.bare, Pi.zero_apply, map_zero]

end Lift

abbrev inducedAction (F : GlobalDiagram h) := (InducedDiagram disks F).named

abbrev line (a : Shape h) := singletonContext (constantBoundary a)

open OAI.CategoryTheory.DG.MarkedDG.IdentityLift

variable {s : IsLocal F} (z : DiskActionLaws s)

include z

/-- Ghost detection at vertex slots. -/
lemma agrees (g : inducedAction F ⟶ inducedAction F)
    (shadow : ∀ a, (g.app (SingletonComparison.line a)).cohomology = 𝟙 _) (b : Shape h) :
    g.app (SingletonComparison.line b) = 𝟙 _ := by
  let tag (a : Shape h) : IdentityLift ((inducedAction F).obj (SingletonComparison.line a)) :=
    ⟨g.app (SingletonComparison.line a), shadow a⟩
  let dh (a : Shape h) : DKEquivalence (strict (enterFiber F (vertex a.signature))) := dk_of_iso _
  let da (a : Shape h) : DKEquivalence (strict (toVertexFiber F a.signature)) := dk_of_iso _
  choose q hq using fun a => lift (dh a).qff (tag a)
  choose p hp using fun a => lift (da a).qff (q a)
  have dark : s.PreservesStacks p := by
    intro a b w
    obtain ⟨m, D, k, plays, t, order, n⟩ := comparison w
    refine ⟨m, D, k, plays,
      (IdentityLift.compare (s.pair_enter m :)
        ((hp (a false)).box (hp (a true)) :) (hp b)
        ((da (a false)).tensor (da (a true)) :) (da b).qff).mpr ?_⟩
    refine (IdentityLift.compare (s.fiberPair_enter (binaryAtVertex m) :)
      ((hq (a false)).box (hq (a true)) :) (hq b)
      ((dh (a false)).tensor (dh (a true)) :) (dh b).qff).mpr ?_
    exact (doubled (a := constantBoundary ∘ a) (b := constantBoundary b)
        (m := binaryAtVertex m) order n s g :)
  exact congrArg IdentityLift.endo ((hq b).one_right (dh b)
    ((hp b).one_right (da b) (z.stackRigid p dark b)))

omit z in
lemma kept : ContainsDisks disks := ⟨id, rfl⟩

lemma reflected : RoofComparison.RoofPair.DetectsIdentity (inducedAction F) IsSingletonAtPoint := by
  intro g obj ink
  have echo (a : BoundaryPrism h Manifold.Collars.planeDisk Topology.Prism.unit) :
      g.app (singletonContext a) = 𝟙 _ := by
    have d : a = constantBoundary (a.get Topology.Prism.unit.point) :=
      BoundaryPrism.ext fun p => congrArg a.get (Topology.Prism.unit_eq p _)
    rw [d]
    refine agrees z g (fun b => ?_) _
    apply CohomologyCat.monoidMap_ext (obj _)
    intro i j u r
    rw [CohomologyCat.id_monoidMap]
    exact ink (SingletonComparison.line b) ⟨⟨1, constantBoundary b⟩, rfl, rfl⟩ r
  have back {x y : V h} {f : x ⟶ y} (a : Active f)
      (t : QuasiFullyFaithful ((inducedAction F).map a)) (hy : g.app y = 𝟙 _) : g.app x = 𝟙 _ := by
    apply t.cancel (obj _)
    rw [← g.natural, hy, comp_id, id_comp]
  apply SplitDiagram.Hom.ext
  funext x
  refine propagate s z.cover kept (fun y => g.app y = 𝟙 _)
    (fun _ _ _ a w => back a ((dk_strict _).mpr w).qff) ?_ ?_ x
  · intro _ _ _ _ _ c h k
    have := inducedDiagram_strong s c
    rw [← cancel_mono ((inducedAction F).split c), g.split, h, k,
      MonoidalCategory.id_tensorHom_id, comp_id, id_comp]
  · rintro ⟨i, a⟩
    obtain ⟨p⟩ := z.into _ (DiskDecomposition.disks i)
    exact back _ (fullyFaithful_changeRoute z a (.stationary _ p)) (echo _)

end DiskDescent.SingletonComparison

open Limits

variable {s : IsLocal F}
variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

lemma DiskDescent.disk_descent (z : DiskActionLaws s)
    (k : DiskDescent.CommonRouteCover h DiskDensity.Disks) (u : StrictLiftContractibility) :
    DiskDescent.DiagramDescent DiskDensity.Disks F :=
  DiskDescent.DiagramDescent.criterion u k (DiskDescent.inducedDiagram_strong s)
    (DiskDescent.round_coherentOnSingletons DiskDecomposition.disks z.coherentDisjointPlacements k)
    (DiskDescent.SingletonComparison.reflected z)
    (fun _ => DiskDescent.AgreesOnDisks.still s z.cover DiskDescent.SingletonComparison.kept)

theorem SpatialAlgebra.DiskActionLaws.singletonDescent (z : DiskActionLaws s)
    (d : DiskDensity.Density) (k : DiskDescent.CommonRouteCover h DiskDensity.Disks)
      (u : StrictLiftContractibility) :
    DiskDescent.SingletonDescent F :=
  (DiskDescent.disk_descent z k u).singletonDescent s z.respectsDiskTests d

theorem SpatialAlgebra.DiskActionLaws.vertexSingletonDescent (z : DiskActionLaws s)
    (d : DiskDensity.Density) (k : DiskDescent.CommonRouteCover h DiskDensity.Disks)
      (u : StrictLiftContractibility) :
    DiskDescent.VertexDescent F :=
  (DiskDescent.disk_descent z k u).vertexDescent s z.respectsDiskTests d
    (fun _ h _ => DiskDescent.AgreesOnDisks.still s z.cover h)

end

end OAI.Geometry.Skein

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG Skein.SpatialAlgebra

open Skein.SpatialAlgebra.RectangularAction Skein.CouponArray.Diagram in
theorem ExoticSphere.Excision.BandAdjunction.gridOperations_law : Law gridOperations := by
  intro n
  let d : diskTuple n := Skein.CouponArray.DisjointTuple.stationary _ (axial n)
  exact ⟨d, familyPlacement d RectangularAction.basepoint,
      fun b _ _ e => hitBar_edge d b e RectangularAction.basepoint,
    fun b _ _ e => acts_on_littleDisks d b e RectangularAction.basepoint⟩

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open ExoticSphere.Decomposition Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder
  Skein.CylinderReparam Skein.CylinderMovie Skein.TangleCategory Skein
open Skein.DiskEnhancement Skein.SignedDisk

namespace Skein.SpatialAlgebra.CalibratedModel

variable [HasMovieOperations] [IntervalOperations]
variable {K : BallOperations} {films : FilmComposition K} {P : Placements K} {k : CylinderModels K}
  {c : BareComparison k films P}
variable {D : SignedDisk.Sector} {V : TangleAction K P.toTangleOperations D}
  {M : TangleComparison films P V}
variable {o : SpatialAlgebra.PrismExtension (k.obj .bare)} {atom : CouponArray.Atom}
variable {a : RigidEnhancement c M} {m : Model CouponArray.Diagram.gridOperations o a.lift atom}
variable (s : CalibratedModel a m)

theorem diskActionLaws (h : PhaseMode) : DiskActionLaws (s.phasePair.isLocal h) :=
  PhasePair.diskActionLaws s.diskGenerated s.covered
    (ExoticSphere.Excision.BandAdjunction.gridOperations_law.existsFaithfulGrid s.diskComparison
        m.strength m.wide)
    (IsLocal.bareStackRigid s.diskHistory a.rigid) h

attribute [local instance] DGCat.relativeDK

theorem singletonDescent (u : StrictLiftContractibility) (h : PhaseMode) :
    DiskDescent.SingletonDescent (s.phasePair.globalDiagram h) :=
  (s.diskActionLaws h).singletonDescent (DiskDensity.density FramedDisk.hasShrinkHomotopies)
    (DiskDescent.commonRouteCover h _) u

theorem vertexSingletonDescent (u : StrictLiftContractibility) (h : PhaseMode) :
    DiskDescent.VertexDescent (s.phasePair.globalDiagram h) :=
  (s.diskActionLaws h).vertexSingletonDescent (DiskDensity.density FramedDisk.hasShrinkHomotopies)
    (DiskDescent.commonRouteCover h _) u

end Skein.SpatialAlgebra.CalibratedModel

end

end OAI.Geometry
