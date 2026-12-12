import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.OrthogonalBaseChange
import OAI.Geometry.ExoticSphere.Charge.RowGeneration
import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility
import OAI.Geometry.ExoticSphere.SlotAction.MatchingLabels
import OAI.Geometry.ExoticSphere.SlotAction.VertexFamilies

/-!
Morita comparisons lift generating unary and binary operations to the localized vertex and band
actions.
-/

namespace OAI

noncomputable section

open _root_.CategoryTheory

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG

variable {A X Y Z : DG.DGCat}
variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem TwoSidedBeckChevalley.transport_iff {A' X' Y' Z' : DG.DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    (w : CommSq s t u v) (w' : CommSq s' t' u' v')
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (ha : WeakEq a) (hx : WeakEq x) (hy : WeakEq y) (hz : WeakEq z)
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    TwoSidedBeckChevalley s t u v ↔ TwoSidedBeckChevalley s' t' u' v' :=
  let h := BeckChevalley.morita_iff w w' ha hx hy hz hs ht hu hv
  let g := BeckChevalley.morita_iff w.flip w'.flip ha hy hx hz ht hs hv hu
  ⟨fun p => ⟨h.mp p.1, g.mp p.2⟩, fun p => ⟨h.mpr p.1, g.mpr p.2⟩⟩

end CategoryTheory.DG

namespace Geometry.ExoticSphere.SlotAction.GluingSquare

open OAI.CategoryTheory.DG

theorem bibc_iff {X Y : SplitDiagram (TermContext Color) DGCat} {f : X ⟶ Y}
    (h : WeakEq f) (b : Bool) :
    TwoSidedBeckChevalley (toSlots X b) (toVertices X b) (fromSlots X b) (fromVertices X b) ↔
      TwoSidedBeckChevalley (toSlots Y b) (toVertices Y b) (fromSlots Y b) (fromVertices Y b) :=
  TwoSidedBeckChevalley.transport_iff ⟨square X b⟩ ⟨square Y b⟩ (h _) (h _) (h _) (h _)
    (f.natural_totalMap (Incidences' b) Bands' (total_incidenceToSlots b))
    (f.natural_totalMap (Incidences' b) (Vertices' b) (total_left b))
    (f.natural_totalMap Bands' (Ambient b) (total_stack b))
    (f.natural_totalMap (Vertices' b) (Ambient b) (total_glueVertices b))

theorem baseChange_iff {X Y : SplitDiagram (TermContext Color)
      CategoryTheory.BigradedDG.Morita.DGAlgebra} {f : X ⟶ Y}
    (h : WeakEq f) (b : Bool) :
    DerivedBimodule.TwoSidedBaseChange (square X b) ↔ DerivedBimodule.TwoSidedBaseChange
      (square Y b) := by
  refine DerivedBimodule.CommCube.baseChange_iff ?_ (h _) (h _) (h _) (h _)
  exact ⟨f.natural_totalMap (Incidences' b) Bands' (total_incidenceToSlots b),
    f.natural_totalMap Bands' (Ambient b) (total_stack b),
    f.natural_totalMap (Incidences' b) (Vertices' b) (total_left b),
    f.natural_totalMap (Vertices' b) (Ambient b) (total_glueVertices b)⟩

attribute [local instance] LinearGrammar.hasInitialNullary

theorem vacuumDiagram_bc_iff {X Y : SplitDiagram (TermContext Color) DGCat} {f : X ⟶ Y}
    (h : WeakEq f) (b : Bool) :
    DerivedBimodule.TwoSidedBaseChange (square X.contextPoints.endAlgebra b) ↔
      DerivedBimodule.TwoSidedBaseChange (square Y.contextPoints.endAlgebra b) := by
  have p : WeakEq (X.contextPoints.map Y.contextPoints f) := h
  exact baseChange_iff ((Pointing.homotopical_endAlg.splitDiagramPost _) p) b

end Geometry.ExoticSphere.SlotAction.GluingSquare

end

end OAI

/-! Singleton slot/vertex action transport. Work on `SignedColor`. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open OAI.CategoryTheory.DG _root_.CategoryTheory ContextPresentation

abbrev pointedCategory (X : SplitDiagram (TermContext SignedColor) DGCat)
    (x : ContextPresentation SignedColor) :
    PointedCategory :=
  ⟨(X.obj x.ctx).bundled, X.distinguishedObj x.ctx⟩

def mapOperation (X : SplitDiagram (TermContext SignedColor) DGCat)
    (x y : ContextPresentation SignedColor)
    {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) :
    PointedFunctor (pointedCategory X x) (pointedCategory X y) :=
  PointedFunctor.strict _ _ (X.totalMap x y hf) (X.map_distinguishedObj _)

def splitContexts (X : SplitDiagram (TermContext SignedColor) DGCat)
    (x y : ContextPresentation SignedColor) :
    PointedFunctor (pointedCategory X (x.sum y)) ((pointedCategory X x).tensor
        (pointedCategory X y)) :=
  PointedFunctor.strict _ _ (X.splitSum x y) (X.split_distinguishedObj _)

variable {X Y : SplitDiagram (TermContext SignedColor) DGCat} (α : X ⟶ Y)

theorem iso_splitContexts (r : X.FullyFaithfulSurjSplits) (x y) :
    (splitContexts X x y).IsEquivalence :=
  strict_total _ _ (r (x.cuts y)).1 (r (x.cuts y)).2

def mapPointedCategory (x) : PointedFunctor (pointedCategory X x) (pointedCategory Y x) :=
  PointedFunctor.strict _ _ (α.app x.ctx) (α.distinguishedObj_natural _)

theorem mapOperation_raise (x y) {f} (hf : Inputs.Total f) :
    mapOperation X x y hf ≫ᵥ mapPointedCategory α y =
      mapPointedCategory α x ≫ᵥ mapOperation Y x y hf := by
  unfold mapOperation mapPointedCategory
  rw [← PointedFunctor.strict_comp, ← PointedFunctor.strict_comp]
  exact PointedFunctor.strict_congr (α.natural_totalMap ..)

theorem splitContexts_raise (x y) :
    splitContexts X x y ≫ᵥ (mapPointedCategory α x).tensor (mapPointedCategory α y) =
      mapPointedCategory α (x.sum y) ≫ᵥ splitContexts Y x y := by
  unfold splitContexts mapPointedCategory
  rw [← PointedFunctor.strict_tensor, ← PointedFunctor.strict_comp, ← PointedFunctor.strict_comp]
  exact PointedFunctor.strict_congr (α.splitSum x y).symm

variable {L L' I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
variable {D : Set (Morita.PolynomialRing L)} {D' : Set (Morita.PolynomialRing L')}
variable {H : Morita.PerfectHulls}

structure MoritaLift (X : SplitDiagram (TermContext SignedColor) DGCat)
    (x : ContextPresentation SignedColor) (t : Morita.PolynomialLocalization A D) (i : I) where
  placement : PointedFunctor (t.pointedEnd i) (pointedCategory X x)
  morita : placement.IsMoritaEquivalence

variable {x y : ContextPresentation SignedColor} {t : Morita.PolynomialLocalization A D} {i : I}
  {u : Morita.PolynomialLocalization B D'} {j : J}

namespace MoritaLift

def transport (a : MoritaLift X x t i) (w : WeakEq α) : MoritaLift Y x t i where
  placement := a.placement ≫ᵥ mapPointedCategory α x
  morita := a.morita.compose (strict_splitContexts _ _ (w _))

def realizesUnary (a : MoritaLift X x t i)
    {g : I → I} {G : Morita.QuasiFunctor A A g} (e : Morita.PolynomialLocalization.UnaryLift H t G)
      (h : g i = i)
    {f : x.toInputs ⟶ x.toInputs} (hf : Inputs.Total f) : Prop :=
  a.placement ≫ᵥ mapOperation X x x hf = PointedFunctor.of _ _ e.liftedMap h ≫ᵥ a.placement

def realizesBinary (a : MoritaLift X x t i) (b : MoritaLift X y u j)
    {g : I × J → I} {G : Morita.QuasiFunctor (A ⊠ B) A g}
      (e : Morita.PolynomialLocalization.BinaryLift H t u G)
    (h : g (i, j) = i)
    {f : (x.sum y).toInputs ⟶ x.toInputs} (hf : Inputs.Total f) : Prop :=
  ∃ k : PointedFunctor ((t.pointedEnd i).tensor (u.pointedEnd j)) (pointedCategory X (x.sum y)),
    k ≫ᵥ splitContexts X x y = a.placement.tensor b.placement ∧
    k ≫ᵥ mapOperation X (x.sum y) x hf = PointedFunctor.of _ _ e.liftedMap h ≫ᵥ a.placement

abbrev Comparison (a : MoritaLift X x t i) (H : Morita.PerfectHulls) :=
  ComparisonSpan (t.perfectPointedEnd H i).embed a.placement

def comparison (a : MoritaLift X x t i) (H) (d : (pointedCategory X x).category.IsComplete) :
    a.Comparison H :=
  ComparisonSpan.ofMorita (t.perfectPointedEnd H i).morita a.morita
    (t.perfectPointedEnd H i).complete d

section
variable {g : I → I} {G : Morita.QuasiFunctor A A g}
  {e : Morita.PolynomialLocalization.UnaryLift H t G} {h : g i = i}
variable {f : x.toInputs ⟶ x.toInputs} {hf : Inputs.Total f} {a : MoritaLift X x t i}

theorem realizesUnary.transport (p : a.realizesUnary e h hf) (w : WeakEq α) :
    (a.transport α w).realizesUnary e h hf := by
  change (a.placement ≫ᵥ mapPointedCategory α x) ≫ᵥ mapOperation Y x x hf = _
  rw [PointedFunctor.assoc, ← mapOperation_raise, ← PointedFunctor.assoc, p, PointedFunctor.assoc]
  rfl

theorem realizesUnary.reckon (p : a.realizesUnary e h hf) (c : a.Comparison H)
    (s : t.perfectCategory H) :
    (X.obj x.ctx).bundled.Isomorphic
      ((X.totalMap x x hf).obj (c.pt.obj s)) (c.pt.obj (e.act.obj s)) := by
  obtain ⟨r, m, n⟩ := e.onEnd i h
  have g := ComparisonSpan.square c c m p
  have k : (c.trans ≫ᵥ mapOperation X x x hf).Represents s ((X.totalMap x x hf).obj (c.pt.obj s)) :=
    PointedFunctor.represents_compose (c.sends s) (PointedFunctor.represents_strict _ _ _)
  rw [g] at k
  exact k.iso (PointedFunctor.represents_compose (n s) (c.sends _))

end

variable {g : I × J → I} {G : Morita.QuasiFunctor (A ⊠ B) A g}
variable {e : Morita.PolynomialLocalization.BinaryLift H t u G} {h : g (i, j) = i}
variable {f : (x.sum y).toInputs ⟶ x.toInputs} {hf : Inputs.Total f}
variable {a : MoritaLift X x t i} {b : MoritaLift X y u j}

theorem realizesBinary.transport (p : a.realizesBinary b e h hf) (w : WeakEq α) :
    (a.transport α w).realizesBinary (b.transport α w) e h hf := by
  obtain ⟨k, d, m⟩ := p
  refine ⟨k ≫ᵥ mapPointedCategory α (x.sum y), ?_, ?_⟩
  · rw [PointedFunctor.assoc, ← splitContexts_raise, ← PointedFunctor.assoc, d,
        PointedFunctor.compose_tensor]
    rfl
  · rw [PointedFunctor.assoc, ← mapOperation_raise, ← PointedFunctor.assoc, m, PointedFunctor.assoc]
    rfl

theorem realizesBinary.reckon (p : a.realizesBinary b e h hf)
    (c : a.Comparison H) (d : b.Comparison H) (rich : X.FullyFaithfulSurjSplits) :
    RealizesAction (S := t.perfectCategory H) (T := u.perfectCategory H)
      X x y c.pt.obj d.pt.obj hf e.act.obj := by
  obtain ⟨k, l, g⟩ := p
  obtain ⟨r, m, n⟩ := e.onEnd i j h
  obtain ⟨q, l', g'⟩ :=
    ComparisonSpan.lift_pair c (ComparisonSpan.box c d) m l g (iso_splitContexts rich x y)
  intro s t
  obtain ⟨z, o⟩ := q.representable (s, t)
  refine ⟨z, ?_, ?_⟩
  · have u : (q ≫ᵥ splitContexts X x y).Represents (s, t) ((X.splitSum x y).obj z) :=
      PointedFunctor.represents_compose o (PointedFunctor.represents_strict _ _ _)
    rw [l'] at u
    exact u.iso (PointedFunctor.represents_tensor (c.sends s) (d.sends t))
  · have u : (q ≫ᵥ mapOperation X (x.sum y) x hf).Represents (s, t)
        ((X.totalMap (x.sum y) x hf).obj z) :=
      PointedFunctor.represents_compose o (PointedFunctor.represents_strict _ _ _)
    rw [g'] at u
    exact u.iso (PointedFunctor.represents_compose (n _) (c.sends _))

end MoritaLift

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open OAI.CategoryTheory.DG _root_.CategoryTheory

theorem named_splitContexts {X Y : PointedCategory} (f : X.marked ⟶ Y.marked)
    (h : f.obj X.basepoint = Y.basepoint) (k : MarkedDG.DKEquivalence f) :
    (PointedFunctor.marked X Y f h).IsMoritaEquivalence := by
  apply PointedFunctor.IsEquivalence.morita
  refine ⟨(PointedFunctor.fullyFaithful_marked f h).mpr k.qff, ?_⟩
  intro y
  obtain ⟨x, _, p⟩ := k.cover y
  exact ⟨x, (PointedFunctor.represents_marked f h x).change_right ⟨p.iso.symm⟩⟩

variable {X : VertexDiagram} {x y : ContextPresentation SignedColor}
variable {L L' I J : Type} {D : Set (Morita.PolynomialRing L)} {D' : Set (Morita.PolynomialRing L')}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i : I} {j : J}
  {H : Morita.PerfectHulls}

def induceMoritaLift (t : Morita.PolynomialLocalization A D)
    (a : SingletonComparison X x (t.pointedEnd i).dgc i) :
    MoritaLift X x t i where
  placement := PointedFunctor.marked _ _ a.comparisonMap a.vac
  morita := named_splitContexts _ _ a.dk

theorem induceMoritaLift_sends (t : Morita.PolynomialLocalization A D)
    (a : SingletonComparison X x (t.pointedEnd i).dgc i)
    (z) :
    (induceMoritaLift t a).placement.Represents z (a.comparisonMap.obj z) :=
  PointedFunctor.represents_marked _ a.vac _

variable {t : Morita.PolynomialLocalization A D} {u : Morita.PolynomialLocalization B D'}

theorem induceMoritaLift_operationCompatible
    {g : I → I} {G : Morita.QuasiFunctor A A g} (e : Morita.PolynomialLocalization.UnaryLift H t G)
      (h : g i = i)
    (a : SingletonComparison X x (t.pointedEnd i).dgc i)
    {f : x.toInputs ⟶ x.toInputs} {hf : Inputs.Total f}
    (s : OperationCompatible a a e.liftedMap.markedMap hf) :
    (induceMoritaLift t a).realizesUnary e h hf := by
  obtain ⟨_, p, q⟩ := s
  unfold MoritaLift.realizesUnary mapOperation
  dsimp only [induceMoritaLift]
  rw [← PointedFunctor.marked_strict, ← PointedFunctor.marked_arrow, ← PointedFunctor.marked_comp,
      ← PointedFunctor.marked_comp]
  exact PointedFunctor.marked_via p q

theorem induceMoritaLift_tensorCompatible
    {g : I × J → I} {G : Morita.QuasiFunctor (A ⊠ B) A g}
      (e : Morita.PolynomialLocalization.BinaryLift H t u G) (h : g (i, j) = i)
    (a : SingletonComparison X x (t.pointedEnd i).dgc i) (b : SingletonComparison X y
        (u.pointedEnd j).dgc j)
    {f : (x.sum y).toInputs ⟶ x.toInputs} {hf : Inputs.Total f}
    (s : TensorCompatible a b a e.liftedMap.markedMap hf) :
    (induceMoritaLift t a).realizesBinary (induceMoritaLift u b) e h hf := by
  obtain ⟨k, l, m, _, p, q⟩ := s
  refine ⟨PointedFunctor.marked _ _ k m, ?_, ?_⟩
  · dsimp only [induceMoritaLift, splitContexts]
    rw [← PointedFunctor.marked_strict, ← PointedFunctor.marked_comp,
        ← PointedFunctor.marked_tensor]
    exact PointedFunctor.marked_congr l
  · dsimp only [induceMoritaLift, mapOperation]
    rw [← PointedFunctor.marked_strict, ← PointedFunctor.marked_arrow, ← PointedFunctor.marked_comp,
        ← PointedFunctor.marked_comp]
    exact PointedFunctor.marked_via p q

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {V : SplitDiagram (TermContext Color) DGCat}

abbrev SegalReplacement.map (g : SegalReplacement V) :
    GluingSquare.signedColor V ⟶ GluingSquare.signedColor g.Y :=
  (GluingSquare.rename.preservesSlots.toPreservesCuts.pull DGCat).map g.f

theorem SegalReplacement.good_map (g : SegalReplacement V) : WeakEq g.map :=
  fun _ => g.weakEquivalence _

def BasedEquivalence.move {S T : Morita.BundledCategory} {v : S} {u e : T}
    (b : BasedEquivalence S T v u) (h : u = e) : BasedEquivalence S T v e where
  k := b.k
  dk := b.dk
  eq := b.eq.trans h

open SlotActions Skein.EnhancedSewing Decomposition Charge.Collar
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable {H : Morita.PerfectHulls} {R : PhasedCategories}
  {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {D : CylinderOps} {m : PlacementData AnnularWords.models P}
  {j : ForgetPhase R AnnularWords.models P}

namespace IntertwinesActions

variable (s : PhasedActions H D pin m j)
variable (u : GeneratingComparisons (GluingSquare.signedColor V)
    s.lit.actionLocalization.localizedG)
variable (l : IntertwinesActions u s.lit.actionLocalization.localizedE)
variable (g : SegalReplacement V)

private abbrev bandMoritaLift :=
  induceMoritaLift s.slotLocalization.slot u.S

private abbrev vertexMoritaLift (i : Incidence.Seam) :=
  induceMoritaLift (s.vertex i).vertex (u.V i)

private def bandComparison : ((bandMoritaLift s u).transport g.map g.good_map).Comparison H :=
  MoritaLift.comparison _ _ (g.perfectClosed .band)

private def vertexComparison (i) :
    ((vertexMoritaLift s u i).transport g.map g.good_map).Comparison H :=
  MoritaLift.comparison _ _ (g.perfectClosed (.vertex i))

variable {u}

include l

def actionComparison : ActionComparison s.geometricLocalization g.Y where
  splitSurjective := g.fullyFaithfulSurjSplits
  band := (bandComparison s u g).pt.move
    (g.Y.distinguishedObj_pull GluingSquare.rename.preservesSlots.toPreservesCuts bandContext.ctx)
  vertexComparison i := (vertexComparison s u g i).pt.move
    (g.Y.distinguishedObj_pull GluingSquare.rename.preservesSlots.toPreservesCuts (atom (vertex i)).ctx)
  step t :=
    ((induceMoritaLift_operationCompatible (s.slotLocalization.through t) (R.emptyBoundaryOps.unary_empty ..) u.S
      (l.turn t)).transport g.map g.good_map).reckon (bandComparison s u g)
  stack :=
    ((induceMoritaLift_tensorCompatible s.slotLocalization.stack (Holonomy.pair_vacuum ..) u.S u.S
      l.stack).transport g.map g.good_map).reckon
      (bandComparison s u g) (bandComparison s u g) (g.fullyFaithfulSurjSplits.pull GluingSquare.rename.preservesSlots.toPreservesCuts)
  merge i d :=
    ((induceMoritaLift_tensorCompatible ((s.vertex i).collar d) (R.emptyBoundaryOps.binary_empty ..) (u.V i) u.S
      (l.placement d)).transport g.map g.good_map).reckon
      (vertexComparison s u g i) (bandComparison s u g) (g.fullyFaithfulSurjSplits.pull GluingSquare.rename.preservesSlots.toPreservesCuts)

theorem at_vertex (i : Incidence.Seam) (z) :
    (g.Y.obj ctx⟦.vertex i⟧).bundled.Isomorphic
      (((l.actionComparison s g).vertexComparison i).obj
          ((((s.vertex i).vertex).perfectHull H).includeObj z))
      ((g.f.app ctx⟦.vertex i⟧).obj ((u.V i).comparisonMap.obj z)) :=
  (vertexComparison s u g i).like (Morita.PolynomialLocalization.perfectPointedEnd_maps_obj
      (s.vertex i).vertex H emptyTangle z)
    (PointedFunctor.represents_compose (induceMoritaLift_sends _ _ z)
        (PointedFunctor.represents_strict _ _ _))

end IntertwinesActions

namespace LocalizedAction

variable {X : SplitDiagram (TermContext Color) DGCat}
variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
variable {spark : VacuumCharge (GluingSquare.signedColor X) bandContext}
variable {f : GluingSquare.signedColor X ⟶ GluingSquare.signedColor V}
variable (s : PhasedActions H D pin m j)
variable (l : LocalizedAction k spark f s.lit)
variable (g : SegalReplacement V)

abbrev actionComparison : ActionComparison s.geometricLocalization g.Y :=
  l.localized.actionComparison s g

theorem at_vertex (i : Incidence.Seam) (z) :
    (g.Y.obj ctx⟦.vertex i⟧).bundled.Isomorphic
      (((l.actionComparison s g).vertexComparison i).obj (((s.vertex i).vertex.toPerfect H).obj z))
      ((g.f.app ctx⟦.vertex i⟧).obj ((f.app ctx⟦vertex i⟧).obj ((k.k (.vertex i)).obj z))) := by
  have e : (l.liftedComparisons.localized.V i).comparisonMap.obj z =
      (f.app ctx⟦vertex i⟧).obj ((k.k (.vertex i)).obj z) :=
    congrArg (fun a => a.obj z) (l.liftedComparisons.V i).align
  rw [← e]
  exact l.localized.at_vertex s g i z

end LocalizedAction

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory
open OAI.CategoryTheory.BigradedDG.Morita.Pointed CollarSlots.SlotAtlas Sweep

open SlotActions Skein.EnhancedSewing Decomposition Charge.Collar
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {D : CylinderOps} {m : PlacementData AnnularWords.models P}
  {j : ForgetPhase R AnnularWords.models P}

variable {X : SplitDiagram (TermContext Color) DGCat} {T : GluingSquare.Denominators X}
variable {W : SlotGeometry O} {F : CollarData H D pin P}

abbrev GluingSquare.BeckChevalley (X : SplitDiagram (TermContext Color) DGCat) (b : Bool) :=
  TwoSidedBeckChevalley (GluingSquare.toSlots X b) (GluingSquare.toVertices X b)
    (GluingSquare.fromSlots X b) (GluingSquare.fromVertices X b)

structure CompatibleTensors (q : LocalizedAmbient F W)
    (V : SplitDiagram (TermContext Color) DGCat) where
  tensorGenerators : q.TensorGenerators
  thinObject_eq_tuple (b : Bool) (x : VertexWires b P) :
    ((q.localization b).perfectCategory H).Isomorphic
      (((q.localization b).toPerfect H).obj (W.zeroWidthWire b D x))
      (tensorGenerators.tuple b (fun i => ((F.v i).vertex.toPerfect H).obj (x i)))
  regular {st : BigradedTrace.GenericLocalization F} (k : LocalizedAlgebraComparison st q) (b) : (k.sideSystem tensorGenerators b).Regular
  orthogonalBlocks {st : BigradedTrace.GenericLocalization F} (k : LocalizedAlgebraComparison st q) (t : TorusLines F.annular)
    (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t)
    {b} (flood : GluingSquare.BeckChevalley V b) : (k.sideSystem tensorGenerators b).OrthogonalBlocks t
  vacuum_baseChange (t : TorusLines F.annular)
    (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t)
    {b} (flood : GluingSquare.BeckChevalley V b) : DerivedBimodule.TwoSidedBaseChange (GluingSquare.square V.contextPoints.endAlgebra b)

namespace ActionComparison

variable {q : LocalizedAmbient F W} {g : SegalReplacement X}
variable (c : ActionComparison F g.Y)
variable (v : ∀ b : Bool, AmbientComparison g.Y b ((q.localization b).perfectCategory H)
    (((q.localization b).perfectHull H).includeObj (emptyThinWire R D (W.site b))))

private def tensorGenerators : q.TensorGenerators where
  tuple b := c.tuple (v b)
  dense b := c.dense (v b)

def compatibleTensors [BarBaseChange]
    (rows : ∀ (b : Bool) (x : VertexWires b P),
      ((q.localization b).perfectCategory H).Isomorphic
        (((q.localization b).toPerfect H).obj (W.zeroWidthWire b D x))
        (c.tuple (v b) (fun i => ((F.v i).vertex.toPerfect H).obj (x i)))) :
    CompatibleTensors q X where
  tensorGenerators := c.tensorGenerators v
  thinObject_eq_tuple := rows
  regular k b :=
    SewingData.regular_of_tuple (k.sideSystem (c.tensorGenerators v) b) c (v b) rfl
  orthogonalBlocks k t vertexBlockHyp _ f := c.orthogonalBlocks (k.sideSystem (c.tensorGenerators v) _) (v _) rfl t vertexBlockHyp
    (GluingSquare.generatorsCompatible ((GluingSquare.bibc_iff g.weakEquivalence _).mp f))
  vacuum_baseChange t vertexBlockHyp _ f := (GluingSquare.vacuumDiagram_bc_iff g.weakEquivalence _).mpr
    (GluingSquare.atVacuumDiagram ((GluingSquare.bibc_iff g.weakEquivalence _).mp f) (c.hasGeneratingFamily t vertexBlockHyp _))

end ActionComparison

variable (s : PhasedActions H D pin m j)
variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
variable {p : DiagramLocalization X T}
variable {spark : VacuumCharge (GluingSquare.signedColor X) bandContext}
variable (l : LocalizedAction k spark p.localizeVertices s.lit)
variable {q : LocalizedAmbient s.geometricLocalization W}

private theorem ears_goal
    {b : Bool} (h : VertexFamilyLift p k q b) (g : SegalReplacement p.V)
    (x : VertexWires b P) (i : SlotAction.live b) :
    ((GluingSquare.signedColor g.Y).obj ctx⟦vertex i⟧).bundled.Isomorphic
      ((GluingSquare.signedColor g.Y).componentAt (GluingSquare.Vertices b) i
        ((g.map.app (GluingSquare.Vertices b).ctx).obj
          ((p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj (h.vertexTuple x))))
      (((l.actionComparison s g).vertexComparison i).obj
        (((s.geometricLocalization.v i).vertex.toPerfect H).obj (x i))) := by
  rw [g.map.componentAt, p.localizeVertices.componentAt]
  have e : X.componentAt (GluingSquare.Vertices' b) i (h.vertexTuple x) =
      (GluingSquare.signedColor X).componentAt (GluingSquare.Vertices b) i (h.vertexTuple x) :=
    X.componentAt_recast GluingSquare.changeOfColors _ _ _
  rw [← e, h.project_vertexTuple]
  exact (l.at_vertex s g i (x i)).symm

def LocalizedAction.compatibleTensors [BarBaseChange] [HasSegalReplacements]
    (h : ∀ b, VertexFamilyLift p k q b) :
    CompatibleTensors q p.V := by
  let g := (HasSegalReplacements.realize p.V p.segal).some
  apply (l.actionComparison s g).compatibleTensors (fun b => (h b).ambientComparison g)
  intro b x
  apply ((h b).ambientComparison g).ambient.like.mp
  exact ((h b).trace g x).trans
    ((l.actionComparison s g).tuple_witness_signedColor _ _ _
      (ears_goal s l (h b) g x)).symm

end SlotAction

end

end OAI.Geometry.ExoticSphere
