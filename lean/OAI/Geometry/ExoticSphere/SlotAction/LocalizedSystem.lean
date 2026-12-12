import OAI.Geometry.ExoticSphere.BigradedTrace.VacuumSquare
import OAI.Geometry.ExoticSphere.SlotAction.GeneratorCompatibility
import OAI.Geometry.ExoticSphere.SlotAction.VacuumPlacements

/-!
A compatible charge action supplies the system of localized band and vertex algebras.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

namespace SlotAction

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open SlotActions Skein.EnhancedSewing Decomposition Charge.Collar
open OAI.Geometry.ExoticSphere.Incidence Manifold.TorusGluing Manifold.Gluing

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

open OAI.CategoryTheory.BigradedDG.Morita.Pointed BigradedTrace
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local instance] LinearGrammar.hasInitialNullary

section

theorem PreservesVacuum.denote {A B : PointedCategory} {X Y : Under (𝟙_ DGCat)}
    (k : A.marked ⟶ (underlyingPointed X).marked) (l : B.marked ⟶ (underlyingPointed Y).marked)
    {p : A → B} (f : CategoryTheory.BigradedDG.Morita.QuasiFunctor A.A B.A p)
    (d : X ⟶ Y)
    (h : PreservesVacuum A.basepoint (k ≫ MarkedDG.strict d.right) (f.markedMap ≫ l))
    (ek : k.obj A.basepoint = CategoryTheory.BigradedDG.Morita.DGAlgebra.marker X)
      (el : l.obj B.basepoint = CategoryTheory.BigradedDG.Morita.DGAlgebra.marker Y)
      (ep : p A.basepoint = B.basepoint)
    {K : DerivedHom A.basepointEnd (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj X)}
    {L : DerivedHom B.basepointEnd (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj Y)}
      [_root_.CategoryTheory.IsIso L] [_root_.CategoryTheory.IsIso K]
    (priceK : DerivedBimodule.quasiFunctorClass K = (PointedFunctor.marked A
          (underlyingPointed X) k ek).onBasepointEnd)
    (priceL : DerivedBimodule.quasiFunctorClass L = (PointedFunctor.marked B
          (underlyingPointed Y) l el).onBasepointEnd) :
    DerivedBimodule.Represents (inv (inv K) ≫
        ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map d) ≫ inv L)
      (f.toEnd A.basepoint B.basepoint ep) := by
  have eq :
      PointedFunctor.marked A (underlyingPointed X) k ek ≫ᵥ PointedFunctor.underlyingPointedMap d =
      PointedFunctor.marked A B f.markedMap ep ≫ᵥ PointedFunctor.marked B (underlyingPointed Y) l el := by
    rw [PointedFunctor.underlyingPointedMap, ← PointedFunctor.marked_strict,
        ← PointedFunctor.marked_comp, ← PointedFunctor.marked_comp]
    obtain ⟨_, t, e⟩ := h
    exact PointedFunctor.marked_via t e
  have split :
      DerivedBimodule.quasiFunctorClass (K ≫ ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map d)) =
        (f.toEnd A.basepoint B.basepoint ep).algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass L := by
    rw [DerivedBimodule.quasiFunctorClass_comp, priceK, priceL, PointedFunctor.algebraClass_endAlg,
        ← PointedFunctor.onBasepointEnd_compose,
        eq, PointedFunctor.onBasepointEnd_compose, PointedFunctor.marked_arrow, PointedFunctor.onBasepointEnd_of]
    rfl
  rw [DerivedBimodule.Represents, IsIso.inv_inv, ← _root_.CategoryTheory.Category.assoc,
      DerivedBimodule.quasiFunctorClass_comp, split, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc,
    ← DerivedBimodule.quasiFunctorClass_comp, IsIso.hom_inv_id, DerivedBimodule.quasiFunctorClass_id, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_id]

end

namespace ComparisonLift

variable {F G : VertexDiagram} {q : F ⟶ G} {x : ContextPresentation SignedColor}
variable {A B : DGCat} {a : A.Obj} {b : B.Obj}
variable {u : SingletonComparison F x A a} {i : A.marked ⟶ B.marked}
variable (v : ComparisonLift q u b i) (z : Pointing G)

abbrev post :
    Under.mk (DGCat.point b) ⟶ z.pointed.obj x.ctx :=
  Under.homMk v.incl (DGCat.unit_ext (v.vac.trans (z.distinguishedObj_eq _)))

abbrev inducedEndMap : DerivedHom (B.bundled.underlying.endAlgebra b) (z.endAlgebra.obj x.ctx) :=
  ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map (v.post z))

instance : IsIso (v.inducedEndMap z) :=
  WeakEq.isIso (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we (f := v.post z) v.dk.1)

lemma etch :
    DerivedBimodule.quasiFunctorClass (v.inducedEndMap z) =
      (PointedFunctor.marked (atObject B.bundled.underlying b) (underlyingPointed
            (z.pointed.obj x.ctx))
        v.singletonComparison.comparisonMap (v.vac.trans (z.distinguishedObj_eq _))).onBasepointEnd := by
  unfold inducedEndMap
  exact (PointedFunctor.algebraClass_endAlg _).trans
    (congrArg PointedFunctor.onBasepointEnd (@PointedFunctor.marked_strict (atObject B.bundled.underlying b)
      (underlyingPointed (z.pointed.obj x.ctx)) v.incl (v.vac.trans (z.distinguishedObj_eq _))).symm)

end ComparisonLift

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
variable {X : SplitDiagram (TermContext Color) DGCat} {G : VertexDiagram}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {m : PlacementData AnnularWords.models P} {j : ForgetPhase R AnnularWords.models P}

namespace GeometricRealization
variable (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (w : Pointing (GluingSquare.signedColor X)) (F : CollarData H b pin P)

def rawComparison : ∀ c, DerivedHom (rawTargets F c) (w.endAlgebra.obj ctx⟦c⟧)
  | .band => k.signedColor.inducedEndIso w .band
  | .vertex i _ => k.signedColor.inducedEndIso w (vertex i)

instance (c) : IsIso (k.rawComparison w F c) := by
  cases c with
  | band => exact show _root_.CategoryTheory.IsIso (k.signedColor.inducedEndIso w .band) from inferInstance
  | vertex i => exact show _root_.CategoryTheory.IsIso (k.signedColor.inducedEndIso w (vertex i)) from inferInstance

end GeometricRealization

namespace LocalizedAction

variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
    {p : VacuumCharge (GluingSquare.signedColor X) bandContext} {f : GluingSquare.signedColor X ⟶ G}
    (s : PhasedActions H b pin m j)
    (L : LocalizedAction k p f s.lit)
    (w : Pointing (GluingSquare.signedColor X)) (z : Pointing G)

def localizedComparison :
    ∀ c, DerivedHom (genericTargets s.geometricLocalization c) (z.endAlgebra.obj ctx⟦c⟧)
  | .band => L.liftedComparisons.S.inducedEndMap z
  | .vertex i _ => (L.liftedComparisons.V i).inducedEndMap z

instance (c) : IsIso (L.localizedComparison s z c) := by
  cases c with
  | band => exact show _root_.CategoryTheory.IsIso (L.liftedComparisons.S.inducedEndMap z) from inferInstance
  | vertex i => exact show _root_.CategoryTheory.IsIso ((L.liftedComparisons.V i).inducedEndMap z) from inferInstance

abbrev ordinaryVertexAlgebras : LabeledDiagram (rawTargets s.geometricLocalization) where
  diagram := w.endAlgebra
  segal := w.segal_endAlgebra (L.compatibilityLaws.segal.pull _)
  label c := inv (k.rawComparison w s.geometricLocalization c)
  iso _ := _root_.CategoryTheory.IsIso.inv_isIso

abbrev localizedVertexAlgebras : LabeledDiagram (genericTargets s.geometricLocalization) where
  diagram := z.endAlgebra
  segal := z.segal_endAlgebra L.segal
  label c := inv (L.localizedComparison s z c)
  iso _ := _root_.CategoryTheory.IsIso.inv_isIso

abbrev localizeVacuum : DiagramMap (L.ordinaryVertexAlgebras s w) (L.localizedVertexAlgebras s z) :=
  ⟨w.endAlgebraMap z f⟩

private theorem asRun (Y : SplitDiagram (TermContext SignedColor)
      CategoryTheory.BigradedDG.Morita.DGAlgebra) {x y : ContextPresentation SignedColor}
    {g : x.ctx ⟶ y.ctx} (hg : Active g) {a : x.toInputs ⟶ y.toInputs}
    (ha : Inputs.Total a) (e : x.contextMap y a = g) :
    Y.map hg = Y.totalMap x y ha := by
  subst g
  rfl

private theorem raw_placement (i : ExoticSphere.Incidence.Seam) (d : Decomposition.IncidentSlots i) :
    DerivedBimodule.Represents ((L.ordinaryVertexAlgebras s w).leg i trivial d)
      (R.post _ _ _ ((s.geometricLocalization.v i).lay d).rightEmbedding) := by
  let K := k.signedColor.inducedEndIso w .band
  let J := k.signedColor.inducedEndIso w (vertex i)
  change DerivedBimodule.Represents (inv (inv K) ≫
    ho (w.endAlgebra.map (leg_active true Set.univ i trivial d)) ≫ inv J)
    (R.post _ _ _ (m.lay R .lifted d).rightEmbedding)
  rw [IsIso.inv_inv, m.right, asRun w.endAlgebra (x := bandContext) (y := .atom (vertex i))
    (leg_active true Set.univ i trivial d) (VertexActions.total_insertIdentity (vertex i) d) (VertexActions.line_insertIdentityV i d)]
  exact (L.compatibilityLaws.touch d).denote w

private theorem localized_turn (u : TorusMatrix) :
    DerivedBimodule.Represents ((L.localizedVertexAlgebras s z).turn u)
      (s.geometricLocalization.annular.turn u) := by
  let v := L.liftedComparisons.S
  let e := z.pointed.totalMap bandContext bandContext (VertexActions.total_step u)
  let Q := atObject s.lit.actionLocalization.slot.target emptyTangle
  have price := v.etch z
  let evac := v.vac.trans (z.distinguishedObj_eq _)
  let K := v.inducedEndMap z
  change DerivedBimodule.Represents (inv (inv K) ≫
    ho (z.endAlgebra.map (turn_active Set.univ u)) ≫ inv K) _
  rw [asRun z.endAlgebra (x := bandContext) (y := bandContext) (turn_active Set.univ u)
     (VertexActions.total_step u) (VertexActions.line_step u)]
  exact PreservesVacuum.denote (A := Q) (B := Q) (X := z.pointed.obj bandContext.ctx)
    (Y := z.pointed.obj bandContext.ctx)
    v.singletonComparison.comparisonMap v.singletonComparison.comparisonMap (s.lit.actionLocalization.turn u).liftedMap e
    (L.localized.turn u) evac evac (R.emptyBoundaryOps.unary_empty ..)
    (K := v.inducedEndMap z) (L := v.inducedEndMap z) price price

private lemma localizeVacuum_represents_slot :
    DerivedBimodule.Represents ((L.localizeVacuum s w z).run .band)
      (s.geometricLocalization.annular.slot.endMap emptyTangle) := by
  let v := L.liftedComparisons.S
  exact PreservesVacuum.denote
    (A := atObject s.lit.raw.slots.underlying emptyTangle)
    (B := atObject s.lit.actionLocalization.slot.target emptyTangle)
    (X := w.pointed.obj bandContext.ctx) (Y := z.pointed.obj bandContext.ctx)
    (k.signedColor.k .band) v.singletonComparison.comparisonMap s.lit.actionLocalization.slot.map
    ((w.map z f).app bandContext.ctx)
    ⟨1, MarkedDG.comparison_one.mpr v.align.symm, rfl⟩
    (k.signedColor.intertwinesActions w .band) (v.vac.trans (z.distinguishedObj_eq _)) rfl
    (K := k.signedColor.inducedEndIso w .band) (L := v.inducedEndMap z)
    ((k.signedColor.endomorphismIso .band).etch _ _) (v.etch z)

private lemma localizeVacuum_represents_vertex (i) :
    DerivedBimodule.Represents ((L.localizeVacuum s w z).run (vertex i))
      ((s.geometricLocalization.v i).vertex.endMap emptyTangle) := by
  let v := L.liftedComparisons.V i
  exact PreservesVacuum.denote
    (A := atObject (s.lit.raw.vertices i).underlying emptyTangle)
    (B := atObject (s.lit.actionLocalization.vertex i).target emptyTangle)
    (X := w.pointed.obj ctx⟦vertex i⟧) (Y := z.pointed.obj ctx⟦vertex i⟧)
    (k.signedColor.k (vertex i)) v.singletonComparison.comparisonMap (s.lit.actionLocalization.vertex i).map
    ((w.map z f).app ctx⟦vertex i⟧)
    ⟨1, MarkedDG.comparison_one.mpr v.align.symm, rfl⟩
    (k.signedColor.intertwinesActions w _) (v.vac.trans (z.distinguishedObj_eq _)) rfl
    (K := k.signedColor.inducedEndIso w (vertex i)) (L := v.inducedEndMap z)
    ((k.signedColor.endomorphismIso (vertex i)).etch _ _) (v.etch z)

abbrev localizedSystem (B : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    GenericLocalization s.geometricLocalization :=
  .ofLocalization B (L.localizeVacuum s w z)
    (L.localizeVacuum_represents_slot s w z) (L.localizeVacuum_represents_vertex s w z) (L.localized_turn s z) (L.raw_placement s w)

end LocalizedAction
end SlotAction

end

end OAI.Geometry.ExoticSphere
