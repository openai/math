import OAI.CategoryTheory.GroupoidCoefficients.BouquetInvariants
import OAI.Geometry.ExoticSphere.Holonomy.FreeLoopCoordinates
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels

/-!
A comparison from the jet Chevalley–Eilenberg vacuum to the geometric vacuum intertwines the surface
placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {R : PhasedCategories} {F G : ProductChart}

abbrev jetFiber (s : F.Decomposable) : CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  functionAlgebra jetGroupSplitting (pathFiber s)

abbrev cylinderVacuumEnd (R : PhasedCategories) (F : ProductChart) := R.vacuumEnd .lifted F.cylinder

structure Realization (R : PhasedCategories) where
  map {F : ProductChart} (s : F.Decomposable) : DerivedHom (jetFiber s) (cylinderVacuumEnd R F)
  natural {F G : ProductChart} (s : F.Decomposable) (t : G.Decomposable) (f : DirectEmbedding F G) :
    DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.send jetGroupSplitting (placementPaths s t f.toFiberEmbedding)) ≫ map t)
      = DerivedBimodule.quasiFunctorClass (map s) ≫ₜ (R.post .lifted F.cylinder G.cylinder f.toCylinderPlacement).algebraClass
  reflection (s : torus.Decomposable) :
    ∃ z, DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.mapScaled jetGroupSplitting (placementPaths s s annulusReflection.reflection) z) ≫ map s)
      = DerivedBimodule.quasiFunctorClass (map s) ≫ₜ (R.post .lifted torus.cylinder torus.cylinder (into torus torus annulusReflection.reflection)).algebraClass

structure Realization.TorusIdentification (Q : Realization R) (s : torus.Decomposable)
    {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
      (p : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B (cylinderVacuumEnd R torus)) where
  i : Ho.of (jetFiber s) ≅ Ho.of B
  agrees_on_homology : DerivedBimodule.quasiFunctorClass (Q.map s) = DerivedBimodule.quasiFunctorClass i.hom ≫ₜ p.algebraClass

variable {k : Surface}

private lemma comp_eqv {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (f : A ⥤ B) (g : B ⥤ C) (h : f.IsEquivalence) (k : g.IsEquivalence) :
    (f ⋙ g).IsEquivalence := by infer_instance

lemma wireTransport_equivalence (s : F.Decomposable) :
    (SurfaceContexts.constantPaths s).IsEquivalence := by
  have : (SurfaceContexts.includePath s 0).IsEquivalence := SumGroupoid.slot_equiv ..
  exact comp_eqv (MappingGroupoid.constantFunctor Topology.Prism.unit F.surface.X)
    (SurfaceContexts.includePath s 0) (MappingGroupoid.instLevel ..) this

attribute [local instance] wireTransport_equivalence

def pushedCenters (s : F.Decomposable) (x : Holonomy.LoopBasis F k) :
    CategoryTheory.GroupoidCoefficients.LoopBasis k (pathFiber s).V :=
  x.freeGenerators.push (SurfaceContexts.constantPaths s)

lemma braids_along (s : F.Decomposable) (t : G.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {y : Holonomy.LoopBasis G k}
    {f : DirectEmbedding F G} {i : Legs k} (h : x.Along y f i) :
    (pushedCenters s x).IntertwinesLoops (pushedCenters t y) (boundaryWord k i)
      (placementPaths s t f.toFiberEmbedding) :=
  h.braid_transport.push _ _ _ (eqToHom (constantPaths_placementPaths ..))

lemma braids_false (s : F.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {f : FiberEmbedding F.surface F.surface}
      (h : x.MapsMeridian f false) :
    (pushedCenters s x).IntertwinesLoops (pushedCenters s x) generatorLoop (placementPaths s s f) :=
  h.forward.push _ _ _ (eqToHom (constantPaths_placementPaths ..))

lemma braids_true (s : F.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {f : FiberEmbedding F.surface F.surface}
      (h : x.MapsMeridian f true) :
    (pushedCenters s x).IntertwinesLoops (pushedCenters s x) inverseAnnulusLoop
      (placementPaths s s f) :=
  h.reverse.push _ _ _ (eqToHom (constantPaths_placementPaths ..))

def inducedMap (s : F.Decomposable) (x : Holonomy.LoopBasis F k) :
    DerivedHom (surfaceAlgebras.algebra k) (jetFiber s) :=
  ho (BouquetVacuum.d (pushedCenters s x))

variable (σ : BouquetVacuum.FullyFaithful)

include σ in
lemma inducedMap_iso (s : F.Decomposable) (x : Holonomy.LoopBasis F k) :
    IsIso (inducedMap s x) :=
  (BouquetVacuum.d_weakEquiv σ _).isIso

include σ in
lemma inducedMap_leg (s : F.Decomposable) (t : G.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {y : Holonomy.LoopBasis G k}
    {f : DirectEmbedding F G} {i : Legs k} (h : x.Along y f i) :
    inducedMap s x ≫ ho (FunctionAlgebra.send jetGroupSplitting
        (placementPaths s t f.toFiberEmbedding))
      = ho (surfaceAlgebras.legHom k i) ≫ inducedMap t y :=
  BouquetVacuum.d_leg σ (braids_along s t h)

namespace Realization

variable (Q : Realization R)

def chart (s : F.Decomposable) (x : Holonomy.LoopBasis F k) :
    DerivedHom (surfaceAlgebras.algebra k) (cylinderVacuumEnd R F) :=
  inducedMap s x ≫ Q.map s

private lemma sq {A B C D E F : CategoryTheory.BigradedDG.Morita.DGAlgebra} (a : DerivedHom A B)
    (b : DerivedHom B C)
    (c : DerivedHom C D) (d : DerivedHom E C) (e : DerivedHom A E)
    (f : DerivedHom B F) (t : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass F D)
    (h : a ≫ b = e ≫ d)
    (h' : DerivedBimodule.quasiFunctorClass (b ≫ c) = DerivedBimodule.quasiFunctorClass f ≫ₜ t) :
    DerivedBimodule.quasiFunctorClass (a ≫ f) ≫ₜ t = DerivedBimodule.quasiFunctorClass
      (e ≫ d ≫ c) := by
  rw [DerivedBimodule.quasiFunctorClass_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, ← h', ← DerivedBimodule.quasiFunctorClass_comp,
      ← _root_.CategoryTheory.Category.assoc, h, _root_.CategoryTheory.Category.assoc]

include σ

lemma chart_leg (s : F.Decomposable) (t : G.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {y : Holonomy.LoopBasis G k}
    {f : DirectEmbedding F G} {i : Legs k} (h : x.Along y f i) :
    DerivedBimodule.quasiFunctorClass (Q.chart s x) ≫ₜ (R.post .lifted F.cylinder G.cylinder
        f.toCylinderPlacement).algebraClass =
      DerivedBimodule.quasiFunctorClass (ho (surfaceAlgebras.legHom k i) ≫ Q.chart t y) :=
  sq (inducedMap s x) _ _ _ _ (Q.map s) _ (inducedMap_leg σ s t h) (Q.natural s t f)

lemma chart_allowFlip_false (s : F.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {f : DirectEmbedding F F}
      (h : x.MapsMeridian f.toFiberEmbedding false) :
    DerivedBimodule.quasiFunctorClass (Q.chart s x) ≫ₜ (R.post .lifted F.cylinder F.cylinder
        f.toCylinderPlacement).algebraClass =
      DerivedBimodule.quasiFunctorClass (Q.chart s x) := by
  have e :
      inducedMap s x ≫ ho (FunctionAlgebra.send jetGroupSplitting
          (placementPaths s s f.toFiberEmbedding)) = inducedMap s x :=
    BouquetVacuum.d_generatorLoop σ (braids_false s h)
  unfold chart
  rw [DerivedBimodule.quasiFunctorClass_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc, ← Q.natural s s f,
      ← DerivedBimodule.quasiFunctorClass_comp, ← _root_.CategoryTheory.Category.assoc, e,
      DerivedBimodule.quasiFunctorClass_comp]

lemma chart_allowFlip_true (s : F.Decomposable)
    {x : Holonomy.LoopBasis F .annulus} {f : DirectEmbedding F F}
      (h : x.MapsMeridian f.toFiberEmbedding true) :
    DerivedBimodule.quasiFunctorClass (Q.chart s x) ≫ₜ (R.post .lifted F.cylinder F.cylinder
        f.toCylinderPlacement).algebraClass =
      DerivedBimodule.quasiFunctorClass (ho surfaceAlgebras.revHom ≫ Q.chart s x) :=
  sq (inducedMap s x) _ _ (inducedMap s x) _ (Q.map s) _
    (BouquetVacuum.d_rev σ (braids_true s h)) (Q.natural s s f)

lemma chart_annulusReflection (s : torus.Decomposable) :
    ∃ z, DerivedBimodule.quasiFunctorClass (Q.chart s annularLoopBasis) ≫ₜ
      (R.post .lifted torus.cylinder torus.cylinder
        (into torus torus annulusReflection.reflection)).algebraClass =
      DerivedBimodule.quasiFunctorClass (ho (surfaceAlgebras.scalingHom z) ≫
          Q.chart s annularLoopBasis) := by
  obtain ⟨z, h⟩ := Q.reflection s
  exact ⟨z, sq (inducedMap s annularLoopBasis) _ _ (inducedMap s annularLoopBasis) _ (Q.map s) _
    (BouquetVacuum.mapScaled_generatorLoop σ (braids_false s allowFlip_annulusReflection) z) h⟩

omit σ

private lemma read_eq {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra} {t : DerivedHom A B}
    {p : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B C} {g : DerivedHom A C}
    (h : DerivedBimodule.quasiFunctorClass t ≫ₜ p.algebraClass =
        DerivedBimodule.quasiFunctorClass g) (u) :
    p.ring ((DerivedBimodule.quasiFunctorClass t).algebraMap u) =
      (DerivedBimodule.quasiFunctorClass g).algebraMap u := by
  rw [← h, comp_algebraMap]
  rfl

private lemma read_pair {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra} (f : A ⟶ B)
    (g : DerivedHom B C) (u) :
    (DerivedBimodule.quasiFunctorClass (ho f ≫ g)).algebraMap u =
      (DerivedBimodule.quasiFunctorClass g).algebraMap ((toArrow f).ring u) := by
  rw [DerivedBimodule.quasiFunctorClass_comp, comp_algebraMap, DerivedBimodule.quasiFunctorClass_ho]
  rfl

include σ

lemma ring_allowFlip_false (s : F.Decomposable)
    (x : Holonomy.LoopBasis F .annulus) (f : DirectEmbedding F F)
      (h : x.MapsMeridian f.toFiberEmbedding false) (u) :
    (R.post .lifted F.cylinder F.cylinder f.toCylinderPlacement).ring
      ((DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap u) =
      (DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap u :=
  read_eq (Q.chart_allowFlip_false σ s (f := f) h) u

lemma ring_allowFlip_true (s : F.Decomposable)
    (x : Holonomy.LoopBasis F .annulus) (f : DirectEmbedding F F)
      (h : x.MapsMeridian f.toFiberEmbedding true) (u) :
    (R.post .lifted F.cylinder F.cylinder f.toCylinderPlacement).ring
      ((DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap u) =
      (DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap (surfaceAlgebras.rev.ring u) :=
  (read_eq (Q.chart_allowFlip_true σ s (f := f) h) u).trans (read_pair ..)

lemma ring_annulusReflection (s : torus.Decomposable) :
    ∃ z, ∀ u, (R.post .lifted torus.cylinder torus.cylinder
        (into torus torus annulusReflection.reflection)).ring
        ((DerivedBimodule.quasiFunctorClass (Q.chart s annularLoopBasis)).algebraMap u) =
      (DerivedBimodule.quasiFunctorClass (Q.chart s annularLoopBasis)).algebraMap
        ((surfaceAlgebras.scaling z).ring u) := by
  obtain ⟨z, h⟩ := Q.chart_annulusReflection σ s
  exact ⟨z, fun u => (read_eq h u).trans (read_pair ..)⟩

omit σ

namespace TorusIdentification

variable {Q} {s : torus.Decomposable} {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {p : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B (cylinderVacuumEnd R torus)}
  (a : Q.TorusIdentification s p)

def d : DerivedHom (surfaceAlgebras.algebra .annulus) B := inducedMap s annularLoopBasis ≫ a.i.hom

include σ in
lemma d_iso : IsIso a.d := by
  have := inducedMap_iso σ s annularLoopBasis
  unfold d; infer_instance

lemma chart :
    DerivedBimodule.quasiFunctorClass (Q.chart s annularLoopBasis) =
      DerivedBimodule.quasiFunctorClass a.d ≫ₜ p.algebraClass := by
  rw [Realization.chart, DerivedBimodule.quasiFunctorClass_comp, a.agrees_on_homology, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc,
      ← DerivedBimodule.quasiFunctorClass_comp, d]

lemma ring (u) :
    p.ring ((DerivedBimodule.quasiFunctorClass a.d).algebraMap u) =
      (DerivedBimodule.quasiFunctorClass (Q.chart s annularLoopBasis)).algebraMap u :=
  read_eq a.chart.symm u

end TorusIdentification
end Realization
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere
