import OAI.CategoryTheory.DG.DerivedBimodule.FilteredClasses
import OAI.CategoryTheory.FilteredDG.ModuleExtraction
import OAI.Geometry.ExoticSphere.Charge.DiagonalModule

/-!
Viewing a bimodule as a module over the enveloping algebra gives the diagonal refinement of the
filtered comparison.
-/

/-! ## The diagonal `ModuleExtraction` -/

namespace OAI.CategoryTheory.FilteredDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG DG.DerivedBimodule
  BigradedDG.Morita.Pointed

namespace EnvelopingModule
open DG.Grassmann

variable {A B : Morita.DGAlgebra}

abbrev restrictDoubleOp (M : Morita.Bimodule A A) : Morita.Bimodule A A.op.op :=
  M.resR (DGCat.oppSquare.inv.app A.toCategory)

abbrev toLeftModule (M : Morita.Bimodule A A) : Morita.LeftModule (A ⊠ A.op) :=
  (restrictDoubleOp M).unsplit

abbrev restrictEnveloping (M : Morita.Bimodule A A) :
    Morita.LeftModule (Morita.envelopingAlgebra A) :=
  (toLeftModule M).resL ((A ⊠ A.op).inclusionFunctor _)

lemma lact_toLeftModule (M : Morita.Bimodule A A) (a b : GrassmannHom A.toCategory () ())
    (x : Grassmann.BimoduleFiber M () ()) :
    leftAct (toLeftModule M) (i := ((), ())) (i' := ((), ())) (j := ())
      (tensorHom a (Grassmann.op b)) x = leftAct M a (rightAct M x b) :=
  Morita.Bimodule.leftAction_unsplit (restrictDoubleOp M) a (Grassmann.op b) x

attribute [local irreducible] map leftAct rightAct tensorHom

abbrev toLeftModuleMap (f : A ⟶ B) {M : Morita.Bimodule A A} {N : Morita.Bimodule B B}
    (p : BimoduleMapOver f f M N) :
    toLeftModule M ⟶ (toLeftModule N).resL (Geometry.ExoticSphere.Charge.Diagonal.wide f) :=
  moduleMapOnProduct _ _ (fun _ _ => p.app () ()) (by
    intro i i' j j' a b x
    let b' := unop (A := A.toCategory) b
    have hb : b = Grassmann.op b' := rfl
    rw [hb]
    erw [lact_toLeftModule M a b', leftAct_restrict (toLeftModule N)
        (Geometry.ExoticSphere.Charge.Diagonal.wide f),
        Geometry.ExoticSphere.Charge.Diagonal.via_wide f a b',
      lact_toLeftModule]
    change mapFiber p.toBimoduleHom.asHom _ _ _ = _
    erw [mapFiber_leftAct, mapFiber_rightAct, leftAct_restrict, rightAct_restrict]; rfl)

lemma restrictEnveloping_linear (f : A ⟶ B) {M : Morita.Bimodule A A} {N : Morita.Bimodule B B}
    (p : BimoduleMapOver f f M N) (a x) :
    p.app () () (((restrictEnveloping M).pairLeft () () ()).e a x) =
      ((restrictEnveloping N).pairLeft () () ()).e (Morita.DGAlgebra.chainMap
          (Geometry.ExoticSphere.Charge.Diagonal.enveloping f) a) (p.app () () x) :=
  (toLeftModuleMap f p).underlying.left_natural () ((), ()) ((), ()) a x

end EnvelopingModule

open OAI.Geometry.ExoticSphere.Charge.Diagonal

private abbrev algebraMap {A B : Morita.DGAlgebra} (f : A ⟶ B) :
    ModuleExtraction.IdentityOnObjects A B where
  app _ _ := Morita.DGAlgebra.chainMap f
  comp := f.map_comp
  unit _ := f.map_unit ()

private lemma enveloping_id (A : Morita.DGAlgebra) : enveloping (𝟙 A) = 𝟙 _ := by
  erw [enveloping, Morita.DGAlgebra.opp.map_id, MonoidalCategory.id_tensorHom_id]
  rfl

def diagonalExtraction : ModuleExtraction Unit where
  chosen := ()
  baseDG X := Morita.envelopingAlgebra (IndexedDG.endAlgebra.obj X)
  strict f := algebraMap (enveloping (IndexedDG.endAlgebra.map f))
  strict_id X i j a := by
    rw [IndexedDG.endAlgebra.map_id, enveloping_id]
    rfl
  moduleStructure _ M := {
    act := fun i j => (EnvelopingModule.restrictEnveloping M).pairLeft i j ()
    assoc := fun _ _ _ => (EnvelopingModule.restrictEnveloping M).underlying.assocLeft ..
    unit := fun _ _ => (EnvelopingModule.restrictEnveloping M).unital.b .. }
  linear f _ _ p _ _ := EnvelopingModule.restrictEnveloping_linear (IndexedDG.endAlgebra.map f) p
  mapClass f := graphClass (env (IndexedDG.homotopical_endAlgebra.map f))
  mapClass_ho f := by
    rw [Homotopical.map_ho, env_ho, graphClass_ho]; rfl
  mapClass_id X := by
    rw [Homotopical.map_id, env_id, graphClass_id]; rfl
  mapClass_comp f g := by
    rw [Homotopical.map_comp, env_comp, graphClass_comp]; rfl

lemma diagonal_bimodule (X : IndexedDG Unit) (M : X.Kernel) :
    diagonalExtraction.toModule X M = EnvelopingModule.restrictEnveloping M := rfl

lemma diagonal_moduleClass (X : IndexedDG Unit) (M : X.Kernel) :
    diagonalExtraction.moduleClass X M = (EnvelopingModule.restrictEnveloping M).zeroMark := by
  rw [ModuleExtraction.moduleClass, diagonal_bimodule]; rfl

lemma diagonal_class (X : IndexedDG Unit) :
    diagonalExtraction.identityClass X = diagonalClass X.dg := rfl

lemma diagonal_map {X Y : IndexedDG Unit} (f : DerivedHom X Y) :
    diagonalExtraction.mapClass f = graphClass (env (IndexedDG.homotopical_endAlgebra.map f)) := rfl

private lemma comp_class {A B C : Morita.DGAlgebra} (x : MarkedClass A B) (y : MarkedClass B C) :
    (x ⋈ₘ y) = KernelClass.compose (X := alg A) (Y := alg B) (Z := alg C) x y := rfl

namespace PointedCat

variable {c : GradingBounds}

abbrev diagonalLayer (X : PointedCat c) (w : Weight) :
    Morita.LeftModule (Morita.envelopingAlgebra (weightZero.obj X)) :=
  EnvelopingModule.restrictEnveloping (X.weightBimodule w)

lemma diagonal_weightClass (X : PointedCat c) (w : Weight) :
    diagonalExtraction.weightClass X w = (diagonalLayer X w).zeroMark :=
  diagonal_moduleClass _ _

lemma diagonal_iso [HasCofModel (PointedCat c)] {X Y : PointedCat c}
    (e : Ho.of X ≅ Ho.of Y) (w : Weight) :
    (diagonalLayer X w).zeroMark =
      graphClass (env (homotopical_weightZero.map e.hom)) ⋈ₘ (diagonalLayer Y w).zeroMark := by
  erw [← diagonal_weightClass, ← diagonal_weightClass, ← endAlgebra_weightZero,
    ← diagonal_map, comp_class]
  exact diagonalExtraction.weightClass_iso e w

end PointedCat

lemma ComparisonData.diagonal_hasRefinement [HasCofModel (PointedCat .graded)]
    (R : ComparisonData Unit) :
    MarkedClass.HasRefinement (diagonalClass R.gradedAlgebra)
      (graphClass (env R.algebraComparison) ⋈ₘ diagonalClass R.totalAlgebra)
      (fun n d => (PointedCat.diagonalLayer R.secondGraded (n+1, d)).zeroMark) := by
  erw [← diagonal_class (IndexedFiltered.weightZero.obj R.secondGraded), ← diagonal_class (IndexedFiltered.total.obj R.first),
    ← diagonal_map R.compare, comp_class, ← funext (fun n => funext
      (fun d => PointedCat.diagonal_weightClass R.secondGraded (n+1, d)))]
  exact diagonalExtraction.hasRefinement R

end

end OAI.CategoryTheory.FilteredDG
