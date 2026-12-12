import OAI.CategoryTheory.BigradedDG.Morita.CofiberBounds
import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing

/-!
Support and local nilpotence conditions on the cone of the bar counit imply that induction recovers
a pointed module.
-/

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! The extension map of `Morita.RightExtensionEquivalence` is induced by a strict bar
augmentation (`returnMap`). -/
namespace SupportInduction

variable {I J : Type} {B : Morita.IndexedCategory J} (f : I → J)

lemma locallyNilpotent_cone {P Q : Morita.RightModule B} (g : Morita.BimoduleMap P Q) {j}
    (v : B.cohomHom j j)
    (n : Morita.LocallyNilpotent (P.rightEndAction () v)) (m : Morita.LocallyNilpotent
        (Q.rightEndAction () v)) :
    Morita.LocallyNilpotent (g.cone.rightEndAction () v) :=
  (Morita.locallyNilpotent_iff (g.cone.rightAction.flip v)).mp
    ((g.underlying.asRight ()).nil_cone v
      ((Morita.locallyNilpotent_iff (P.rightAction.flip v)).mpr n)
      ((Morita.locallyNilpotent_iff (Q.rightAction.flip v)).mpr m))

lemma counitCone_supported (P : Morita.RightModule B) :
    Morita.SupportedKernel f P (P.returnMap (B.inclusionFunctor f)).cone where
  vanishes_on_image i := by
    have ff : (B.inclusion f).FullyFaithful := by
      intro a b
      rw [funext (fun x : (B.restrict f).cohomHom a b => B.inclusion_apply f x)]
      exact Function.bijective_id
    exact (Morita.acyclic_iff_subsingleton _).mp
      (((P.returnMap (B.inclusionFunctor f)).app () (f i)).quasiIso_iff_acyclic_cone.mp
        (P.returnMap_quasi (B.inclusionFunctor f) ff () i))
  inherits_nilpotence v nil near :=
    locallyNilpotent_cone _ _ (Morita.locallyNilpotent_bar _ _ _ v (fun i => Morita.locallyNilpotent_precomp (near i))) nil

lemma counit_quasiIso (P : Morita.RightModule B) (c : Morita.DetectsSupportedKernel f P) :
    (P.returnMap (B.inclusionFunctor f)).QuasiIso := by
  rintro _ j
  exact ((P.returnMap (B.inclusionFunctor f)).app () j).quasiIso_iff_acyclic_cone.mpr
    ((Morita.acyclic_iff_subsingleton _).mpr (c _ (counitCone_supported f P) j))

def inducedRight (i) (P : Morita.PointedRightModule B (f i))
    (c : Morita.DetectsSupportedKernel f P.bimodule) :
    Morita.RightExtensionEquivalence f i P := by
  let e :=
    (P.bimodule.returnMap (B.inclusionFunctor f)).toDerivedIso (counit_quasiIso f P.bimodule c)
  have app (a) (x : (Morita.restrictRight f i P).bimodule.cohomology () a) :
      e.cohomMap (x ⋈ (B.inclusion f).mark a) = x := by
    erw [show e = _ from rfl, Morita.BimoduleMap.toDerivedIso_h]
    exact P.bimodule.returnMap_barPairing (B.inclusionFunctor f) x
  exact ⟨⟨e, app i _⟩, app⟩

def restrictedLeft (i) (P : Morita.PointedLeftModule B (f i)) :
    Morita.LeftRestrictionEquivalence f i P where
  ext := ⟨P.bimodule.asRestriction (B.inclusionFunctor f), P.bimodule.asRestriction_h (B.inclusionFunctor f) _⟩
  app _ x := P.bimodule.asRestriction_h (B.inclusionFunctor f) x

end SupportInduction

def supportInduction : Morita.RestrictionCalculus where
  extendRight := SupportInduction.inducedRight
  restrictLeft := SupportInduction.restrictedLeft

end

end OAI.CategoryTheory.BigradedDG
