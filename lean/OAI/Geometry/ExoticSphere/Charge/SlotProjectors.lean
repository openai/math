import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions
import OAI.Geometry.ExoticSphere.Charge.CollarAction
import OAI.Geometry.ExoticSphere.Charge.UnitRetracts

/-!
The orthogonal block decomposition of a slot gives the unit retraction for its denominator
localization.
-/

/-! ## Unary slot pass by orthogonal blocks -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

section Corner

variable {L I : Type} {A : Morita.IndexedCategory I} {D : Set (Morita.PolynomialRing L)}
variable (t : Morita.PolynomialLocalization A D) (i : I)

/-- Corner localizes with the same denominators. -/
lemma denoms_incl :
    (A.inclusion (fun _ : Unit => i)).MatchesDenominators
      (Morita.constantFamilies (A := A.endAlgebra i) (t.eval i '' D))
      ((fun p j => t.eval j p) '' D) := by
  rintro ⟨⟩
  ext x
  constructor
  · rintro ⟨s, ⟨p, h, e⟩, rfl⟩
    refine ⟨_, ⟨p, h, rfl⟩, ?_⟩
    dsimp only; rw [← e]
    exact (A.inclusion_apply _ _).symm
  · rintro ⟨_, ⟨p, h, rfl⟩, rfl⟩
    exact ⟨(fun _ => t.eval i p), ⟨p, h, rfl⟩, A.inclusion_apply _ _⟩

lemma endMap_comp_basepointInclusion :
    (t.endMap i).pointed () ≫ᵥ (atObject t.target i).basepointInclusion =
      (atObject A i).basepointInclusion ≫ᵥ t.map.pointed i := by
  have h := (t.map.pointed i).onBasepointEnd_basepointInclusion
  rw [PointedFunctor.onBasepointEnd_pointedFunctor,
      Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism] at h
  exact h

lemma hasUnitRetract_endMap (b : Morita.FractionCalculus) (H : Morita.PerfectHulls)
    (h : (t.perfectCategory H).GeneratesWithOrthogonal ((t.perfectHull H).includeObj i)) :
    HasUnitRetract (atObject A i).basepointInclusion ((t.endMap i).pointed ()) :=
  HasUnitRetract.along (t.map.pointed i) (atObject t.target i).basepointInclusion
    ((b.bimoduleFractions (t.endMap_isLocalization i)).baseChangeR
        (b.bimoduleFractions t.isLocalization) (denoms_incl t i)
      (endMap_comp_basepointInclusion t i).symm)
    ((b.bimoduleFractions (t.endMap_isLocalization i)).baseChangeL
        (b.bimoduleFractions t.isLocalization) (denoms_incl t i)
      (endMap_comp_basepointInclusion t i).symm)
    (PointedCategory.basepointSplitting_of_hull (t.perfectHull H) h)

end Corner

open Skein.EnhancedSewing AnnularWords Decomposition Incidence Collar

variable {m : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd m R) ()}
variable {S : AnnularAction H b pin}

lemma isBlock_slotUnit (T : TorusLines S) : S.category.GeneratesWithOrthogonal S.unit := by
  intro P z orth
  apply T.gen
  intro i
  by_cases hi : i = 0
  · rw [hi, T.zero]
    exact z
  · apply orth
    rw [← T.zero]
    exact T.orth _ _ (by simp [EqualUpToSign, hi])

lemma hasUnitRetract_slot (p : Morita.FractionCalculus) (T : TorusLines S) :
    HasUnitRetract (atObject (torusCategory m R).underlying emptyTangle).basepointInclusion
      ((S.slot.endMap emptyTangle).pointed ()) :=
  hasUnitRetract_endMap S.slot emptyTangle p H (isBlock_slotUnit T)

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere
