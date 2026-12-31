module

public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import Mathlib.CategoryTheory.Adjunction.Unique
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.QC.Spec

/-!
# Composition and identities for pushforward; modules on the base
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- Identity pushforward. -/
def pushId (X : Space k) : push (𝟙 X) ≅ 𝟭 (QC X) :=
  letI : HasPush (𝟙 X) := inferInstanceAs (𝟭 (QC X)).IsLeftAdjoint
  (pullPushAdj _).rightAdjointUniq Adjunction.id

/-- Composition of pushforwards. -/
def pushComp (f : X ⟶ Y) (g : Y ⟶ Z) [HasPush f] [HasPush g] :
    push (f ≫ g) ≅ push f ⋙ push g :=
  letI : HasPush (f ≫ g) := inferInstanceAs (pull g ⋙ pull f).IsLeftAdjoint
  (pullPushAdj _).rightAdjointUniq ((pullPushAdj g).comp (pullPushAdj f))

lemma pull_equivalence (f : X ⟶ Y) [IsIso f] : (pull f).IsEquivalence := by
  have h : pull f ⋙ pull (inv f) = 𝟭 _ := by
    change pull (_ ≫ _) = _
    rw [IsIso.inv_hom_id]; rfl
  have i : pull (inv f) ⋙ pull f = 𝟭 _ := by
    change pull (_ ≫ _) = _
    rw [IsIso.hom_inv_id]; rfl
  exact inferInstanceAs
    (CategoryTheory.Equivalence.mk _ _ (eqToIso h.symm) (eqToIso i)).functor.IsEquivalence

instance : (evalPt k).IsEquivalence := by
  have e (A : CommAlgCat.{0} k) (f : Spec A ⟶ pt k) [IsIso f] :
      (pull f ⋙ specEv A).IsEquivalence := by
    have := pull_equivalence f
    infer_instance
  exact e _ (ptIso k).inv

end QC
end OAI.NumberTheory.Langlands.AG
