import OAI.CategoryTheory.DG.CartesianModules
import OAI.CategoryTheory.DG.DGModule.Extension

/-!
Cocartesian morphisms of DG modules over a varying base are characterized by extension of scalars.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function

universe v v' u u'

open RepLift DGModule TotalRepOver

namespace TotalRep

variable {X Y : TotalRep}

theorem cocartesian_iff (f : X ⟶ Y) :
    Cocartesian forgetRep f ↔ ∀ M : DGModule Y.base,
      Bijective (fun g : Y.rep ⟶ M => f.hom ≫ (pull f.base).map g) := by
  constructor
  · intro h M
    let Z : TotalRep := ⟨_, M⟩
    refine ⟨?_, ?_⟩
    · intro a b e
      have : (⟨𝟙 _, a⟩ : Y ⟶ Z) = ⟨𝟙 _, b⟩ :=
        h.ext rfl (TotalRepOver.Hom.ext rfl (heq_of_eq e))
      injection this
    · intro c
      obtain ⟨⟨k, a⟩, e, w⟩ := (h (⟨f.base, c⟩ : X ⟶ Z) (𝟙 _) rfl).exists
      change k = 𝟙 _ at e
      subst k
      exact ⟨a, eq_of_heq (TotalRepOver.Hom.mk.inj w).2⟩
  · rintro h Z ⟨ℓ, c⟩ k e
    change f.base ≫ k = ℓ at e
    subst ℓ
    obtain ⟨a, w⟩ := (h (restrict k Z.rep)).surjective c
    refine ⟨⟨k, a⟩, ⟨rfl, TotalRepOver.Hom.ext rfl (heq_of_eq w)⟩, ?_⟩

    rintro ⟨k', a'⟩ ⟨ek, w'⟩
    change k' = k at ek
    subst k'
    exact TotalRepOver.Hom.ext rfl (heq_of_eq ((h _).injective
      ((eq_of_heq (TotalRepOver.Hom.mk.inj w').2).trans w.symm)))

variable {A B : DG.DGCat}

theorem cocartesian_push (u : A ⟶ B) (M : DGModule A) :
    Cocartesian forgetRep (x := ⟨A, M⟩) (y := ⟨B, (push u).obj M⟩)
      ⟨u, (pushPullAdj u).unit.app M⟩ := by
  refine (cocartesian_iff _).mpr fun N => ?_
  exact ((pushPullAdj u).homEquiv M N).bijective

end TotalRep

end

end OAI.CategoryTheory.DG
