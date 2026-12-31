module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Base change for Grassmannians
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k} {M : QC X} {r : ℕ}

namespace Grass

variable (a : Y ⟶ X) (M : QC X) (r : ℕ)

/-- Base change map. -/
def pullback : Grass ((QC.pull a).obj M) r ⟶ Grass M r where
  app y := ⟨a.app y.base, y.pt⟩
  naturality φ y :=
    (map_eq_iff.mpr ⟨(a.naturality φ y.base).symm, rfl⟩).symm

lemma pullback_app (y : Grass ((QC.pull a).obj M) r A) :
    (pullback a M r).app y = ⟨a.app y.base, y.pt⟩ := rfl

lemma pullback_comp (b : Z ⟶ Y) :
    pullback (b ≫ a) M r =
      pullback b ((QC.pull a).obj M) r ≫ pullback a M r := rfl

lemma pullback_id : pullback (𝟙 X) M r = 𝟙 (Grass M r) := rfl

@[reassoc (attr := simp)]
lemma pullback_π : pullback a M r ≫ π M r = π ((QC.pull a).obj M) r ≫ a := rfl

lemma pullback_Q : (QC.pull (pullback a M r)).obj (Q M r) =
    Q ((QC.pull a).obj M) r := rfl

lemma pullback_q : (QC.pull (pullback a M r)).map (q M r) =
    q ((QC.pull a).obj M) r := rfl

lemma isPullback :
    IsPullback (pullback a M r) (π ((QC.pull a).obj M) r) (π M r) a := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · rintro A ⟨y, p⟩ ⟨z, q⟩ h h'
    change y = z at h'
    subst z
    change (⟨a.app y, p⟩ : Grass M r A) = ⟨a.app y, q⟩ at h
    cases h
    rfl
  · rintro A ⟨x, p⟩ y h
    change x = a.app y at h
    subst x
    exact ⟨⟨y, p⟩, rfl, rfl⟩

end Grass
end OAI.NumberTheory.Langlands.AG
