module

public import OAI.NumberTheory.Langlands.AG.BivBasic

/-!
# Gluing operational classes across squares (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Limits

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S]
  {X R C D : S} {j : D ⟶ R} {p : D ⟶ C} {f : R ⟶ X} {i : C ⟶ X}

/-- Surjectivity part of abstract blowup-square descent for homogeneous operations
supported on an arbitrary `Z`. -/
def OpGlueSquare (j : D ⟶ R) (p : D ⟶ C) (f : R ⟶ X) (i : C ⟶ X) : Prop :=
  ∀ ⦃Z ZR ZC ZD : S⦄ ⦃z : Z ⟶ X⦄ ⦃zR : ZR ⟶ R⦄ ⦃zC : ZC ⟶ C⦄ ⦃zD : ZD ⟶ D⦄
    ⦃jz : ZD ⟶ ZR⦄ ⦃pz : ZD ⟶ ZC⦄ ⦃fz : ZR ⟶ Z⦄ ⦃iz : ZC ⟶ Z⦄ ⦃k : ℤ⦄ (_ : BRep z)
    (sj : IsPullback jz zD zR j) (sp : IsPullback pz zD zC p)
    (sf : IsPullback fz zR z f) (si : IsPullback iz zC z i) (_ : jz ≫ fz = pz ≫ iz)
    ⦃α : Op zR⦄ ⦃β : Op zC⦄,
    α.HasDegree k → β.HasDegree k → α.base sj = β.base sp →
    ∃ γ : Op z, γ.HasDegree k ∧ γ.base sf = α ∧ γ.base si = β

/-- Case of support on the (embedded) center. -/
lemma OpGlueSquare.center (h : OpGlueSquare j p f i) (sq : IsPullback j p f i) (ri : BRep i)
    (mj : IsPullback (𝟙 D) (𝟙 D) j j) (mi : IsPullback (𝟙 C) (𝟙 C) i i)
    {α : Op j} {β : Op (𝟙 C)} {k : ℤ} (da : α.HasDegree k) (db : β.HasDegree k)
    (eq : α.base mj = β.base (.id_vert p)) :
    ∃ γ : Op i, γ.HasDegree k ∧ γ.base sq.flip = α ∧ γ.base mi = β :=
  h ri mj (.id_vert _) sq.flip mi (by simp) da db eq

end OAI.NumberTheory.Langlands.AG
