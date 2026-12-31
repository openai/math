module

public import OAI.NumberTheory.Langlands.AG.ValuativeDefs
public import OAI.NumberTheory.Langlands.AG.Limits
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Valuative property lemmas
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

variable {k : Type} [CommRing k] {X Y Z W : Space k}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ValuativeExistence.comp (hf : ValuativeExistence f) (hg : ValuativeExistence g) :
    ValuativeExistence (f ≫ g) := by
  intro V _ _ x z e
  obtain ⟨y, hey, hy⟩ := hg (f.app x) z e
  obtain ⟨v, hev, hv⟩ := hf x y hey.symm
  exact ⟨v, hev, by rw [Space.comp_app, hv, hy]⟩

lemma ValuativeUniqueness.comp (hf : ValuativeUniqueness f) (hg : ValuativeUniqueness g) :
    ValuativeUniqueness (f ≫ g) := by
  intro V _ _ x y e h
  refine hf x y e (hg _ _ ?_ h)
  rw [← f.naturality, ← f.naturality, e]

lemma ValuativeExistence.of_comp (h : ValuativeExistence (f ≫ g))
    (hg : ValuativeUniqueness g) : ValuativeExistence f := by
  intro V _ _ x y e
  obtain ⟨z, hez, hz⟩ := h x (g.app y) (by rw [Space.comp_app, e, g.naturality])
  exact ⟨z, hez, hg _ _ (by rw [← f.naturality, hez, e]) hz⟩


lemma ValuativeExistence.baseChange (hf : ValuativeExistence f)
    {g : Z ⟶ Y} {p : W ⟶ X} {q : W ⟶ Z} (h : IsPullback p q f g) :
    ValuativeExistence q := by
  intro V _ _ w z e
  obtain ⟨x, hex, hx⟩ := hf (p.app w) (g.app z) (by rw [h.w_app, e, g.naturality])
  obtain ⟨v, rfl, rfl⟩ := h.exists_app x z hx
  exact ⟨v, h.app_ext (by rw [p.naturality, hex]) (by rw [q.naturality, e]), rfl⟩

lemma ValuativeUniqueness.baseChange (hf : ValuativeUniqueness f)
    {g : Z ⟶ Y} {p : W ⟶ X} {q : W ⟶ Z} (h : IsPullback p q f g) :
    ValuativeUniqueness q := by
  intro V _ _ w w' e he
  apply h.app_ext _ he
  exact hf _ _ (by rw [← p.naturality, ← p.naturality, e])
    (by rw [h.w_app, h.w_app, he])

/-- Transfer existence to any fraction ring. -/
lemma ValuativeExistence.exists_lift (hf : ValuativeExistence f)
    {V K : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]
    [Algebra V K] [IsScalarTower k V K] [IsFractionRing V K]
    (x : X K) (y : Y V)
    (h : f.app x = Y.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)) y) :
    ∃ z : X V, X.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)) z = x ∧
      f.app z = y := by
  let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)
  let e := IsLocalization.algEquiv (nonZeroDivisors V) K (FractionRing V)
  let a : K ⟶ fracAlg V := CommAlgCat.ofHom (e.toAlgHom.restrictScalars k)
  let b : fracAlg V ⟶ K := CommAlgCat.ofHom (e.symm.toAlgHom.restrictScalars k)
  have h1 : i ≫ a = toFrac V := by ext; exact e.commutes _
  have h2 : a ≫ b = 𝟙 _ := by ext; exact e.symm_apply_apply _
  obtain ⟨z, hz, hz'⟩ := hf (X.map a x) y (by rw [f.naturality, h, ← Y.map_comp, h1])
  refine ⟨z, ?_, hz'⟩
  rw [← h1, X.map_comp] at hz
  apply_fun X.map b at hz
  rw [← X.map_comp a b, ← X.map_comp a b, h2, X.map_id, X.map_id] at hz
  exact hz

end OAI.NumberTheory.Langlands.AG
