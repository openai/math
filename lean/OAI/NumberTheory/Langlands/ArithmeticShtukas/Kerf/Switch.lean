module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-!
## Delivery and the assay switch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open CategoryTheory LatticeModifications Cache
variable {M : Type} {C C' Y Y' A A' : Type}
    [Category C] [Category C'] [Category Y] [Category Y'] [Category A] [Category A']

/-- Compatibility between two deliveries. -/
def Switched (F : C ⥤ A) (r t : Row M C) (k : r.src ⟶ t.src)
    (u v : Row M A) (a : u.src ⟶ v.src) : Prop :=
  ∃ (i : u ≅ r.map F) (j : v ≅ t.map F),
    a ≫ j.hom.src = i.hom.src ≫ F.map k

def Aligned (X : Y' ⥤ Y) {F : C ⥤ A} {F' : C' ⥤ A'}
    {φ : A' ⥤ A} {H : C' ⥤ C} (b : F' ⋙ φ ≅ H ⋙ F)
    {T : Y} {T' : Y'} (t : T ⟶ X.obj T') {P : C} {P' : C'} (s : P ⟶ H.obj P')
    (Γ : Y ⥤ A) (α : Γ.obj T ⟶ F.obj P)
    (Γ' : Y' ⥤ A') (α' : Γ'.obj T' ⟶ F'.obj P') : Prop :=
  ∃ e : X ⋙ Γ ≅ Γ' ⋙ φ, Γ.map t ≫ e.hom.app T' ≫ φ.map α' ≫ b.hom.app P' =
    α ≫ F.map s

lemma switch
    {X : Y' ⥤ Y} {Γ : Y ⥤ A} {Γ' : Y' ⥤ A'}
    {F : C ⥤ A} {F' : C' ⥤ A'} {φ : A' ⥤ A} {H : C' ⥤ C}
    {b : F' ⋙ φ ≅ H ⋙ F}
    {r : Row M C} {r' : Row M C'} {u : Row M Y} {u' : Row M Y'}
    {i : u.map Γ ≅ r.map F} {i' : u'.map Γ' ≅ r'.map F'}
    {k : r.src ⟶ H.obj r'.src}
    {T : Y} {T' : Y'} {z : u.src ≅ T} {z' : u'.src ≅ T'}
    {P : C} {P' : C'}
    {α : Γ.obj T ⟶ F.obj P} {α' : Γ'.obj T' ⟶ F'.obj P'}
    {t : T ⟶ X.obj T'} {s : P ⟶ H.obj P'}
    {f : P ⟶ r.src} {f' : P' ⟶ r'.src}
    (hi : i.hom.src = Γ.map z.hom ≫ α ≫ F.map f)
    (hi' : i'.hom.src = Γ'.map z'.hom ≫ α' ≫ F'.map f')
    (sq : Aligned X b t s Γ α Γ' α')
    (naturality : f ≫ k = s ≫ H.map f') :
    Switched F r (r'.map H) k (u.map Γ) ((u'.map X).map Γ)
      (Γ.map (z.hom ≫ t ≫ X.map z'.inv)) := by
  obtain ⟨e,square⟩ := sq
  refine ⟨i,(u'.moveIso e ≪≫ Row.mapIso i' φ) ≪≫ r'.moveIso b, ?_⟩
  change _ ≫ (e.hom.app _ ≫ φ.map i'.hom.src) ≫ b.hom.app _ = _
  have nat : Γ.map (X.map z'.inv) ≫ e.hom.app _ =
      e.hom.app _ ≫ φ.map (Γ'.map z'.inv) :=
    e.hom.naturality _
  have back : φ.map (F'.map f') ≫ b.hom.app _ =
      b.hom.app _ ≫ F.map (H.map f') :=
    b.hom.naturality _
  have cancel : φ.map (Γ'.map z'.inv) ≫ φ.map (Γ'.map z'.hom) = 𝟙 _ := by
    rw [← φ.map_comp, ← Γ'.map_comp]
    simp
  erw [hi, hi', Γ.map_comp, Γ.map_comp,
    Category.assoc (Γ.map z.hom) (Γ.map t ≫ _),
    Category.assoc (Γ.map t), Category.assoc (e.hom.app _),
    ← Category.assoc (Γ.map (X.map _)), nat, Category.assoc (e.hom.app _),
    φ.map_comp, φ.map_comp, Category.assoc (φ.map (Γ'.map z'.hom)),
    Category.assoc (φ.map α'), ← Category.assoc (φ.map (Γ'.map z'.inv)), cancel,
    Category.id_comp, back,
    ← Category.assoc (φ.map α'), ← Category.assoc (e.hom.app _),
    ← Category.assoc (Γ.map t), square,
    Category.assoc α, Category.assoc (Γ.map z.hom), Category.assoc α,
    ← F.map_comp, ← F.map_comp, naturality]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
