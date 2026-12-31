module

public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-! # Relative affine space -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

open QC (unit)

/-- Affine space over `X` with coordinates indexed by `ι`. -/
def AffSpace (X : Space k) (ι : Type) : Space k where
  obj A := X A × (ι → A)
  map φ x := (X.map φ x.1, fun i => φ (x.2 i))
  map_id x := Prod.ext (X.map_id x.1) rfl
  map_comp φ ψ x := Prod.ext (X.map_comp φ ψ x.1) rfl

namespace AffSpace

@[simp] lemma fst_map (φ : A ⟶ B) (x : AffSpace X ι A) :
    ((AffSpace X ι).map φ x).1 = X.map φ x.1 := rfl

@[simp] lemma snd_map (φ : A ⟶ B) (x : AffSpace X ι A) (i : ι) :
    ((AffSpace X ι).map φ x).2 i = φ (x.2 i) := rfl

/-- Projection. -/
def π (X : Space k) (ι : Type) : AffSpace X ι ⟶ X :=
  ⟨fun x => x.1, fun _ _ => rfl⟩

@[simp] lemma π_app (x : AffSpace X ι A) :
    (π X ι).app x = x.1 := rfl

/-- Coordinate function. -/
def coord (X : Space k) (i : ι) : (unit (AffSpace X ι)).Sec :=
  ⟨fun x => x.2 i, by rintro _ _ _ _ _ rfl; rfl⟩

@[simp] lemma eval_coord (x : AffSpace X ι A) (i : ι) :
    (coord X i).eval x = x.2 i := rfl

variable (f : Y ⟶ X) (s : ι → (unit Y).Sec)

/-- A map to affine space, specified by functions. -/
def lift : Y ⟶ AffSpace X ι where
  app y := (f.app y, fun i => (s i).eval y)
  naturality φ y :=
    Prod.ext (f.naturality φ y) (funext fun i => ((s i).naturality φ rfl).symm)

@[simp] lemma lift_app (y : Y A) :
    (lift f s).app y = (f.app y, fun i => (s i).eval y) := rfl

@[reassoc (attr := simp)] lemma lift_π :
    lift f s ≫ π X ι = f := rfl

lemma lift_coord (i : ι) :
    (coord X i).pull (lift f s) = s i := rfl

lemma lift_pull (h : Y ⟶ AffSpace X ι) :
    lift (h ≫ π X ι) (fun i => (coord X i).pull h) = h := rfl

lemma lift_comp (g : Z ⟶ Y) :
    lift (g ≫ f) (fun i => (s i).pull g) = g ≫ lift f s := rfl

lemma hom_ext {f g : Y ⟶ AffSpace X ι}
    (hπ : f ≫ π X ι = g ≫ π X ι)
    (hs : ∀ i, (coord X i).pull f = (coord X i).pull g) :
    f = g :=
  congrArg₂ lift hπ (funext hs)

/-- Change base. -/
def map (f : Y ⟶ X) (ι : Type) : AffSpace Y ι ⟶ AffSpace X ι :=
  lift (π Y ι ≫ f) (coord Y)

@[simp] lemma map_app (x : AffSpace Y ι A) :
    (map f ι).app x = (f.app x.1, x.2) := rfl

lemma map_id : map (𝟙 X) ι = 𝟙 _ := rfl

lemma map_comp (g : Z ⟶ Y) :
    map (g ≫ f) ι = map g ι ≫ map f ι := rfl

lemma map_π :
    map f ι ≫ π X ι = π Y ι ≫ f := rfl

lemma map_coord (i : ι) :
    (coord X i).pull (map f ι) = coord Y i := rfl

end AffSpace
end OAI.NumberTheory.Langlands.AG
