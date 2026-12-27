module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tex
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Biproduct inputs to GL

The map `deficit` measures failure of additivity on vertical homology by
subtracting both projection maps from the direct-sum map.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

/-- Explicit biproduct equations. -/
structure Pairing (i : X ⟶ Y) (p : Y ⟶ Z) (r : Y ⟶ X) (s : Z ⟶ Y) : Prop where
  ir : i ≫ r = 𝟙 _
  sp : s ≫ p = 𝟙 _
  ip : i ≫ p = 0
  sr : s ≫ r = 0
  total : r ≫ i + p ≫ s = 𝟙 _

def Bisect (i : X ⟶ Y) (p : Y ⟶ Z) : Prop := ∃ r s, Pairing i p r s

/-- Zero and binary biproduct package. -/
structure Parcel (C : Type*) [Category* C] [Preadditive C] where
  nil : C
  zero : IsZero nil
  join : C × C ⥤ C
  inj : CategoryTheory.Prod.fst C C ⟶ join
  sec : CategoryTheory.Prod.snd C C ⟶ join
  ret : join ⟶ CategoryTheory.Prod.fst C C
  prj : join ⟶ CategoryTheory.Prod.snd C C
  pair (x : C × C) : Pairing (inj.app x) (prj.app x) (ret.app x) (sec.app x)

end BSD.P6.PathMark.Paint

namespace BSD.P6.PathMark.Aces

open Paint

variable {C : Type 1} [Category.{0} C] [Preadditive C]

/-- Shorts precisely split exact. -/
def Halves (A : Aces C) : Prop :=
  ∀ ⦃X Y Z : C⦄ (i : X ⟶ Y) (p : Y ⟶ Z), A.short i p ↔ Bisect i p


/-- Direct sum defect relation in vertical homology. -/
def deficit (P : Parcel C) {d : ℤ} : Light (C × C) d →ₗ[ℚ] Light C d :=
  pale P.join - pale (CategoryTheory.Prod.fst _ _) - pale (CategoryTheory.Prod.snd _ _)

/-- Presentation of K as vertical homology modulo additivity. -/
structure GL (A : Aces C) (P : Parcel C) : Prop where
  onto {d : ℤ} : Function.Surjective (A.red (d := d))
  relations {d : ℤ} (x : Light C d) : A.red x = 0 ↔ ∃ y, deficit P y = x

end BSD.P6.PathMark.Aces
end
end OAI.NumberTheory.BirchSwinnertonDyer
