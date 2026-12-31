module

public import OAI.NumberTheory.Langlands.DG.Linear
public import OAI.NumberTheory.Langlands.DG.Deg

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

variable (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℚ C]

def compLin {X Y Z : C} : Ch.pure 0 (Y ⟶ Z) →ₗ[ℚ] Ch.pure 0 (X ⟶ Y) →ₗ[ℚ]
    Ch.pure 0 (X ⟶ Z) :=
  show (Y ⟶ Z) →ₗ[ℚ] (X ⟶ Y) →ₗ[ℚ] (X ⟶ Z) from {
  toFun := Linear.rightComp ℚ X
  map_add' _ _ := LinearMap.ext fun _ => Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => Linear.comp_smul _ _ _ _ _ _ }

/-- Ordinary ℚ-linear category, as a dg category concentrated in degree zero. -/
def lin : DGCat where
  Obj := C
  hom X Y := Ch.pure 0 (X ⟶ Y)
  id X := 𝟙 X
  comp := compLin C
  id_deg _ := rfl
  d_id _ := rfl
  comp_deg {X Y Z j i g f} hg hf := by
    by_cases g0 : g = 0
    · subst g
      rw [map_zero]
      exact Deg.zero _ _
    by_cases f0 : f = 0
    · subst f
      rw [map_zero]
      exact Deg.zero _ _
    rw [hg.unique rfl g0, hf.unique rfl f0]
    rfl
  d_comp {X Y Z j g} f _ := by
    change 0 = compLin C (0 : Ch.pure 0 (Y ⟶ Z)) f +
      sign j • compLin C g (0 : Ch.pure 0 (X ⟶ Y))
    simp
  id_comp f := Category.comp_id (obj := C) f
  comp_id f := Category.id_comp (obj := C) f
  assoc h g f := (Category.assoc (obj := C) f g h).symm

namespace lin

def obj (X : C) : (lin C).Obj := X

def hom {X Y : C} : (X ⟶ Y) ≃ₗ[ℚ] (lin C).hom (obj C X) (obj C Y) :=
  LinearEquiv.refl ℚ _

theorem deg {X Y} (f : (lin C).hom X Y) : Deg 0 f := rfl

theorem d {X Y} (f : (lin C).hom X Y) : ((lin C).hom X Y).d f = 0 := rfl

def z {X Y : C} (f : X ⟶ Y) : (lin C).Z (obj C X) (obj C Y) :=
  ⟨f,rfl,rfl⟩

/-- Identify the homotopy category of `lin C` with `C`. -/
def ι : C ⥤ (lin C).Obj where
  obj := obj C
  map f := (lin C).π (z C f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (ι C).Additive where
  map_add {_ _ f g} := map_add (lin C).π (z C f) (z C g)

instance : (ι C).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    obtain ⟨t, _, e⟩ := (lin C).π_eq_iff (f := z C f) (g := z C g) |>.mp h
    rw [d] at e
    exact sub_eq_zero.mp e.symm⟩
  full := ⟨fun f => by
    obtain ⟨f,rfl⟩ := (lin C).π_surjective f
    exact ⟨f.1,rfl⟩⟩
  essSurj := ⟨fun X => ⟨X, ⟨.refl _⟩⟩⟩

variable {C}
variable {D : Type v} [Category.{0} D] [Preadditive D] [Linear ℚ D]
variable (F : C ⥤ D) [F.Additive]

def map : Strict (lin C) (lin D) where
  obj := F.obj
  map {X Y} :=
    let m : (lin C).hom X Y →ₗ[ℚ] (lin D).hom (F.obj X) (F.obj Y) := F.mapLinearMap ℚ
    { val := m
      deg := by
        intro n x h
        by_cases e : x = 0
        · subst x
          rw [map_zero]
          exact Deg.zero _ _
        · obtain rfl : n = 0 := h.unique (deg _ _) e
          rfl
      d := fun _ => (F.map_zero _ _).symm }
  map_id X := F.map_id X
  map_comp g f := F.map_comp f g

theorem ι_map : ι C ⋙ (map F).h = F ⋙ ι D := rfl

end lin
end OAI.NumberTheory.Langlands.DG
