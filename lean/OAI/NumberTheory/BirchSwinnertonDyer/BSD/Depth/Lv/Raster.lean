module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Local


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth.Lv

/-- Local series category. -/
structure LSeries (C : Type*) (r : ℝ) where
  of ::
  base : C

/-- Precision-dependent local series category. -/
structure Raster (C : Type*) (r : ℝ) where
  of ::
  base : C

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {r : ℝ}

namespace LSeries

structure Hom (X Y : LSeries C r) where
  series : Series X.base Y.base
  isLocal : IsLocal r series

variable {X Y Z : LSeries C r}

theorem Hom.ext {f g : Hom X Y} (h : f.series = g.series) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (LSeries C r) where
  Hom := Hom
  id _ := ⟨_,.id⟩
  comp f g := ⟨_,f.isLocal.comp g.isLocal⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[ext] theorem ext {f g : X ⟶ Y} (h : f.series = g.series) : f = g := Hom.ext h

instance : Preadditive (LSeries C r) where
  homGroup A B :=
    letI : Add (A ⟶ B) := ⟨fun f g => ⟨_,f.isLocal.add g.isLocal⟩⟩
    letI : Zero (A ⟶ B) := ⟨⟨_,.zero⟩⟩
    letI : Neg (A ⟶ B) := ⟨fun f => ⟨_,f.isLocal.neg⟩⟩
    {
      sub f g := ⟨_,f.isLocal.sub g.isLocal⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc _ _ _ := ext (add_assoc ..)
      zero_add _ := ext (zero_add _)
      add_zero _ := ext (add_zero _)
      add_comm _ _ := ext (add_comm ..)
      neg_add_cancel _ := ext (neg_add_cancel _)
      sub_eq_add_neg _ _ := ext (sub_eq_add_neg ..)}
  add_comp _ _ _ _ _ _ := ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (Preadditive.comp_add ..)

@[simp] theorem zero_series : (0 : X ⟶ Y).series = 0 := rfl
@[simp] theorem add_series (f g : X ⟶ Y) : (f + g).series = f.series + g.series := rfl
@[simp] theorem neg_series (f : X ⟶ Y) : (-f).series = -f.series := rfl
@[simp] theorem sub_series (f g : X ⟶ Y) : (f - g).series = f.series - g.series := rfl
@[simp] theorem id_series : Hom.series (𝟙 X) = 𝟙 (Formal.of X.base) := rfl
@[simp] theorem comp_series (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).series = f.series ≫ g.series := rfl

def const {A B : C} {f : A ⟶ B} (hf : Tame f) : of (r := r) A ⟶ of B :=
  ⟨_,.const hf⟩

@[simp] theorem const_series {A B : C} {f : A ⟶ B} (hf : Tame f) :
    (const (r := r) hf).series = Formal.const f := rfl

variable (C r) in
@[instance_reducible] def formal : LSeries C r ⥤ Formal C where
  obj X := Formal.of X.base
  map := Hom.series
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (formal C r).Additive where
  map_add := rfl

instance : (formal C r).Faithful where
  map_injective h := ext h

end LSeries

namespace Raster

structure Hom (X Y : Raster C r) where
  series : ℕ → Series X.base Y.base
  weight : LWeight r (fun N : ℕ => ell N) (fun _ => 0) series

variable {X Y Z : Raster C r}

theorem Hom.ext {f g : Hom X Y} (h : ∀ N, f.series N = g.series N) : f = g := by
  cases f; cases g; cases funext h; rfl

instance : Category (Raster C r) where
  Hom := Hom
  id _ := ⟨_,WSys.Law.id⟩
  comp f g := ⟨_,(f.weight.comp g.weight).of_le (fun _ => (zero_add _).le)⟩
  id_comp _ := Hom.ext fun _ => Category.id_comp _
  comp_id _ := Hom.ext fun _ => Category.comp_id _
  assoc _ _ _ := Hom.ext fun _ => Category.assoc ..

@[ext] theorem ext {f g : X ⟶ Y} (h : ∀ N, f.series N = g.series N) : f = g := Hom.ext h

instance : Preadditive (Raster C r) where
  homGroup A B :=
    letI : Add (A ⟶ B) := ⟨fun f g => ⟨_,f.weight.add g.weight⟩⟩
    letI : Zero (A ⟶ B) := ⟨⟨_,WSys.Law.zero⟩⟩
    letI : Neg (A ⟶ B) := ⟨fun f => ⟨_,f.weight.neg⟩⟩
    {
      sub f g := ⟨_,f.weight.sub g.weight⟩
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc _ _ _ := ext fun _ => (add_assoc ..)
      zero_add _ := ext fun _ => (zero_add _)
      add_zero _ := ext fun _ => (add_zero _)
      add_comm _ _ := ext fun _ => (add_comm ..)
      neg_add_cancel _ := ext fun _ => (neg_add_cancel _)
      sub_eq_add_neg _ _ := ext fun _ => (sub_eq_add_neg ..)}
  add_comp _ _ _ _ _ _ := ext fun _ => (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext fun _ => (Preadditive.comp_add ..)

@[simp] theorem zero_series : (0 : X ⟶ Y).series = 0 := rfl
@[simp] theorem add_series (f g : X ⟶ Y) : (f + g).series = f.series + g.series := rfl
@[simp] theorem neg_series (f : X ⟶ Y) : (-f).series = -f.series := rfl
@[simp] theorem sub_series (f g : X ⟶ Y) : (f - g).series = f.series - g.series := rfl
@[simp] theorem id_series (N) : Hom.series (𝟙 X) N = 𝟙 (Formal.of X.base) := rfl
@[simp] theorem comp_series (f : X ⟶ Y) (g : Y ⟶ Z) (N) :
    (f ≫ g).series N = f.series N ≫ g.series N := rfl

def tiny (f : X ⟶ Y) : Prop :=
  LWeight r (fun N : ℕ => ell N) (fun N => -(N:ℝ)) f.series

end Raster

variable (C r) in
/-- Constant in precision. -/
@[instance_reducible]
def lock : LSeries C r ⥤ Raster C r where
  obj X := ⟨X.base⟩
  map f := ⟨_,f.isLocal.lweight _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (lock C r).Additive where
  map_add := rfl

@[simp] theorem lock_series {X Y : LSeries C r} (f : X ⟶ Y) (N) :
    ((lock C r).map f).series N = f.series := rfl

/-- The realization extends additively to precision-dependent series, killing
tiny precision families. -/
def Reach {D : Type*} [Category* D] [Preadditive D] (F : LSeries C r ⥤ D) : Prop :=
  ∃ (G : Raster C r ⥤ D) (_ : G.Additive),
    (∀ ⦃X Y⦄ (f : X ⟶ Y), Raster.tiny f → G.map f = 0) ∧ F = lock C r ⋙ G

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
