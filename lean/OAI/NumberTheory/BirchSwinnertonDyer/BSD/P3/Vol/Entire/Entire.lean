module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter

/-!
# Category of entire series
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Vol.Entire

variable {C : Type*}

@[simp] lemma base_of (A : C) : (of A).base = A := rfl
@[simp] lemma of_base (X : Entire C) : of X.base = X := rfl

variable [Category C] [Preadditive C] [CostCat C]

structure Hom (X Y : Entire C) where
  series : Series X.base Y.base
  isEntire : IsEntire series

variable {X Y Z : Entire C}

lemma Hom.ext {f g : Hom X Y} (h : f.series = g.series) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (Entire C) where
  Hom := Hom
  id X := ⟨_, IsEntire.id X.base⟩
  comp f g := ⟨_, f.isEntire.comp g.isEntire⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[ext] lemma ext {f g : X ⟶ Y} (h : f.series = g.series) : f = g := Hom.ext h

@[simp] lemma id_series (X : Entire C) :
    Hom.series (𝟙 X) = 𝟙 (Formal.of X.base) := rfl

@[simp] lemma comp_series (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).series = f.series ≫ g.series := rfl

section

local instance : Add (X ⟶ Y) := ⟨fun f g => ⟨_, f.isEntire.add g.isEntire⟩⟩
local instance : Zero (X ⟶ Y) := ⟨⟨_, IsEntire.zero⟩⟩
local instance : Neg (X ⟶ Y) := ⟨fun f => ⟨_, f.isEntire.neg⟩⟩

local instance : AddCommGroup (X ⟶ Y) where
  sub f g := ⟨_, f.isEntire.sub g.isEntire⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc ..)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm ..)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg ..)

instance : Preadditive (Entire C) where
  add_comp _ _ _ _ _ _ := ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (Preadditive.comp_add ..)

end

@[simp] lemma zero_series : (0 : X ⟶ Y).series = 0 := rfl

@[simp] lemma add_series (f g : X ⟶ Y) : (f + g).series = f.series + g.series := rfl

@[simp] lemma sub_series (f g : X ⟶ Y) : (f - g).series = f.series - g.series := rfl

@[simp] lemma neg_series (f : X ⟶ Y) : (-f).series = - f.series := rfl

/-- Forget convergence. -/
@[instance_reducible] def formal (C : Type*) [Category C] [Preadditive C] [CostCat C] :
    Entire C ⥤ Formal C where
  obj X := Formal.of X.base
  map := Hom.series
  map_id := id_series
  map_comp := comp_series

instance : (formal C).Faithful where
  map_injective h := ext h

instance : (formal C).Additive where
  map_add := rfl

@[simp] lemma formal_obj (X : Entire C) : (formal C).obj X = Formal.of X.base := rfl
@[simp] lemma formal_map (f : X ⟶ Y) : (formal C).map f = f.series := rfl

@[simp] lemma sum_series {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).series = ∑ i ∈ s, (f i).series :=
  (formal C).map_sum _ _

section Linear

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

section

local instance : SMul 𝕜 (X ⟶ Y) := ⟨fun a f => ⟨_, f.isEntire.smul a⟩⟩

local instance : Module 𝕜 (X ⟶ Y) :=
  Function.Injective.module _ ((formal C).mapAddHom) (formal C).map_injective (fun _ _ => rfl)

instance : Linear 𝕜 (Entire C) where
  smul_comp _ _ _ _ _ _ := ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := ext (Linear.comp_smul ..)

end

@[simp] lemma smul_series (a : 𝕜) (f : X ⟶ Y) : (a • f).series = a • f.series := rfl

instance : (formal C).Linear 𝕜 where
  map_smul _ _ := rfl

/-- Evaluate at a scalar. -/
@[instance_reducible] def eval (z : 𝕜) : Entire C ⥤ C where
  obj := base
  map f := Formal.eval f.series z
  map_id X := Formal.eval_const (𝟙 X.base) z
  map_comp f g := f.isEntire.eval_comp g.isEntire z

@[simp] lemma eval_obj (z : 𝕜) (X : Entire C) : (eval z).obj X = X.base := rfl

lemma eval_map (z : 𝕜) (f : X ⟶ Y) :
    (eval z).map f = Formal.eval f.series z := rfl

instance (z : 𝕜) : (eval (C := C) z).Additive where
  map_add {_ _ f g} := f.isEntire.eval_add g.isEntire z

instance (z : 𝕜) : (eval (C := C) z).Linear 𝕜 where
  map_smul f a := f.isEntire.eval_smul a z

/-- Pull back by `z + r ζ`. -/
@[instance_reducible] def center (z r : 𝕜) : Entire C ⥤ Entire C where
  obj X := X
  map f := ⟨_, f.isEntire.center z r⟩
  map_id X := ext (Formal.center_const (𝟙 X.base) z r)
  map_comp f g := ext (f.isEntire.center_comp g.isEntire z r)

@[simp] lemma center_obj (z r : 𝕜) (X : Entire C) : (center z r).obj X = X := rfl

@[simp] lemma center_map_series (z r : 𝕜) (f : X ⟶ Y) :
    ((center z r).map f).series = Formal.center f.series z r := rfl

instance (z r : 𝕜) : (center (C := C) z r).Additive where
  map_add {_ _ f g} := ext (f.isEntire.center_add g.isEntire z r)

instance (z r : 𝕜) : (center (C := C) z r).Linear 𝕜 where
  map_smul f a := ext (f.isEntire.center_smul a z r)

lemma center_zero_one (f : X ⟶ Y) : (center (0 : 𝕜) 1).map f = f :=
  ext (Formal.center_zero_one _)

lemma center_center (z r y a : 𝕜) (f : X ⟶ Y) :
    (center y a).map ((center z r).map f) = (center (z + r*y) (r*a)).map f :=
  ext (f.isEntire.center_center z r y a)

lemma eval_center (z r y : 𝕜) (f : X ⟶ Y) :
    (eval y).map ((center z r).map f) = (eval (z + r*y)).map f :=
  f.isEntire.eval_center z r y

end Linear

section Const

variable {A B D : C}

/-- A tame morphism regarded as a constant series. -/
def const {f : A ⟶ B} (hf : Tame f) : of A ⟶ of B :=
  ⟨_, IsEntire.const hf⟩

@[simp] lemma const_series {f : A ⟶ B} (hf : Tame f) :
    (const hf).series = Formal.const f := rfl

@[simp] lemma const_id (A : C) (h : Tame (𝟙 A)) : const h = 𝟙 (of A) := rfl
@[simp] lemma const_zero (h : Tame (0 : A ⟶ B)) : const h = 0 := ext Formal.const_zero

lemma const_comp {f : A ⟶ B} {g : B ⟶ D} (hf : Tame f) (hg : Tame g) :
    const (hf.comp hg) = const hf ≫ const hg :=
  ext (Formal.const_comp ..)

lemma const_add {f g : A ⟶ B} (hf : Tame f) (hg : Tame g) :
    const (hf.add hg) = const hf + const hg :=
  ext (Formal.const_add ..)

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

lemma const_smul {f : A ⟶ B} (hf : Tame f) (a : 𝕜) :
    const (hf.smul a) = a • const hf :=
  ext (Formal.const_smul ..)

@[simp] lemma eval_const (z : 𝕜) {f : A ⟶ B} (hf : Tame f) :
    (eval z).map (const hf) = f :=
  Formal.eval_const ..

@[simp] lemma center_const (z r : 𝕜) {f : A ⟶ B} (hf : Tame f) :
    (center z r).map (const hf) = const hf :=
  ext (Formal.center_const ..)

end Const

end BSD.P3.Vol.Entire

end
end OAI.NumberTheory.BirchSwinnertonDyer
