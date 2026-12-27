module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-! Coordinate and block notation on free shapes. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.FMat

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C : Control R}
variable {X Y Z : FMat C}

def select (X Y : FMat C) (f : ∀ i, X.n i → Y.n i) : Y ⟶ X :=
  ⟨_, C.good_select X.size Y.size f⟩

def insert (X Y : FMat C) (f : ∀ i, X.n i → Y.n i) : X ⟶ Y :=
  ⟨_, C.good_insert X.size Y.size f⟩

theorem comp_select (a : Z ⟶ Y) (f : ∀ i, X.n i → Y.n i) (i x y) :
    (a ≫ select X Y f).mat i x y = a.mat i (f i x) y :=
  MF.select_mul_apply ..

theorem insert_comp (f : ∀ i, X.n i → Y.n i) (a : Y ⟶ Z) (i x y) :
    (insert X Y f ≫ a).mat i x y = a.mat i x (f i y) :=
  MF.mul_insert_apply ..

@[reassoc] theorem insert_select {f : ∀ i, X.n i → Y.n i} (hf : ∀ i, Function.Injective (f i)) :
    insert X Y f ≫ select X Y f = 𝟙 _ :=
  Hom.ext (MF.select_insert_inj f hf)

variable (X Y)

abbrev plus : FMat C := ⟨X.n + Y.n, C.size_add X.size Y.size⟩

def inl : X ⟶ plus X Y := insert _ _ (fun _ => Sum.inl)
def inr : Y ⟶ plus X Y := insert _ _ (fun _ => Sum.inr)
def fst : plus X Y ⟶ X := select _ _ (fun _ => Sum.inl)
def snd : plus X Y ⟶ Y := select _ _ (fun _ => Sum.inr)

@[reassoc (attr := simp)] theorem inl_fst : inl X Y ≫ fst X Y = 𝟙 _ :=
  insert_select (fun _ => Sum.inl_injective)
@[reassoc (attr := simp)] theorem inr_snd : inr X Y ≫ snd X Y = 𝟙 _ :=
  insert_select (fun _ => Sum.inr_injective)
@[reassoc (attr := simp)] theorem inl_snd : inl X Y ≫ snd X Y = 0 := by
  ext i x y
  rw [inl, insert_comp]
  simp [snd, select]
@[reassoc (attr := simp)] theorem inr_fst : inr X Y ≫ fst X Y = 0 := by
  ext i x y
  rw [inr, insert_comp]
  simp [fst, select]

variable {X Y}

theorem plus_ext' {f g : plus X Y ⟶ Z}
    (hl : inl X Y ≫ f = inl X Y ≫ g) (hr : inr X Y ≫ f = inr X Y ≫ g) : f = g := by
  ext i x (y|y)
  · simpa only [inl,insert_comp] using congrArg (fun a => Hom.mat a i x y) hl
  · simpa only [inr,insert_comp] using congrArg (fun a => Hom.mat a i x y) hr

theorem total (X Y : FMat C) : fst X Y ≫ inl X Y + snd X Y ≫ inr X Y = 𝟙 _ :=
  plus_ext' (by simp) (by simp)

theorem plus_ext {f g : Z ⟶ plus X Y}
    (hl : f ≫ fst X Y = g ≫ fst X Y) (hr : f ≫ snd X Y = g ≫ snd X Y) : f = g := by
  ext i (x|x) y
  · simpa only [fst,comp_select] using congrArg (fun a => Hom.mat a i x y) hl
  · simpa only [snd,comp_select] using congrArg (fun a => Hom.mat a i x y) hr

def lift (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ plus X Y :=
  f ≫ inl _ _ + g ≫ inr _ _

def desc (f : X ⟶ Z) (g : Y ⟶ Z) : plus X Y ⟶ Z :=
  fst _ _ ≫ f + snd _ _ ≫ g

@[reassoc (attr := simp)] theorem lift_fst (f : Z ⟶ X) (g : Z ⟶ Y) :
    lift f g ≫ fst _ _ = f := by simp [lift]
@[reassoc (attr := simp)] theorem lift_snd (f : Z ⟶ X) (g : Z ⟶ Y) :
    lift f g ≫ snd _ _ = g := by simp [lift]
@[reassoc (attr := simp)] theorem inl_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    inl _ _ ≫ desc f g = f := by simp [desc]
@[reassoc (attr := simp)] theorem inr_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    inr _ _ ≫ desc f g = g := by simp [desc]

@[simp] theorem lift_mat_inl (f : Z ⟶ X) (g : Z ⟶ Y) (i x y) :
    (lift f g).mat i (.inl x) y = f.mat i x y := by
  conv_rhs => rw [← lift_fst f g, fst, comp_select]

@[simp] theorem lift_mat_inr (f : Z ⟶ X) (g : Z ⟶ Y) (i x y) :
    (lift f g).mat i (.inr x) y = g.mat i x y := by
  conv_rhs => rw [← lift_snd f g, snd, comp_select]

@[simp] theorem desc_mat_inl (f : X ⟶ Z) (g : Y ⟶ Z) (i x y) :
    (desc f g).mat i x (.inl y) = f.mat i x y := by
  conv_rhs => rw [← inl_desc f g, inl, insert_comp]

@[simp] theorem desc_mat_inr (f : X ⟶ Z) (g : Y ⟶ Z) (i x y) :
    (desc f g).mat i x (.inr y) = g.mat i x y := by
  conv_rhs => rw [← inr_desc f g, inr, insert_comp]

variable (B : Bimod (FMat C))

def descEdge (a : B.Hom X Z) (b : B.Hom Y Z) : B.Hom (plus X Y) Z :=
  B.pre (fst X Y) a + B.pre (snd X Y) b

theorem inl_descEdge (a : B.Hom X Z) (b : B.Hom Y Z) :
    B.pre (inl X Y) (descEdge B a b) = a := by simp [descEdge, ← B.comp_pre]
theorem inr_descEdge (a : B.Hom X Z) (b : B.Hom Y Z) :
    B.pre (inr X Y) (descEdge B a b) = b := by simp [descEdge, ← B.comp_pre]

theorem descEdge_eta (a : B.Hom (plus X Y) Z) :
    descEdge B (B.pre (inl X Y) a) (B.pre (inr X Y) a) = a := by
  rw [descEdge, ← B.comp_pre, ← B.comp_pre, ← B.add_pre, total, B.id_pre]

theorem plus_edge_ext' {a b : B.Hom (plus X Y) Z}
    (hl : B.pre (inl X Y) a = B.pre (inl X Y) b)
    (hr : B.pre (inr X Y) a = B.pre (inr X Y) b) : a = b := by
  rw [← descEdge_eta B a, hl, hr, descEdge_eta]

end BSD.Log.FMat

end OAI.NumberTheory.BirchSwinnertonDyer
