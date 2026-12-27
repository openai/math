module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic

/-!
# Grading: homogeneous category and tensor product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits
open scoped NNReal

universe u v w

variable {I : Type w}

open MonoidalCategory

/-- A homogeneous object. Unlike a general graded object, its degree is
specified (even for zero). -/
structure Spot (I : Type w) (C : Type u) where
  grade : I
  obj : C

namespace Spot

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : Spot I C}

structure Hom (X Y : Spot I C) where
  base : X.obj ⟶ Y.obj
  off : X.grade ≠ Y.grade → base = 0

lemma hom_ext {f g : Hom X Y} (h : f.base = g.base) : f = g := by
  cases f
  cases g
  congr

instance : Category.{v} (Spot I C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.base ≫ g.base, fun h => by
    by_cases k : X.grade = Y.grade
    · rw [g.off (fun e => h (k.trans e)), comp_zero]
    · rw [f.off k, zero_comp]⟩
  id_comp _ := hom_ext (Category.id_comp _)
  comp_id _ := hom_ext (Category.comp_id _)
  assoc _ _ _ := hom_ext (Category.assoc ..)

def subgroup (X Y : Spot I C) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {f | X.grade ≠ Y.grade → f = 0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  neg_mem' hx h := by rw [hx h, neg_zero]

def homEquiv : (X ⟶ Y) ≃ subgroup X Y where
  toFun f := ⟨f.base, f.off⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (Spot I C) where
  homGroup _ _ := homEquiv.addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.base g.base h.base)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.base g.base h.base)

lemma off (f : X ⟶ Y) (h : X.grade ≠ Y.grade) : f = 0 := hom_ext (f.off h)

def ofEq (h : X.grade = Y.grade) (f : X.obj ⟶ Y.obj) : X ⟶ Y := ⟨f, fun k => (k h).elim⟩

def iso (h : X.grade = Y.grade) (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := ofEq h e.hom
  inv := ofEq h.symm e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

variable (C) in
/-- Place at one degree. -/
def atGrade (i : I) : C ⥤ Spot I C where
  obj x := ⟨i, x⟩
  map f := ofEq rfl f
  map_id _ := rfl
  map_comp _ _ := rfl

variable [AddCommMonoid I] [MonoidalCategory C] [MonoidalPreadditive C]

open MonoidalPreadditive

abbrev mul (X Y : Spot I C) : Spot I C := ⟨X.grade + Y.grade, X.obj ⊗ Y.obj⟩

def tensor {X' Y' : Spot I C} (f : X ⟶ X') (g : Y ⟶ Y') : mul X Y ⟶ mul X' Y' where
  base := f.base ⊗ₘ g.base
  off h := by
    by_cases k : X.grade = X'.grade
    · rw [g.off (fun e => h (_root_.congrArg₂ (· + ·) k e)), tensor_zero]
    · rw [f.off k, zero_tensor]

instance : MonoidalCategory (Spot I C) where
  tensorObj := mul
  tensorUnit := ⟨0, 𝟙_ C⟩
  tensorHom := tensor
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.base, fun h => by
    rw [f.off (fun e => h (congrArg (X.grade + ·) e)), whiskerLeft_zero]⟩
  whiskerRight f X := ⟨f.base ▷ X.obj, fun h => by
    rw [f.off (fun e => h (congrArg (· + X.grade) e)), zero_whiskerRight]⟩
  associator X Y Z := iso (add_assoc ..) (α_ X.obj Y.obj Z.obj)
  leftUnitor X := iso (zero_add _) (λ_ X.obj)
  rightUnitor X := iso (add_zero _) (ρ_ X.obj)
  tensorHom_def f g := hom_ext (tensorHom_def f.base g.base)
  id_tensorHom_id X Y := hom_ext (id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f g f' g' :=
    hom_ext (tensorHom_comp_tensorHom f.base g.base f'.base g'.base)
  whiskerLeft_id X Y := hom_ext (whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := hom_ext (id_whiskerRight X.obj Y.obj)
  associator_naturality f g h := hom_ext (associator_naturality f.base g.base h.base)
  leftUnitor_naturality f := hom_ext (leftUnitor_naturality f.base)
  rightUnitor_naturality f := hom_ext (rightUnitor_naturality f.base)
  pentagon X Y Z W := hom_ext (pentagon X.obj Y.obj Z.obj W.obj)
  triangle X Y := hom_ext (triangle X.obj Y.obj)

instance : MonoidalPreadditive (Spot I C) where
  whiskerLeft_zero {X Y Z} := hom_ext (whiskerLeft_zero (X := X.obj) (Y := Y.obj) (Z := Z.obj))
  zero_whiskerRight {X Y Z} :=
    hom_ext (zero_whiskerRight (X := X.obj) (Y := Y.obj) (Z := Z.obj))
  whiskerLeft_add {X} _ _ f g := hom_ext (whiskerLeft_add (X := X.obj) f.base g.base)
  add_whiskerRight {X} _ _ f g := hom_ext (add_whiskerRight (X := X.obj) f.base g.base)

open BraidedCategory

instance [BraidedCategory C] : BraidedCategory (Spot I C) where
  braiding X Y := iso (add_comm ..) (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f := hom_ext (braiding_naturality_right X.obj f.base)
  braiding_naturality_left f X := hom_ext (braiding_naturality_left f.base X.obj)
  hexagon_forward X Y Z := hom_ext (hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := hom_ext (hexagon_reverse X.obj Y.obj Z.obj)

instance [SymmetricCategory C] : SymmetricCategory (Spot I C) where
  symmetry X Y := hom_ext (SymmetricCategory.symmetry X.obj Y.obj)

def core : (atGrade C (0 : I)).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := iso (add_zero _) (Iso.refl _)
  μIso_hom_natural_left f X := hom_ext ((Category.comp_id _).trans (Category.id_comp (f ▷ X)).symm)
  μIso_hom_natural_right X f := hom_ext ((Category.comp_id _).trans (Category.id_comp (X ◁ f)).symm)
  associativity X Y Z := hom_ext (by
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
    simp)
  left_unitality X := hom_ext (by
    change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
    simp)
  right_unitality X := hom_ext (by
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp)

instance : (atGrade C (0 : I)).Monoidal := core.toMonoidal

instance [BraidedCategory C] : (atGrade C (0 : I)).Braided where
  braided X Y := hom_ext ((Category.id_comp (β_ X Y).hom).trans (Category.comp_id _).symm)

end Spot

namespace Pieces

open Spot

variable [AddCommMonoid I] (w : Multiplicative I →* ℝ≥0ˣ) (C : Type u)
variable [Category.{v} C] [Abelian C]

def place (X : Spot I C) : Pieces w C :=
  (single w C X.grade).obj X.obj

variable {C} {X Y Z : Spot I C}

lemma inGrade (X : Spot I C) : Slices.InGrade X.grade (place w C X) :=
  Slices.inGrade_single ..

lemma off_place (h : X.grade ≠ Y.grade) (f : place w C X ⟶ place w C Y) : f = 0 :=
  (inGrade ..).zero (inGrade ..) h _

def placeMap (f : X ⟶ Y) : place w C X ⟶ place w C Y := by
  classical
  rcases X with ⟨i,x⟩
  rcases Y with ⟨j,y⟩
  by_cases h : i = j
  · subst j
    exact (single w C i).map f.base
  · exact 0

lemma placeMap_eq {i : I} {x y : C} (f : (⟨i,x⟩ : Spot I C) ⟶ ⟨i,y⟩) :
    placeMap w f = (single w C i).map f.base := by simp [placeMap]

variable (C)

def inclusion : Spot I C ⥤ Pieces w C where
  obj := place w C
  map := placeMap w
  map_id X := by
    rcases X with ⟨i,x⟩
    rw [placeMap_eq]
    exact (single w C i).map_id _
  map_comp {X Y Z} f g := by
    rcases X with ⟨i,x⟩
    rcases Y with ⟨j,y⟩
    rcases Z with ⟨k,z⟩
    obtain rfl | h := eq_or_ne i k
    · obtain rfl | h := eq_or_ne i j
      · rw [placeMap_eq, placeMap_eq, placeMap_eq]
        exact (single w C i).map_comp f.base g.base
      · rw [off_place (f := placeMap w f) (h := h), zero_comp, Spot.off f h, zero_comp,
          placeMap_eq]
        exact (single w C i).map_zero _ _
    · exact (off_place w h _).trans (off_place w h _).symm

lemma inclusion_single (i : I) :
    atGrade C i ⋙ inclusion w C = single w C i :=
  CategoryTheory.Functor.ext (by intro; rfl) (fun _ _ f => by
    change placeMap w ((atGrade C i).map f) = 𝟙 _ ≫ _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    exact placeMap_eq ..)

instance : (inclusion w C).Additive where
  map_add := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f g
    change placeMap w (f + g) = placeMap w f + placeMap w g
    obtain rfl | h := eq_or_ne i j
    · rw [placeMap_eq, placeMap_eq, placeMap_eq]
      exact (single w C i).map_add
    · exact (off_place w h _).trans (off_place w h _).symm

instance : (inclusion w C).Faithful where
  map_injective := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f g h
    obtain rfl | e := eq_or_ne i j
    · change placeMap w f = placeMap w g at h
      rw [placeMap_eq, placeMap_eq] at h
      exact Spot.hom_ext ((single w C i).map_injective h)
    · rw [Spot.off f e, Spot.off g e]

instance : (inclusion w C).Full where
  map_surjective := by
    rintro ⟨i,x⟩ ⟨j,y⟩ f
    obtain rfl | h := eq_or_ne i j
    · refine ⟨Spot.ofEq rfl ((single w C i).preimage f), ?_⟩
      exact (placeMap_eq ..).trans ((single w C i).map_preimage f)
    · exact ⟨0, ((inclusion w C).map_zero _ _).trans (off_place w h f).symm⟩

lemma generates : AdditiveClosure.Generates (inclusion w C) := by
  intro P base add X
  exact Slices.induction (fun i Y h => base (A := ⟨i, Y.pieces i⟩) h.fromSingle)
    (fun s _ => add s) X

variable [MonoidalCategory C] [MonoidalPreadditive C]

section
variable [BraidedCategory C]

/-- Convolution product. It is characterized by additivity and the monoidal
inclusion of homogeneous objects; see `singleTensor`. No signs in braiding. -/
def extension : AdditiveClosure.Extension (inclusion w C) :=
  (generates w C).extend.some

instance : MonoidalCategory (Pieces w C) := (extension w C).mon

instance : BraidedCategory (Pieces w C) := (extension w C).braid

instance : MonoidalPreadditive (Pieces w C) := (extension w C).preadd

instance : (inclusion w C).Braided := (extension w C).braided

open Functor.Monoidal Functor.LaxMonoidal

instance : (single w C 0).Braided :=
  (inclusion_single w C 0) ▸ (inferInstance : (atGrade C 0 ⋙ inclusion w C).Braided)

lemma embed_compat : NatTrans.IsMonoidal (eqToHom (inclusion_single w C 0)) := by
  suffices ∀ (F G : C ⥤ Pieces w C) [b : F.Braided] (e : F = G),
      letI : G.Braided := e ▸ b
      NatTrans.IsMonoidal (eqToHom e) from this _ _ (inclusion_single w C 0)
  rintro F _ _ rfl
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))

/-- Tensor of homogeneous objects, from monoidality of `inclusion`. -/
def singleTensor (i j : I) (x y : C) :
    (single w C i).obj x ⊗ (single w C j).obj y ≅
    (single w C (i+j)).obj (x ⊗ y) :=
  μIso (inclusion w C) ⟨i,x⟩ ⟨j,y⟩

@[reassoc] lemma singleTensor_naturality (i j : I) {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') :
    ((single w C i).map f ⊗ₘ (single w C j).map g) ≫ (singleTensor w C i j x' y').hom =
      (singleTensor w C i j x y).hom ≫ (single w C (i+j)).map (f ⊗ₘ g) := by
  have h := μ_natural (inclusion w C) ((atGrade C i).map f) ((atGrade C j).map g)
  change (placeMap w ((atGrade C i).map f) ⊗ₘ placeMap w ((atGrade C j).map g)) ≫ _ =
    _ ≫ placeMap w (((atGrade C i).map f) ⊗ₘ ((atGrade C j).map g)) at h
  erw [placeMap_eq, placeMap_eq, placeMap_eq] at h
  exact h

def tensorLeftSingle (i j : I) (x : C) :
    single w C j ⋙ tensorLeft ((single w C i).obj x) ≅
      tensorLeft x ⋙ single w C (i+j) :=
  NatIso.ofComponents (singleTensor w C i j x) (fun f => by
    have h := singleTensor_naturality w C i j (𝟙 x) f
    rw [(single w C i).map_id, id_tensorHom, id_tensorHom] at h
    exact h)

section Exact
variable [TensorExact C]

lemma tensorLeft_single (i : I) (x : C) :
    PreservesFiniteLimits (tensorLeft ((single w C i).obj x)) ∧
    PreservesFiniteColimits (tensorLeft ((single w C i).obj x)) := by
  refine Slices.exact_of_single _ fun j => ?_
  have := comp_preservesFiniteLimits (tensorLeft x) (single w C (i+j))
  have := comp_preservesFiniteColimits (tensorLeft x) (single w C (i+j))
  exact ⟨preservesFiniteLimits_of_natIso (tensorLeftSingle w C i j x).symm,
    preservesFiniteColimits_of_natIso (tensorLeftSingle w C i j x).symm⟩

open MonoidalPreadditive

lemma tensorLeft_exact (X : Pieces w C) :
    PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X) := by
  refine exact_of_sum (tensorLeft X)
    (fun i => tensorLeft ((single w C i).obj (X.pieces i)))
    (fun i => (tensoringLeft _).map ((Slices.outPart _ _ i).app X))
    (fun i => (tensoringLeft _).map ((Slices.inPart _ _ i).app X))
    (fun i => tensorLeft_single ..)
    (fun Y => ⟨X.support, ?_⟩)
  change _ = 𝟙 ((tensorRight Y).obj X)
  erw [← (tensorRight Y).map_id, ← Slices.total X (Finset.Subset.refl _),
    (tensorRight Y).map_sum]
  exact Finset.sum_congr rfl fun _ _ => ((tensorRight Y).map_comp ..).symm

lemma tensorRight_exact (X : Pieces w C) :
    PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X) := by
  obtain ⟨_,_⟩ := tensorLeft_exact w C X
  let e := BraidedCategory.tensorLeftIsoTensorRight X
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

instance : TensorExact (Pieces w C) where
  leftColim X := (tensorLeft_exact w C X).2
  rightColim X := (tensorRight_exact w C X).2
  flat X := ⟨(tensorLeft_exact w C X).1, (tensorRight_exact w C X).1⟩

end Exact

section
variable [Length C] [Length.Multiplicative C]

open Length.Multiplicative

private lemma frame_len {A : Type*} [Category* A] [Abelian A] [Length A]
    {x y z : A} (s : SumFrame x y z) : len z = len x + len y :=
  (len_iso (s.bin.iso (BinSum.std ..))).trans (len_biprod ..)

instance : Length.Multiplicative (Pieces w C) where
  len_tensor X Y := by
    refine Slices.induction (P := fun X => len (X ⊗ Y) = len X * len Y) (fun i X hx => ?_) ?_ X
    · refine Slices.induction (P := fun Y => len (X ⊗ Y) = len X * len Y) (fun j Y hy => ?_) ?_ Y
      · rw [← len_iso (hx.fromSingle ⊗ᵢ hy.fromSingle),
          len_iso (singleTensor w C i j ..), len_single,
          weight_add, len_tensor, hx.len, hy.len]
        exact mul_mul_mul_comm _ _ _ _
      · intro A B S s _ h k
        exact (frame_len (s.image (tensorLeft X))).trans
          ((congrArg₂ (· + ·) h k).trans (by rw [frame_len s, mul_add]))
    · intro A B S s _ h k
      exact (frame_len (s.image (tensorRight Y))).trans
        ((congrArg₂ (· + ·) h k).trans (by rw [frame_len s, add_mul]))
  len_unit := by rw [len_iso (εIso (embed w C)), embed_lenPres w C _, len_unit]

end
end

instance [SymmetricCategory C] : SymmetricCategory (Pieces w C) where
  symmetry := (extension w C).symmetry SymmetricCategory.symmetry

/-- Grade-shift object. -/
def twist (i : I) : Pieces w C :=
  (single w C i).obj (𝟙_ C)

variable [BraidedCategory C]

def twistIso (i : I) :
    embed w C ⋙ tensorLeft (twist w C i) ≅ single w C i :=
  tensorLeftSingle w C i 0 (𝟙_ C) ≪≫
  (NatIso.ofComponents (fun x => (single w C (i+0)).mapIso (λ_ x)) (fun f => by
    change (single ..).map (𝟙_ C ◁ f) ≫ (single ..).map _ = (single ..).map _ ≫ (single ..).map _
    rw [← (single ..).map_comp, ← (single ..).map_comp, leftUnitor_naturality]) :
      tensorLeft (𝟙_ C) ⋙ single w C (i+0) ≅ single w C (i+0)) ≪≫
  eqToIso (congrArg _ (add_zero i))

variable [Length C] [Length.Multiplicative C]

omit [BraidedCategory C] [MonoidalPreadditive C] in
@[simp] lemma len_twist (i : I) : len (twist w C i) = weight w i := by
  rw [twist, len_single, Length.Multiplicative.len_unit, mul_one]

/-- Universal grading with twists of arbitrary positive length. -/
def allWeights : Multiplicative (Additive ℝ≥0ˣ) →* ℝ≥0ˣ where
  toFun i := i.toAdd.toMul
  map_one' := rfl
  map_mul' _ _ := rfl

def gradeOf {r : ℝ} (hr : 0 < r) : Additive ℝ≥0ˣ :=
  Additive.ofMul (Units.mk0 ⟨r, hr.le⟩ (ne_of_gt (show 0 < r from hr)))

@[simp] lemma weight_gradeOf {r : ℝ} (hr : 0 < r) :
    weight allWeights (gradeOf hr) = r := rfl

omit [BraidedCategory C] [MonoidalPreadditive C] in
lemma exists_len_eq (r : ℝ) (hr : 0 ≤ r) :
    ∃ X : Pieces allWeights C, len X = r := by
  obtain h | h := hr.eq_or_lt
  · subst r
    exact ⟨_, len_eq_zero.mpr (isZero_zero _)⟩
  · exact ⟨twist allWeights C (gradeOf h), by simp⟩

end Pieces

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
