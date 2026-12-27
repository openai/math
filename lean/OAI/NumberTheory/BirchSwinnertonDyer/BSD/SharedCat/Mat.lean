module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Matrix.Basic

/-!
# Based free modules in matrix notation

`Mat R` is a convenience category with morphisms the ordinary (column convention)
`Matrix`s over a possibly noncommutative ring. Thus these correspond to based free
*right* modules. For a ring homomorphism `φ`, `Mat.prolong φ` is extension of scalars
(it composes strictly). For evaluation on objects with a left action of R see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj.Eval`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A finite basis, as object of the category of matrices over R. -/
structure Mat (R : Type u) where
  /-- Indexing type in universe 0. -/
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]

namespace Mat

attribute [instance] fintype dec

variable {R : Type u}

instance : CoeSort (Mat R) (Type 0) where
  coe := Mat.ι

/-- Basis indexed by an ordinary finite type. -/
abbrev of (ι : Type) [Fintype ι] [DecidableEq ι] : Mat R := ⟨ι⟩

/-- Basis with one element. -/
abbrev unit (R : Type u) : Mat R := .of Unit

instance : Inhabited (Mat R) := ⟨.unit R⟩

/-- Morphisms in the category of matrices over R. -/
structure Hom (X Y : Mat R) where
  /-- The underlying matrix (target rows, source columns). -/
  mat : Matrix Y X R

variable [Ring R] {X Y Z : Mat R}

instance : Category.{u} (Mat R) where
  Hom := Hom
  id _ := ⟨1⟩
  comp f g := ⟨g.mat * f.mat⟩
  id_comp _ := congrArg Hom.mk (Matrix.mul_one _)
  comp_id _ := congrArg Hom.mk (Matrix.one_mul _)
  assoc _ _ _ := congrArg Hom.mk (Matrix.mul_assoc ..).symm

@[simp] theorem id_mat (X : Mat R) : (𝟙 X : X ⟶ X).mat = 1 := rfl

@[simp] theorem comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g :=
  congrArg Hom.mk h

instance : Preadditive (Mat R) where
  homGroup X Y := Equiv.addCommGroup (β := Matrix Y X R) ⟨Hom.mat, Hom.mk, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ _ f f' g := hom_ext (Matrix.mul_add g.mat f.mat f'.mat)
  comp_add _ _ _ f g g' := hom_ext (Matrix.add_mul g.mat g'.mat f.mat)

@[simp] theorem zero_mat : (0 : X ⟶ Y).mat = 0 := rfl

@[simp] theorem add_mat (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

@[simp] theorem neg_mat (f : X ⟶ Y) : (-f).mat = -f.mat := rfl

@[simp] theorem sub_mat (f g : X ⟶ Y) : (f - g).mat = f.mat - g.mat := rfl

/-- Forget bundled wrapper. -/
@[simps]
def homEquiv (X Y : Mat R) : (X ⟶ Y) ≃+ Matrix Y X R where
  toFun := Hom.mat
  invFun := Hom.mk
  map_add' _ _ := rfl

@[simp] theorem sum_mat {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum (homEquiv _ _) _ _

section Prolong
variable {S : Type v} [Ring S] (φ : R →+* S)

/-- Change coefficient ring (strictly functorial).
The basis of `(prolong φ).obj X` is definitionally the same as that of `X`. -/
@[instance_reducible]
def prolong : Mat R ⥤ Mat S where
  obj X := .of X
  map f := ⟨f.mat.map φ⟩
  map_id _ := hom_ext (Matrix.map_one _ φ.map_zero φ.map_one)
  map_comp _ _ := hom_ext Matrix.map_mul

instance : (prolong φ).Additive where
  map_add := fun {_ _} f g => hom_ext (Matrix.map_add _ φ.map_add f.mat g.mat)

@[simp] theorem prolong_map_mat (f : X ⟶ Y) :
    ((prolong φ).map f).mat = f.mat.map φ := rfl

theorem prolong_id : prolong (.id R) = 𝟭 (Mat R) := rfl

theorem prolong_comp {T : Type*} [Ring T] (ψ : S →+* T) :
    prolong (ψ.comp φ) = prolong φ ⋙ prolong ψ := rfl
end Prolong

theorem isZero_of_isEmpty (X : Mat R) [IsEmpty X] : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact isEmptyElim i

theorem isZero_iff [Nontrivial R] : IsZero X ↔ IsEmpty X where
  mp h := ⟨fun i => by
    have := congr(($((IsZero.iff_id_eq_zero X).mp h) : X ⟶ X).mat i i)
    simp at this⟩
  mpr _ := isZero_of_isEmpty _

section Index

/-- Linear map induced by a function between bases. -/
def push (f : X → Y) : X ⟶ Y := ⟨Matrix.of fun i j => if i = f j then 1 else 0⟩

/-- Transpose of the linear map induced by a function between bases. -/
def pull (f : X → Y) : Y ⟶ X := ⟨Matrix.of fun i j => if j = f i then 1 else 0⟩

@[simp] theorem push_mat_apply (f : X → Y) (i j) :
    (push f).mat i j = if i = f j then 1 else 0 := rfl

@[simp] theorem pull_mat_apply (f : X → Y) (i j) :
    (pull f).mat i j = if j = f i then 1 else 0 := rfl

@[simp] theorem mul_push_apply (f : X → Y) {α : Type*} (g : Matrix α Y R) (i j) :
    (g * (push f).mat) i j = g i (f j) := by
  simp [Matrix.mul_apply]

@[simp] theorem pull_mul_apply (f : X → Y) {α : Type*} (g : Matrix Y α R) (i j) :
    ((pull f).mat * g) i j = g (f i) j := by
  simp [Matrix.mul_apply]

@[simp] theorem push_id : push (id : X → X) = 𝟙 X := by
  ext; simp [Matrix.one_apply]

@[simp] theorem pull_id : pull (id : X → X) = 𝟙 X := by
  ext; simp [Matrix.one_apply, eq_comm]

theorem push_comp (f : X → Y) (g : Y → Z) :
    push (g ∘ f) = push f ≫ push g := by
  ext; simp

theorem pull_comp (f : X → Y) (g : Y → Z) :
    pull (g ∘ f) = pull g ≫ pull f := by
  ext; simp

end Index

/-- Permutation isomorphism. -/
@[simps] def iso (e : X ≃ Y) : X ≅ Y where
  hom := push e
  inv := push e.symm
  hom_inv_id := by rw [← push_comp]; simp
  inv_hom_id := by rw [← push_comp]; simp

section Biprod

variable {I : Type} [Fintype I] [DecidableEq I] (F : I → Mat R)

/-- Explicit standard direct sum in the matrix category. -/
abbrev sigma : Mat R := .of (Σ i, F i)

/-- Inclusion to a standard direct sum. -/
def incl (i : I) : F i ⟶ sigma F := push (fun x => ⟨i, x⟩)

/-- Projection from a standard direct sum. -/
def proj (i : I) : sigma F ⟶ F i := pull (fun x => ⟨i, x⟩)

@[reassoc] theorem incl_proj (i j : I) :
    incl F i ≫ proj F j = if h : i = j then eqToHom (congrArg F h) else 0 := by
  split
  · subst j
    ext
    simp only [incl, proj, comp_mat]
    rw [mul_push_apply]
    simp [Matrix.one_apply, eq_comm]
  · rename_i h
    ext
    simp only [incl, proj, comp_mat]
    rw [mul_push_apply]
    simp [h]

theorem sum_proj_incl :
    (∑ i, proj F i ≫ incl F i) = 𝟙 (sigma F) := by
  ext ⟨i, x⟩ y
  simp only [sum_mat, comp_mat, Matrix.sum_apply, id_mat, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [incl, proj, eq_comm]
    · intro y _ hy
      simp [incl, Ne.symm hy]
    · simp
  · intro j _ h
    simp [incl, proj, Matrix.mul_apply, Ne.symm h]
  · simp

/-- Explicit biproduct bicone with vertex indexed by a sigma type. -/
@[simps] def bicone : Bicone F where
  pt := sigma F
  π := proj F
  ι := incl F
  ι_π _ _ := by rw [incl_proj]; split_ifs <;> rfl

/-- The standard bicone in Mat is a bilimit. -/
noncomputable def biconeIsBilimit : (bicone F).IsBilimit :=
  isBilimitOfTotal _ (sum_proj_incl F)

end Biprod

instance : HasFiniteBiproducts (Mat R) where
  out _ := ⟨fun f => hasBiproduct_of_total (bicone f) (sum_proj_incl f)⟩

/-! ## The additive generator -/

/-- Map given by a single scalar. -/
def scalar (r : R) : unit R ⟶ unit R := ⟨Matrix.of fun _ _ => r⟩

@[simp] theorem scalar_mat_apply (r : R) (i j) : (scalar r).mat i j = r := rfl

@[simp] theorem scalar_mul (r s : R) : scalar (r * s) = scalar s ≫ scalar r := by
  ext
  simp [Matrix.mul_apply]

/-- The endomorphism ring of a singleton basis recovers R. -/
def scalarEquiv : R ≃+* End (unit R) where
  toFun a := End.of (scalar a)
  invFun f := f.asHom.mat () ()
  left_inv _ := rfl
  right_inv _ := End.ext (hom_ext (Matrix.ext fun _ _ => rfl))
  map_mul' r s := End.ext (scalar_mul r s)
  map_add' _ _ := rfl

@[simp] theorem scalar_zero : scalar (0 : R) = 0 := rfl

@[simp] theorem scalar_add (r s : R) : scalar (r + s) = scalar r + scalar s := rfl

@[simp] theorem scalar_one : scalar (1 : R) = 𝟙 _ := by
  ext
  simp

/-- The i-th basis vector. -/
def vec (i : X) : unit R ⟶ X := push (fun _ => i)

/-- The i-th coordinate. -/
def coord (i : X) : X ⟶ unit R := pull (fun _ => i)

@[simp] theorem vec_mat_apply (i : X) (j k) :
    (vec i).mat j k = if j = i then 1 else 0 := rfl

@[simp] theorem coord_mat_apply (i : X) (j k) :
    (coord i).mat j k = if k = i then 1 else 0 := rfl

@[reassoc] theorem vec_coord (i j : X) :
    vec i ≫ coord j = if i = j then 𝟙 (unit R) else 0 := by
  ext
  simp only [coord, vec, comp_mat]
  rw [mul_push_apply]
  split <;> simp_all

theorem sum_coord_vec :
    ∑ i : X, coord i ≫ vec i = 𝟙 X := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

/-- Coefficients of a map in the standard bases. -/
theorem entry (f : X ⟶ Y) (i j) :
    vec j ≫ f ≫ coord i = scalar (f.mat i j) := by
  ext
  simp only [vec, coord, comp_mat]
  rw [mul_push_apply, pull_mul_apply]
  rfl

/-- A basis decomposition of an arbitrary map. -/
theorem expand (f : X ⟶ Y) :
    f = ∑ i : Y, ∑ j : X, coord j ≫ scalar (f.mat i j) ≫ vec i := by
  calc
    _ = (∑ j : X, coord j ≫ vec j) ≫ f ≫ (∑ i : Y, coord i ≫ vec i) := by
      simp [sum_coord_vec]
    _ = _ := by simp_rw [← entry, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]

end Mat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
