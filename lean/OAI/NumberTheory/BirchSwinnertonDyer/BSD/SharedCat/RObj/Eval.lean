module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj

/-!
# Evaluation of matrices

Given an object X with an R-action in a preadditive category with finite biproducts,
one can realize all matrices over R between finite powers of X.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C]
variable [HasFiniteBiproducts C]

variable (A : RObj R C)

/-- Additive realization into C sending `Mat.unit R` to the acting object (up to
the canonical isomorphism on a one-term biproduct). -/
@[instance_reducible]
def eval : Mat R ⥤ C where
  obj M := ⨁ (fun _ : M => A.X)
  map f := biproduct.matrix fun j i => A.act (f.mat i j)
  map_id M := by
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext'
    intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [Matrix.one_apply, h, Ne.symm h]
  map_comp f g := by
    apply biproduct.hom_ext
    intro i
    rw [biproduct.matrix_π, Category.assoc, biproduct.matrix_π, biproduct.matrix_desc]
    simp [Matrix.mul_apply]

variable {M N : Mat R}

theorem eval_map (f : M ⟶ N) :
    A.eval.map f = biproduct.matrix (f := fun _ : M => A.X) (g := fun _ : N => A.X)
      (fun j i => A.act (f.mat i j)) := rfl

instance : A.eval.Additive where
  map_add := by
    intros
    dsimp [eval]
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext'
    intro j
    simp

/-- Injection into a finite power. -/
def ι (M : Mat R) (i : M) : A.X ⟶ A.eval.obj M := biproduct.ι (fun _ => A.X) i

/-- Projection from a finite power. -/
def π (M : Mat R) (i : M) : A.eval.obj M ⟶ A.X := biproduct.π _ i

@[reassoc (attr := simp)] theorem ι_π (M : Mat R) (i j : M) :
    A.ι M i ≫ A.π M j = if i = j then 𝟙 _ else 0 := by
  dsimp [eval, ι, π]
  by_cases h : i = j
  · subst j; simp
  · simp [h]

@[simp] theorem sum_π_ι (M : Mat R) :
    ∑ i, A.π M i ≫ A.ι M i = 𝟙 _ := biproduct.total

theorem π_hom_ext {T : C} {f g : T ⟶ A.eval.obj M}
    (h : ∀ i, f ≫ A.π M i = g ≫ A.π M i) : f = g :=
  biproduct.hom_ext f g h

theorem ι_hom_ext {T : C} {f g : A.eval.obj M ⟶ T}
    (h : ∀ i, A.ι M i ≫ f = A.ι M i ≫ g) : f = g :=
  biproduct.hom_ext' f g h

@[reassoc (attr := simp)] theorem eval_entry (f : M ⟶ N) (i j) :
    A.ι M j ≫ A.eval.map f ≫ A.π N i = A.act (f.mat i j) := by
  simp [ι, π, eval]

theorem eval_row (f : M ⟶ N) (i) :
    A.eval.map f ≫ A.π N i = ∑ j, A.π M j ≫ A.act (f.mat i j) := by
  calc
    _ = (∑ j, A.π M j ≫ A.ι M j) ≫ A.eval.map f ≫ A.π N i := by simp
    _ = _ := by rw [Preadditive.sum_comp]; simp

theorem eval_col (f : M ⟶ N) (j) :
    A.ι M j ≫ A.eval.map f = ∑ i, A.act (f.mat i j) ≫ A.ι N i := by
  calc
    _ = (A.ι M j ≫ A.eval.map f) ≫ ∑ i, A.π N i ≫ A.ι N i := by simp
    _ = _ := by rw [Preadditive.comp_sum]; simp

/-- Identification on the generator. -/
def evalUnit : A.eval.obj (Mat.unit R) ≅ A.X where
  hom := A.π _ ()
  inv := A.ι _ ()
  hom_inv_id := by simpa only [Fintype.sum_unique] using A.sum_π_ι (Mat.unit R)
  inv_hom_id := by simp

@[reassoc (attr := simp)] theorem eval_vec (j : M) :
    A.evalUnit.inv ≫ A.eval.map (Mat.vec j) = A.ι M j := by
  apply A.π_hom_ext
  intro i
  by_cases h : i = j
  · subst j; simp [evalUnit]
  · simp [evalUnit, h, Ne.symm h]

@[reassoc (attr := simp)] theorem eval_coord (j : M) :
    A.eval.map (Mat.coord j) ≫ A.evalUnit.hom = A.π M j := by
  apply A.ι_hom_ext
  intro i
  by_cases h : i = j
  · subst j; simp [evalUnit]
  · simp [evalUnit, h]

theorem eval_scalar (r : R) :
    A.evalUnit.inv ≫ A.eval.map (Mat.scalar r) ≫ A.evalUnit.hom = A.act r := by
  simp [evalUnit]

variable {A} {B D : RObj R C}

/-- Map evaluations along an equivariant morphism. -/
def evalMap (f : A ⟶ B) : A.eval ⟶ B.eval where
  app M := biproduct.map fun _ : M => f.hom
  naturality M N g := by
    dsimp [eval]
    rw [biproduct.matrix_map, biproduct.map_matrix]
    simp_rw [Hom.comm]

@[reassoc (attr := simp)] theorem evalMap_app_π (f : A ⟶ B) (M : Mat R) (i) :
    (evalMap f).app M ≫ B.π M i = A.π M i ≫ f.hom :=
  biproduct.map_π (fun _ : M => f.hom) i

@[reassoc (attr := simp)] theorem ι_evalMap_app (f : A ⟶ B) (M : Mat R) (i) :
    A.ι M i ≫ (evalMap f).app M = f.hom ≫ B.ι M i :=
  biproduct.ι_map (fun _ : M => f.hom) i

@[simp] theorem evalMap_id (A : RObj R C) : evalMap (𝟙 A) = 𝟙 A.eval := by
  ext M
  apply π_hom_ext
  simp

@[simp] theorem evalMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    evalMap (f ≫ g) = evalMap f ≫ evalMap g := by
  ext M
  apply π_hom_ext
  simp

/-- Evaluation bifunctor. -/
@[instance_reducible, simps]
def evaluation : RObj R C ⥤ Mat R ⥤ C where
  obj := eval
  map := evalMap

variable {S : Type*} [Ring S]

theorem eval_res (A : RObj S C) (φ : R →+* S) :
    (A.res φ).eval = Mat.prolong φ ⋙ A.eval := rfl

theorem evalMap_restrict {A B : RObj S C} (φ : R →+* S) (f : A ⟶ B) :
    evalMap ((restrict φ).map f) = Functor.whiskerLeft (Mat.prolong φ) (evalMap f) := rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj
