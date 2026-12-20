module
public import OAI.NumberTheory.BSD.AG.Rel.Shape

/-!
# Algebra of linear maps between auxiliary powers

`Map.Additive` for preservation of the group law as a map, tested by
precomposing. Matrix calculus for row, ray (through zero), col (through
an offset), lin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom.Map

open scoped Matrix
variable {X Y Z : Shape}

theorem const_injective (X Y : Shape) :
    Function.Injective (const : Y.K → Map X Y) := by
  intro x y e
  simpa using congrArg (fun g => g.app 0) e

/-- Additive map. -/
structure Additive (f : Map X Y) : Prop where
  comp_add {W : Shape} (g h : Map W X) :
    f.comp (g+h) = f.comp g + f.comp h

namespace Additive

variable {f : Map X Y}

theorem comp_zero (hf : Additive f) : f.comp (0 : Map Z X) = 0 := by
  have := hf.comp_add (0 : Map Z X) 0
  rw [add_zero] at this
  exact (add_left_cancel ((add_zero _).trans this)).symm

theorem map_add (hf : Additive f) (x y : X.K) :
    f (x+y) = f x + f y := by
  apply const_injective X Y
  rw [← comp_const, const_add, hf.comp_add, comp_const, comp_const, const_add]

theorem map_zero (hf : Additive f) : f 0 = 0 := by
  apply const_injective X Y
  rw [← comp_const, const_zero,hf.comp_zero,const_zero]

def hom (hf : Additive f) : X.K →+ Y.K where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf.map_add

@[simp] theorem hom_apply (hf : Additive f) (x : X.K) : hf.hom x = f x := rfl

def post (hf : Additive f) : Map Z X →+ Map Z Y where
  toFun := f.comp
  map_zero' := hf.comp_zero
  map_add' := hf.comp_add

@[simp] theorem post_apply (hf : Additive f) (g : Map Z X) :
    hf.post g = f.comp g := rfl

theorem comp_neg (hf : Additive f) (g : Map Z X) :
    f.comp (-g) = -(f.comp g) := map_neg hf.post g

theorem comp_sub (hf : Additive f) (g g' : Map Z X) :
    f.comp (g - g') = f.comp g - f.comp g' := map_sub hf.post g g'

theorem comp_zsmul (hf : Additive f) (n : ℤ) (g : Map Z X) :
    f.comp (n • g) = n • f.comp g := map_zsmul hf.post n g

theorem comp_nsmul (hf : Additive f) (n : ℕ) (g : Map Z X) :
    f.comp (n • g) = n • f.comp g := map_nsmul hf.post n g

theorem comp_sum (hf : Additive f) {ι : Type*} (s : Finset ι) (g : ι → Map Z X) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := map_sum hf.post g s

protected theorem zero : Additive (0 : Map X Y) :=
  ⟨fun _ _ => (zero_add _).symm⟩

theorem add {g : Map X Y} (hf : Additive f) (hg : Additive g) : Additive (f + g) := by
  constructor
  intro W u v
  rw [add_comp,add_comp,add_comp,hf.comp_add,hg.comp_add]
  exact add_add_add_comm ..

theorem neg (hf : Additive f) : Additive (-f) := by
  constructor
  intro W u v
  rw [neg_comp,neg_comp,neg_comp,hf.comp_add,neg_add]

def subgroup (X Y : Shape) : AddSubgroup (Map X Y) where
  carrier := {f | Additive f}
  zero_mem' := Additive.zero
  add_mem' := add
  neg_mem' := neg

theorem sub {g : Map X Y} (hf : Additive f) (hg : Additive g) : Additive (f - g) :=
  (subgroup X Y).sub_mem hf hg
theorem nsmul (hf : Additive f) (n : ℕ) : Additive (n • f) :=
  (subgroup X Y).nsmul_mem hf _
theorem zsmul (hf : Additive f) (n : ℤ) : Additive (n • f) :=
  (subgroup X Y).zsmul_mem hf _
theorem sum {ι : Type*} (s : Finset ι) {f : ι → Map X Y}
    (hf : ∀ i ∈ s, Additive (f i)) : Additive (∑ i ∈ s, f i) :=
  (subgroup X Y).sum_mem hf

protected theorem id : Additive (Map.id (X := X)) :=
  ⟨fun _ _ => rfl⟩
theorem comp {g : Map Z X} (hf : Additive f) (hg : Additive g) :
    Additive (f.comp g) :=
  ⟨fun u v => by rw [comp_assoc,hg.comp_add,hf.comp_add]; rfl⟩

protected theorem fst : Additive (fst (X := X) (Y := Y)) :=
  ⟨fun _ _ => rfl⟩

protected theorem snd : Additive (snd (X := X) (Y := Y)) :=
  ⟨fun _ _ => rfl⟩

theorem pair {g : Map X Z} (hf : Additive f) (hg : Additive g) :
    Additive (f.pair g) :=
  ⟨fun u v => by rw [pair_comp,hf.comp_add,hg.comp_add]; rfl⟩

protected theorem proj {ι : Type} (i : ι) : Additive (proj i) :=
  ⟨fun _ _ => rfl⟩

protected theorem pi {ι : Type} {f : ι → Map X M} (hf : ∀ i, Additive (f i)) :
    Additive (pi f) :=
  ⟨fun u v => ext_proj fun i => (hf i).comp_add u v⟩

end Additive

variable {ι κ μ : Type}

/-- Ray from the origin. -/
@[implicit_reducible] def ray (w : ι → ℤ) : Map M (pow ι) :=
  pi fun i => w i • Map.id

protected theorem Additive.ray (w : ι → ℤ) : Additive (ray w) :=
  .pi fun _ => .zsmul .id _

protected theorem Acts.ray (w : ι → ℤ) :
    (ray w).Acts (fun x i => w i • x) :=
  .pi fun _ => .zsmul .id _

@[simp] theorem proj_ray (w : ι → ℤ) (i) :
    (proj i).comp (ray w) = w i • Map.id := rfl

@[simp] theorem ray_apply (w : ι → ℤ) (x : M.K) (i) : ray w x i = w i • x := rfl

theorem col_eq (t : (pow ι).K) (w : ι → ℤ) :
    col t w = .const t + ray w := by
  apply ext_proj; intro i
  rw [proj_col,(Additive.proj i).comp_add, comp_const, proj_apply,proj_ray]

@[simp] theorem col_zero_left (w : ι → ℤ) : col 0 w = ray w := by
  rw [col_eq]; change const (0 : (pow ι).K) + _ = _; rw [const_zero,zero_add]

@[simp] theorem ray_zero : ray (0 : ι → ℤ) = 0 :=
  ext_proj fun _ => zero_smul ℤ (Map.id (X := M))

@[simp] theorem col_zero_right (t : (pow ι).K) : col t 0 = .const t := by
  rw [col_eq,ray_zero,add_zero]

theorem ray_add (v w : ι → ℤ) : ray (v + w) = ray v + ray w :=
  ext_proj fun i => add_smul (v i) (w i) Map.id

def rayHom : (ι → ℤ) →+ Map M (pow ι) where
  toFun := ray
  map_zero' := ray_zero
  map_add' := ray_add

@[simp] theorem rayHom_apply (v : ι → ℤ) : rayHom v = ray v := rfl

theorem ray_zsmul (n : ℤ) (v : ι → ℤ) : ray (n • v) = n • ray v :=
  map_zsmul rayHom n v

variable [Fintype ι]

protected theorem Additive.row (w : ι → ℤ) : Additive (row w) :=
  .sum _ fun i _ => .zsmul (.proj i) _

@[simp] theorem row_zero : row (0 : ι → ℤ) = 0 := by simp [row]

theorem row_add (v w : ι → ℤ) : row (v + w) = row v + row w := by
  simp only [row, Pi.add_apply, add_smul, Finset.sum_add_distrib]

def rowHom : (ι → ℤ) →+ Map (pow ι) M where
  toFun := row
  map_zero' := row_zero
  map_add' := row_add

@[simp] theorem rowHom_apply (v : ι → ℤ) : rowHom v = row v := rfl

theorem row_zsmul (n : ℤ) (v : ι → ℤ) : row (n • v) = n • row v :=
  map_zsmul rowHom n v

theorem row_nsmul (n : ℕ) (v : ι → ℤ) : row (n • v) = n • row v :=
  map_nsmul rowHom n v

@[simp] theorem row_single [DecidableEq ι] (i : ι) (n : ℤ) :
    row (Pi.single i n) = n • proj i := by simp [row, Pi.single_apply]

theorem row_comp (v : ι → ℤ) (x : Map X (pow ι)) :
    (row v).comp x = ∑ i, v i • (proj i).comp x := by
  rw [row, sum_comp]
  rfl

theorem row_pi (v : ι → ℤ) (x : ι → Map X M) :
    (row v).comp (pi x) = ∑ i, v i • x i := row_comp _ _

theorem row_ray (v w : ι → ℤ) :
    (row v).comp (ray w) = (v ⬝ᵥ w) • Map.id := by
  rw [row_comp,dotProduct,Finset.sum_smul]
  simp only [proj_ray,mul_smul]

theorem row_col (v : ι → ℤ) (t : (pow ι).K) (w : ι → ℤ) :
    (row v).comp (col t w) = .const (row v t) + (v ⬝ᵥ w) • Map.id := by
  rw [col_eq,(Additive.row v).comp_add,comp_const,row_ray]

protected theorem Additive.lin (A : Matrix κ ι ℤ) : Additive (lin A) :=
  .pi fun _ => .row _

@[simp] theorem lin_zero : lin (0 : Matrix κ ι ℤ) = 0 :=
  ext_proj fun _ => row_zero

theorem lin_add (A B : Matrix κ ι ℤ) : lin (A+B) = lin A + lin B :=
  ext_proj fun i => row_add (A i) (B i)

def linHom : Matrix κ ι ℤ →+ Map (pow ι) (pow κ) where
  toFun := lin
  map_zero' := lin_zero
  map_add' := lin_add

@[simp] theorem linHom_apply (A : Matrix κ ι ℤ) : linHom A = lin A := rfl

theorem lin_zsmul (n : ℤ) (A : Matrix κ ι ℤ) :
    lin (n • A) = n • lin A :=
  map_zsmul linHom n A

theorem lin_nsmul (n : ℕ) (A : Matrix κ ι ℤ) :
    lin (n • A) = n • lin A :=
  map_nsmul linHom n A

theorem lin_neg (A : Matrix κ ι ℤ) : lin (-A) = -lin A := map_neg linHom _

theorem lin_sub (A B : Matrix κ ι ℤ) : lin (A-B) = lin A - lin B := map_sub linHom ..

theorem lin_ray (A : Matrix κ ι ℤ) (w : ι → ℤ) :
    (lin A).comp (ray w) = ray (A *ᵥ w) :=
  ext_proj fun i => row_ray (A i) w

theorem lin_col (A : Matrix κ ι ℤ) (t : (pow ι).K) (w : ι → ℤ) :
    (lin A).comp (col t w) = col (lin A t) (A *ᵥ w) := by
  rw [col_eq,(Additive.lin A).comp_add,comp_const,lin_ray,col_eq]

theorem ray_row (v : κ → ℤ) (w : ι → ℤ) :
    (ray v).comp (row w) = lin (Matrix.vecMulVec v w) :=
  ext_proj fun i => (row_zsmul (v i) w).symm

section
variable [DecidableEq ι]

theorem lin_diagonal (v : ι → ℤ) :
    lin (Matrix.diagonal v) = pi (fun i => v i • proj i) := by
  apply ext_proj; intro i
  rw [proj_lin, proj_pi, row]
  simp [Matrix.diagonal_apply]

@[simp] theorem lin_one : lin (1 : Matrix ι ι ℤ) = .id := by
  simpa using lin_diagonal (fun _ : ι => 1)

theorem lin_zsmul_one (n : ℤ) :
    lin (n • (1 : Matrix ι ι ℤ)) = n • Map.id := by rw [lin_zsmul,lin_one]

theorem lin_nsmul_one (n : ℕ) :
    lin (n • (1 : Matrix ι ι ℤ)) = n • Map.id := by rw [lin_nsmul,lin_one]

end

variable [Fintype κ]

theorem row_lin (v : κ → ℤ) (A : Matrix κ ι ℤ) :
    (row v).comp (lin A) = row (v ᵥ* A) := by
  rw [row_comp]
  simp only [proj_lin,row,Finset.smul_sum,Matrix.vecMul,dotProduct,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

theorem lin_mul (A : Matrix μ κ ℤ) (B : Matrix κ ι ℤ) :
    lin (A * B) = (lin A).comp (lin B) :=
  ext_proj fun i => (row_lin (A i) B).symm

/-- Ray-sum expression for any map to a power. -/
theorem eq_sum_ray [DecidableEq ι] (x : Map X (pow ι)) :
    x = ∑ i : ι, (ray (Pi.single i 1)).comp ((proj i).comp x) := by
  apply ext_proj; intro j
  rw [(Additive.proj j).comp_sum]
  simp only [← comp_assoc, proj_ray, zsmul_comp,id_comp]
  simp [Pi.single_apply]

omit [Fintype κ] in
/-- Ray-sum expression for a linear map. -/
theorem lin_eq_sum (A : Matrix κ ι ℤ) :
    lin A = ∑ i : ι, (ray (Aᵀ i)).comp (proj i) := by
  apply ext_proj; intro j
  rw [(Additive.proj j).comp_sum]
  rfl

end OAI.NumberTheory.BSD.C11.AuxGeom.Map
