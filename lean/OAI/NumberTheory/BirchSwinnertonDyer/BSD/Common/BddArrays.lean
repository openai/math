-- `bddArrays.subring` realizes the bounded families as a subring of `ι → R`.
module
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Ring of bounded arrays: pointwise operations. -/
structure bddArrays (ι R : Type) [SeminormedCommRing R] where
  /-- Underlying family. -/
  val : ι → R
  /-- The family is bounded. -/
  property : ∃ C : ℝ, ∀ i, ‖val i‖ ≤ C

namespace bddArrays

def subring (ι R : Type) [SeminormedCommRing R] : Subring (ι → R) where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C}
  zero_mem' := ⟨0, fun _ => norm_zero.le⟩
  one_mem' := ⟨_, fun _ => le_refl ‖(1 : R)‖⟩
  add_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨_, fun i => (norm_add_le ..).trans (add_le_add (h i) (k i))⟩
  neg_mem' := by rintro x ⟨c,h⟩; exact ⟨c, fun i => (norm_neg _).trans_le (h i)⟩
  mul_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨_, fun i => (norm_mul_le ..).trans
      (mul_le_mul (h i) (k i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩

variable {ι R : Type} [SeminormedCommRing R]

@[simp] theorem val_inj {x y : bddArrays ι R} : x.val = y.val ↔ x = y :=
  ⟨by cases x; cases y; rintro rfl; rfl, by rintro rfl; rfl⟩

theorem val_injective : Function.Injective (val : bddArrays ι R → ι → R) :=
  fun _ _ => val_inj.mp

@[ext] theorem ext {x y : bddArrays ι R} (h : ∀ i, x.val i = y.val i) : x = y :=
  val_injective (funext h)

instance : Zero (bddArrays ι R) := ⟨⟨0, (subring ι R).zero_mem⟩⟩
instance : One (bddArrays ι R) := ⟨⟨1, (subring ι R).one_mem⟩⟩

theorem val_mem (x : bddArrays ι R) : x.val ∈ subring ι R := x.property

instance : Add (bddArrays ι R) :=
  ⟨fun x y => ⟨_, add_mem x.val_mem y.val_mem⟩⟩

instance : Neg (bddArrays ι R) :=
  ⟨fun x => ⟨_, neg_mem x.val_mem⟩⟩

instance : Sub (bddArrays ι R) :=
  ⟨fun x y => ⟨_, sub_mem x.val_mem y.val_mem⟩⟩

instance : Mul (bddArrays ι R) :=
  ⟨fun x y => ⟨_, mul_mem x.val_mem y.val_mem⟩⟩

instance : SMul ℕ (bddArrays ι R) :=
  ⟨fun n x => ⟨_, nsmul_mem x.val_mem n⟩⟩

instance : SMul ℤ (bddArrays ι R) :=
  ⟨fun n x => ⟨_, zsmul_mem x.val_mem n⟩⟩

instance : Pow (bddArrays ι R) ℕ :=
  ⟨fun x n => ⟨_, pow_mem x.val_mem n⟩⟩

instance : NatCast (bddArrays ι R) :=
  ⟨fun n => ⟨_, natCast_mem (subring ι R) n⟩⟩

instance : IntCast (bddArrays ι R) :=
  ⟨fun n => ⟨_, intCast_mem (subring ι R) n⟩⟩

instance : CommRing (bddArrays ι R) :=
  Function.Injective.commRing val val_injective rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem val_zero : (0 : bddArrays ι R).val = 0 := rfl
@[simp] theorem val_one : (1 : bddArrays ι R).val = 1 := rfl

section
variable (x y : bddArrays ι R)
@[simp] theorem val_add : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_mul : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_neg : (-x).val = -x.val := rfl
@[simp] theorem val_sub : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_nsmul (n : ℕ) : (n • x).val = n • x.val := rfl
@[simp] theorem val_zsmul (n : ℤ) : (n • x).val = n • x.val := rfl
@[simp] theorem val_pow (n : ℕ) : (x ^ n).val = x.val ^ n := rfl
@[simp] theorem val_natCast (n : ℕ) : (n : bddArrays ι R).val = n := rfl
@[simp] theorem val_intCast (n : ℤ) : (n : bddArrays ι R).val = n := rfl
end

def subtype (ι R : Type) [SeminormedCommRing R] : bddArrays ι R →+* (ι → R) where
  toFun := val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem subtype_apply (x : bddArrays ι R) : subtype ι R x = x.val := rfl

/-- Constant array. -/
def const (ι R : Type) [SeminormedCommRing R] : R →+* bddArrays ι R where
  toFun x := ⟨fun _ => x, ‖x‖, fun _ => le_rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Coordinate evaluation. -/
def evalRingHom (i : ι) : bddArrays ι R →+* R where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem val_const (x : R) (i : ι) : (const ι R x).val i = x := rfl

@[simp] theorem evalRingHom_apply (i : ι) (x : bddArrays ι R) : evalRingHom i x = x.val i := rfl

@[simp] theorem evalRingHom_comp_const (i : ι) :
    (evalRingHom i).comp (const ι R) = RingHom.id R := rfl

def subalgebra (K ι R : Type) [CommSemiring K] [SeminormedCommRing R] [Algebra K R] :
    Subalgebra K (ι → R) where
  toSubsemiring := (subring ι R).toSubsemiring
  algebraMap_mem' x := ⟨_, fun _ => le_refl ‖algebraMap K R x‖⟩

@[instance_reducible]
def algebra (K ι R : Type) [CommSemiring K] [SeminormedCommRing R] [Algebra K R] :
    Algebra K (bddArrays ι R) where
  smul k x := ⟨k • x.val, (subalgebra K ι R).smul_mem x.val_mem k⟩
  algebraMap := (const ι R).comp (algebraMap K R)
  commutes' _ _ := mul_comm _ _
  smul_def' k x := ext (fun i => Algebra.smul_def k (x.val i))

-- Opt-in the diagonal algebra structure with `open scoped bddArrays`.
-- As with pi-types, avoid ambiguity if scalars are the array ring itself!
attribute [scoped instance] algebra

variable (K : Type) [CommSemiring K] [Algebra K R]

@[simp] theorem val_algebraMap (x : K) (i : ι) :
    (algebraMap K (bddArrays ι R) x).val i = algebraMap K R x := rfl

theorem val_smul (k : K) (x : bddArrays ι R) : (k • x).val = k • x.val := rfl

def eval (i : ι) : bddArrays ι R →ₐ[K] R where
  toRingHom := evalRingHom i
  commutes' _ := rfl

@[simp] theorem eval_apply (i : ι) (x : bddArrays ι R) : eval K i x = x.val i := rfl

end bddArrays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
