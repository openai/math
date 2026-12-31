module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.PosPart

/-!
# Vector lattice of functions obeying a condition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

/-- A vector lattice of functions specified by a predicate. -/
structure Staff (X : Type) where
  test : (X → ℝ) → Prop
  zero : test 0
  add {f g} : test f → test g → test (f + g)
  smul (r : ℝ) {f} : test f → test (r • f)
  sup {f g} : test f → test g → test (f ⊔ g)

variable {X : Type}

/-- Function in a specified vector lattice. -/
structure Voice (S : Staff X) where
  toFun : X → ℝ
  valid : S.test toFun

variable {S : Staff X}

namespace Staff

lemma neg {f} (hf : S.test f) : S.test (-f) := by simpa using S.smul (-1) hf

lemma sub {f g} (hf : S.test f) (hg : S.test g) : S.test (f - g) :=
  sub_eq_add_neg f g ▸ S.add hf (neg hg)

lemma inf {f g} (hf : S.test f) (hg : S.test g) : S.test (f ⊓ g) := by
  simpa [neg_sup] using neg (S.sup (neg hf) (neg hg))

end Staff

namespace Voice

instance : CoeFun (Voice S) (fun _ ↦ X → ℝ) := ⟨toFun⟩

lemma coe_injective : Injective (toFun (S := S)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[ext] lemma ext {f g : Voice S} (h : ∀ x, f x = g x) : f = g := coe_injective (funext h)

@[simp] lemma mk_apply (f : X → ℝ) (hf : S.test f) (x : X) : mk f hf x = f x := rfl

instance : Zero (Voice S) := ⟨⟨0, S.zero⟩⟩
instance : Add (Voice S) := ⟨fun f g ↦ ⟨_, S.add f.valid g.valid⟩⟩
instance : Sub (Voice S) := ⟨fun f g ↦ ⟨_, Staff.sub f.valid g.valid⟩⟩
instance : Neg (Voice S) := ⟨fun f ↦ ⟨_, Staff.neg f.valid⟩⟩
instance : SMul ℝ (Voice S) := ⟨fun r f ↦ ⟨_, S.smul r f.valid⟩⟩
instance : SMul ℕ (Voice S) where
  smul n f := ⟨n • f.toFun, (Nat.cast_smul_eq_nsmul ℝ n f.toFun) ▸ S.smul (n : ℝ) f.valid⟩
instance : SMul ℤ (Voice S) where
  smul n f := ⟨n • f.toFun, (Int.cast_smul_eq_zsmul ℝ n f.toFun) ▸ S.smul (n : ℝ) f.valid⟩
instance : Max (Voice S) := ⟨fun f g ↦ ⟨_, S.sup f.valid g.valid⟩⟩
instance : Min (Voice S) := ⟨fun f g ↦ ⟨_, Staff.inf f.valid g.valid⟩⟩
instance : LE (Voice S) := ⟨fun f g ↦ f.toFun ≤ g.toFun⟩
instance : LT (Voice S) := ⟨fun f g ↦ f.toFun < g.toFun⟩
instance : Inhabited (Voice S) := ⟨0⟩

variable (f g : Voice S) (r : ℝ) (n : ℕ) (z : ℤ) (x : X)

lemma coe_zero : (0 : Voice S).toFun = 0 := rfl
lemma coe_add : (f + g).toFun = f.toFun + g.toFun := rfl
lemma coe_sub : (f - g).toFun = f.toFun - g.toFun := rfl
lemma coe_neg : (-f).toFun = -f.toFun := rfl
lemma coe_smul : (r • f).toFun = r • f.toFun := rfl
lemma coe_nsmul : (n • f).toFun = n • f.toFun := rfl
lemma coe_zsmul : (z • f).toFun = z • f.toFun := rfl
lemma coe_sup : (f ⊔ g).toFun = f.toFun ⊔ g.toFun := rfl
lemma coe_inf : (f ⊓ g).toFun = f.toFun ⊓ g.toFun := rfl

@[simp] lemma zero_apply : (0 : Voice S) x = 0 := rfl
@[simp] lemma add_apply : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply : (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply : (-f) x = -f x := rfl
@[simp] lemma smul_apply : (r • f) x = r * f x := rfl
@[simp] lemma nsmul_apply : (n • f) x = n • f x := rfl
@[simp] lemma zsmul_apply : (z • f) x = z • f x := rfl
@[simp] lemma sup_apply : (f ⊔ g) x = f x ⊔ g x := rfl
@[simp] lemma inf_apply : (f ⊓ g) x = f x ⊓ g x := rfl

lemma le_def : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

instance : AddCommGroup (Voice S) :=
  fast_instance% Injective.addCommGroup _ coe_injective coe_zero coe_add coe_neg coe_sub
    coe_nsmul coe_zsmul

instance : DistribLattice (Voice S) :=
  fast_instance% Injective.distribLattice _ coe_injective .rfl .rfl coe_sup coe_inf

instance : Module ℝ (Voice S) := fast_instance%
  Injective.module _ (⟨⟨toFun, coe_zero⟩, coe_add⟩ : Voice S →+ (X → ℝ))
    coe_injective (fun _ _ ↦ rfl)

instance : IsOrderedAddMonoid (Voice S) where
  add_le_add_left _ _ h _ _ := add_le_add_left (h _) _

instance : PosSMulMono ℝ (Voice S) where
  smul_le_smul_of_nonneg_left _ ha _ _ h _ := mul_le_mul_of_nonneg_left (h _) ha

@[simp] lemma abs_apply : |f| x = |f x| := rfl
@[simp] lemma posPart_apply : f⁺ x = (f x)⁺ := rfl
@[simp] lemma negPart_apply : f⁻ x = (f x)⁻ := rfl

/-- Evaluation as linear map. -/
def eval (x : X) : Voice S →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply : eval x f = f x := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Voice S) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

end Voice

end OAI.NumberTheory.Langlands.BlochKato.TP
