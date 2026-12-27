module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Notation for roots-of-unity coordinates
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable (K : Type*) [Field K] [CharZero K]
variable {n : ℕ} [NeZero n]

private theorem has_root (n : ℕ) [NeZero n] :
    ∃ ζ : (AlgebraicClosure K)ˣ, IsPrimitiveRoot ζ n := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  exact ⟨_, hζ.isUnit_unit (NeZero.ne n)⟩

/-- Identify Z/n with n-th roots of unity. No compatibility between values of n. -/
def micro (a : ZMod n) : (AlgebraicClosure K)ˣ :=
  (has_root K n).choose ^ a.val

theorem micro_injective : Function.Injective (micro K (n := n)) :=
  fun _ _ h => ZMod.val_injective _ ((has_root K n).choose_spec.pow_inj
    (ZMod.val_lt _) (ZMod.val_lt _) h)

@[simp] theorem micro_zero : micro K (0 : ZMod n) = 1 := by
  rw [micro, ZMod.val_zero, pow_zero]

theorem primitive_micro (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (micro K (1 : ZMod n)) n := by
  have h := (has_root K n).choose_spec
  rw [micro, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ h.pow_eq_one, pow_one]
  exact h

theorem primitive_micro_val (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (micro K (1 : ZMod n) : AlgebraicClosure K) n :=
  IsPrimitiveRoot.coe_units_iff.mpr (primitive_micro K n)

theorem micro_pow (a : ZMod n) : micro K a ^ n = 1 := by
  rw [micro, pow_right_comm, (has_root K n).choose_spec.pow_eq_one, one_pow]

@[simp] theorem micro_add (a b : ZMod n) :
    micro K (a+b) = micro K a * micro K b := by
  unfold micro
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (has_root K n).choose_spec.pow_eq_one, pow_add]

@[simp] theorem micro_neg (a : ZMod n) : micro K (-a) = (micro K a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← micro_add, neg_add_cancel, micro_zero]

@[simp] theorem micro_sub (a b : ZMod n) :
    micro K (a-b) = micro K a / micro K b := by
  rw [sub_eq_add_neg, micro_add, micro_neg, div_eq_mul_inv]

theorem micro_mul (a b : ZMod n) :
    micro K (a*b) = micro K b ^ a.val := by
  unfold micro
  rw [mul_comm a, ZMod.val_mul, ← pow_eq_pow_mod _ (has_root K n).choose_spec.pow_eq_one,
    pow_mul]

theorem micro_natCast (i : ℕ) :
    micro K (i : ZMod n) = micro K (1 : ZMod n) ^ i := by
  simpa only [mul_one, ZMod.val_natCast, ← pow_eq_pow_mod _ (micro_pow K _)] using
    micro_mul K (i : ZMod n) 1

variable {K} in
theorem exists_micro {ζ : (AlgebraicClosure K)ˣ} (h : ζ ^ n = 1) :
    ∃ a : ZMod n, micro K a = ζ := by
  have hz : (ζ : AlgebraicClosure K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, h]; rfl
  obtain ⟨i, -, hi⟩ := (primitive_micro_val K n).eq_pow_of_pow_eq_one hz
  refine ⟨i, ?_⟩
  rw [micro_natCast]
  exact Units.ext hi

theorem galois_micro (a : ZMod n) (f : Gal(AlgebraicClosure K/K)) :
    f (micro K a) = micro K ((cycMod K n f).val * a) := by
  rw [micro_mul]
  exact cycMod_spec f (by rw [← Units.val_pow_eq_pow_val, micro_pow]; rfl)

theorem cycModLocallyConstant (n : ℕ) [NeZero n] :
    IsLocallyConstant (cycMod K n) := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun f => ?_
  have h : Continuous (fun g => g * f⁻¹) := by fun_prop
  refine (congrArg IsOpen ?_).mp ((cycMod_open_ker K n).preimage h)
  ext g
  change cycMod K n (g * f⁻¹) = 1 ↔ cycMod K n g = cycMod K n f
  rw [map_mul, map_inv, mul_inv_eq_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
