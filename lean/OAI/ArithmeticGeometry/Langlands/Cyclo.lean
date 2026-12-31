module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cyclotomic character

Wrapper on Mathlib's cyclotomic character using the chosen algebraic closures.
Used in geometric representation theory, notably for Tate twists.
-/

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime]

/-- The continuous p-adic cyclotomic character (use in characteristic zero). -/
noncomputable def cyclo : AbsGal K →ₜ* ℤ_[p]ˣ :=
  ⟨(cyclotomicCharacter _ p).comp (MulSemiringAction.toRingAut (AbsGal K) (AlgClosure K)),
    cyclotomicCharacter.continuous p K (AlgClosure K)⟩

/-- The cyclotomic character with values in the p-adic field. -/
@[expose] noncomputable def cycloQ : AbsGal K →ₜ* ℚ_[p] where
  toFun g := (cyclo K p g).val
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := (show Isometry ((↑) : ℤ_[p] → ℚ_[p]) from
    Isometry.of_dist_eq (fun _ _ => rfl)).continuous.comp
    ((Units.continuous_val (M := ℤ_[p])).comp (cyclo K p).continuous)

variable {K}

theorem cycloQ_apply (g : AbsGal K) :
    cycloQ K p g = ((cyclo K p g).val : ℚ_[p]) := rfl

theorem cycloQ_ne_zero (g : AbsGal K) : cycloQ K p g ≠ 0 :=
  ((Group.isUnit g).map _).ne_zero

variable [CharZero K]

theorem cyclo_spec (g : AbsGal K) {n : ℕ} (ζ : AlgClosure K) (h : ζ ^ p ^ n = 1) :
    g ζ = ζ ^ ((cyclo K p g).val.toZModPow n).val :=
  cyclotomicCharacter.spec p g.toRingEquiv ζ h

theorem cyclo_unique (g : AbsGal K) (a : ℤ_[p])
    (h : ∀ (n : ℕ) (ζ : AlgClosure K), ζ ^ p ^ n = 1 → g ζ = ζ ^ (a.toZModPow n).val) :
    (cyclo K p g).val = a := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure K) (p ^ n)
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by
    rw [← cyclo_spec p g ζ hζ.pow_eq_one, h n ζ hζ.pow_eq_one])

end OAI.ArithmeticGeometry.Langlands
