module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.LieTheory.Langlands.IsNilpotent.NilExp

/-!
# Nilpotent exponential of an endomorphism
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.LieTheory.Langlands

open Langlands

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

open _root_.IsNilpotent Langlands.IsNilpotent

/-- Nilpotent exponential; wrapper not requiring an extra `Module ℚ V` instance. -/
def endExp (N : Module.End k V) : Module.End k V :=
  letI := Module.compHom V (algebraMap ℚ k)
  exp N

variable {N M : Module.End k V}

theorem endExp_eq [Module ℚ V] : endExp N = exp N := by
  unfold endExp
  exact congrArg (fun m => @exp _ _ m N) (Subsingleton.elim _ _)

theorem endExp_zero : endExp (0 : Module.End k V) = 1 := by
  let := Module.compHom V (algebraMap ℚ k)
  exact exp_zero

theorem endExp_inj (hN : IsNilpotent N) (hM : IsNilpotent M) : endExp N = endExp M → N = M := by
  let := Module.compHom V (algebraMap ℚ k)
  exact exp_inj hN hM

theorem endExp_add_smul (hN : IsNilpotent N) (a b : k) :
    endExp ((a + b) • N) = endExp (a • N) * endExp (b • N) := by
  rw [add_smul]
  let := Module.compHom V (algebraMap ℚ k)
  exact exp_add_of_commute (((Commute.refl N).smul_left a).smul_right b)
    (hN.smul _) (hN.smul _)

theorem endExp_apply_eq_self (hN : IsNilpotent N) (x : V) :
    endExp N x = x ↔ N x = 0 := by
  let := Module.compHom V (algebraMap ℚ k)
  obtain ⟨u, hu, e⟩ := hN.exp_sub_one_factor
  rw [endExp_eq, ← sub_eq_zero]
  change (exp N - 1) x = 0 ↔ _
  rw [e, Module.End.mul_apply]
  exact map_eq_zero_iff u (((Module.End.isUnit_iff _).mp hu).injective)

end OAI.LieTheory.Langlands
