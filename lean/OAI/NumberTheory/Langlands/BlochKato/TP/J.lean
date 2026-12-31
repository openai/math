module

public import Mathlib.Data.ZMod.Basic

/-!
# The finite alphabet `J M` of elliptic coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Elliptic finite alphabet at denominator M, in the standard torsion basis. -/
abbrev J (M : ℕ) := ZMod M × ZMod M

namespace J

@[simp] lemma killed (M : ℕ) (x : J M) : M • x = 0 := by
  ext <;> simp [nsmul_eq_mul]

@[simp] lemma nat_card (M : ℕ) [NeZero M] : Nat.card (J M) = M ^ 2 := by
  simp [J, Nat.card_eq_fintype_card, ZMod.card, sq]

end J
end OAI.NumberTheory.Langlands.BlochKato.TP
