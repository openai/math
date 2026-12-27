module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues

/-! # Centers allowed in both directions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open P2

def PGood (p : Nat.Primes) (z : Qbar) : Prop :=
  PInt p z ∨ PInt p z⁻¹

variable {p : Nat.Primes} {a : Qbar}

lemma PInt.good (h : PInt p a) : PGood p a := .inl h
lemma PInt.good_inv (h : PInt p a) : PGood p a⁻¹ := .inr (by simpa)

@[simp] lemma pgood_inv : PGood p a⁻¹ ↔ PGood p a := by
  simp [PGood, or_comm]

@[simp] lemma pgood_zero : PGood p 0 := pint_zero.good
@[simp] lemma pgood_one : PGood p 1 := pint_one.good

lemma pgood_of_integral (h : IsIntegral ℤ a) : PGood p a :=
  .inl fun w => AbsPlace.abs_le_one (by rw [AbsPlace.IsArch,w.2]; exact nofun) h

@[simp] lemma pgood_natCast (n : ℕ) : PGood p n := pgood_of_integral (isIntegral_natCast (R := ℤ) _)

@[simp] lemma pgood_ratCast (r : ℚ) : PGood p r := by
  have : PInt p r ↔ ∀ w : PhasePlace p, ‖(r : Common.Hodge.Cp p)‖ ≤ 1 := by
    simp_rw [PInt, ← PhasePlace.norm_read, map_ratCast]
  rcases le_total ‖(r : Common.Hodge.Cp p)‖ 1 with h|h
  · exact .inl (this.mpr (fun _ => h))
  · right
    intro w
    rw [← PhasePlace.norm_read, map_inv₀, map_ratCast, norm_inv]
    exact inv_le_one_of_one_le₀ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
