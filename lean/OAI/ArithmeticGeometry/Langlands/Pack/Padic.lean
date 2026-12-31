module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
public import OAI.NumberTheory.Langlands.PadicFractionalPart

/-!
# p-adic instance for arithmetic

The spill route (Paper 7, if using ASC).
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Pack

open NumberTheory.Langlands

/-- Arithmetic implication via spill. -/
def SpillArithmetic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], SpillTheorem ℚ_[p] (pfrac p)

variable {p : ℕ} [hp : Fact p.Prime]

instance : Ground ℚ_[p] where
  small _ := Padic.norm_int_le_one
  bound z hz := by
    let v := padicValInt p z
    have h : ‖(z : ℚ_[p])‖ = (p : ℝ)^(-(v:ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hz), Padic.valuation_intCast]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have hd : (p : ℤ)^v ∣ z := (Padic.norm_int_le_pow_iff_dvd ..).mp h.le
    have hi := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs ..).mpr hd)
    rw [h, zpow_neg, zpow_natCast, le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast hi

theorem goodPhase_pfrac : GoodPhase (pfrac p) where
  lip := norm_pfrac_le
  hit := by
    refine ⟨p,(p:ℚ_[p])⁻¹,hp.out.one_lt,?_⟩
    have h := pfrac_eq ((p:ℚ_[p])⁻¹) 1 1 (by simp)
    simpa using h

end OAI.ArithmeticGeometry.Langlands.Pack
