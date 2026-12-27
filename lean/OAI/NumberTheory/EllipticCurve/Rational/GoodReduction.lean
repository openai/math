module

public import OAI.NumberTheory.EllipticCurve.Rational.LocalFactors
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.PadicTamagawa
public import OAI.NumberTheory.Padics.SimultaneousApproximation

/-!
# Good equations at almost all primes

An elliptic curve over ℚ has an integral model with unit discriminant at almost
all primes. In fact the coefficients of any given Weierstrass equation work at
almost all primes. Consequently only finitely many primes have nontrivial
Tamagawa number.
-/

namespace OAI.NumberTheory.EllipticCurve.Rational

public section

open WeierstrassCurve Filter ArithmeticGeometry.WeierstrassCurve.IntegralEquation
open OAI.NumberTheory.Padics

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem eventually_exists_isUnit_discriminant :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ M : WeierstrassCurve ℤ_[p.val],
      E.baseChange ℚ_[p.val] = M.baseChange ℚ_[p.val] ∧ IsUnit M.Δ := by
  filter_upwards [eventually_norm_ratCast_le_one E.a₁, eventually_norm_ratCast_le_one E.a₂,
    eventually_norm_ratCast_le_one E.a₃, eventually_norm_ratCast_le_one E.a₄,
    eventually_norm_ratCast_le_one E.a₆, eventually_norm_ratCast_eq_one E.isUnit_Δ.ne_zero]
    with p h₁ h₂ h₃ h₄ h₆ hΔ
  let M : WeierstrassCurve ℤ_[p.val] :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have e : E.map (algebraMap ℚ ℚ_[p.val]) = M.map (algebraMap _ _) := by
    ext <;> rfl
  have u : IsUnit M.Δ := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, ← PadicInt.algebraMap_apply, ← map_Δ, ← e, map_Δ]
    simpa using hΔ
  exact ⟨M, e, u⟩

theorem eventually_isMinimal_and_tamagawaNumber_eq_one :
    ∀ᶠ p : Nat.Primes in cofinite,
      (E.baseChange ℚ_[p.val]).IsMinimal ℤ_[p.val] ∧ tamagawaNumber E p = 1 := by
  filter_upwards [eventually_exists_isUnit_discriminant E] with p h
  obtain ⟨M, e, u⟩ := h
  have : (E.baseChange ℚ_[p.val]).IsElliptic := by unfold baseChange; infer_instance
  have m : IsMinimalFor M (E.baseChange ℚ_[p.val]) :=
    ⟨(isMinimalByScaling_of_semistable _ (Or.inl u)).isMinimal, 1, (one_smul _ _).trans e⟩
  exact ⟨e.symm ▸ m.1, m.tamagawaNumber_eq_one u⟩

theorem finite_support_tamagawaNumber : {p | tamagawaNumber E p ≠ 1}.Finite :=
  eventually_cofinite.mp ((eventually_isMinimal_and_tamagawaNumber_eq_one E).mono fun _ h => h.2)

theorem tamagawaProduct_pos : 0 < tamagawaProduct E := by
  apply Nat.pos_of_ne_zero
  apply finprod_ne_zero
  intro p
  unfold tamagawaNumber baseChange
  exact (tamagawaNumber_pos _).ne'

end

end OAI.NumberTheory.EllipticCurve.Rational
