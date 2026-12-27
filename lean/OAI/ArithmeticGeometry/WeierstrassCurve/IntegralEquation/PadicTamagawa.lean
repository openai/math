module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.NonsingularReduction
public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.ReductionIndex
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tamagawa number of a minimal p-adic Weierstrass equation

On every minimal equation, the points with nonsingular reduction have index equal
to the Tamagawa number. This gives positivity, and the same equation computes
the local polynomial.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

public section

open scoped Classical
open _root_.WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {M : WeierstrassCurve ℤ_[p]}
  {E : WeierstrassCurve ℚ_[p]} [E.IsElliptic]

theorem IsMinimalFor.tamagawaNumber_eq_index (h : IsMinimalFor M E) :
    tamagawaNumber ℤ_[p] E = (nonsingularReductionSubgroup M).index :=
  h.tamagawaNumber_eq (hasNonsingularReductionIndex_subgroup M)

variable (E)

theorem tamagawaNumber_pos : 0 < tamagawaNumber ℤ_[p] E := by
  obtain ⟨M, h⟩ := exists_isMinimalFor ℤ_[p] E
  have := IsMinimalFor.isElliptic h
  rw [h.tamagawaNumber_eq_index]
  exact nonsingularReductionSubgroup_index_pos M

theorem localFactorFormulas_padic : LocalFactorFormulas ℤ_[p] E where
  exists_minimal := exists_isMinimalFor _ _
  hasIndex M h := (hasNonsingularReductionIndex_iff M _).mpr h.tamagawaNumber_eq_index
  tamagawaNumber_pos := tamagawaNumber_pos _
  localPolynomial_eq _ h := by
    have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
      Finite.of_equiv (ZMod p) PadicInt.residueField.symm.toEquiv
    exact h.localPolynomial_eq

end

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
