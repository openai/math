module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# 2-adic worlds

As Nonstandard.Scalars / NumFacts, for 2-adic numbers (after adding the
`TwoAdic` hypothesis).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

@[coe, implicit_reducible] def apcast [World] (x : ★ℤ_[2]) : ★ℚ_[2] := ☆((x : ℚ_[2]))
scoped instance starCoeAP [World] : CoeTail (★ℤ_[2]) (★ℚ_[2]) := ⟨apcast⟩

@[implicit_reducible] def qtNorm [World] (x : ★ℚ_[2]) : ★ℝ := ☆(‖x‖)
@[implicit_reducible] def ztNorm [World] (x : ★ℤ_[2]) : ★ℝ := ☆(‖x‖)

class TwoAdic (M : World) : Prop where
  P : HasField M ℚ_[2]
  A : HasCommRing M ℤ_[2]
  NP : HasAlgebra M ℕ ℚ_[2]
  ZP : HasAlgebra M ℤ ℚ_[2]
  QP : HasAlgebra M ℚ ℚ_[2]
  AP : HasAlgebra M ℤ_[2] ℚ_[2]
  NA : HasAlgebra M ℕ ℤ_[2]
  ZA : HasAlgebra M ℤ ℤ_[2]
  NZP : IsScalarTower (★ℕ) (★ℤ) (★ℚ_[2])
  NQP : IsScalarTower (★ℕ) (★ℚ) (★ℚ_[2])
  ZQP : IsScalarTower (★ℤ) (★ℚ) (★ℚ_[2])
  NZA : IsScalarTower (★ℕ) (★ℤ) (★ℤ_[2])
  NAP : IsScalarTower (★ℕ) (★ℤ_[2]) (★ℚ_[2])
  ZAP : IsScalarTower (★ℤ) (★ℤ_[2]) (★ℚ_[2])
  injective : Function.Injective (fun x : ★ℤ_[2] => (x : ★ℚ_[2]))
  norm_mul (x y) : qtNorm (x*y) = qtNorm x * qtNorm y
  nonneg (x) : 0 ≤ qtNorm x
  add_le (x y) : qtNorm (x+y) ≤ qtNorm x + qtNorm y
  eq_zero (x) : qtNorm x = 0 ↔ x = 0
  coer (x) : ztNorm x = qtNorm (x : ★ℚ_[2])
  bound (x) : ztNorm x ≤ 1
  onto (x) : qtNorm x ≤ 1 → ∃ y : ★ℤ_[2], (y : ★ℚ_[2]) = x
  norm_two : qtNorm 2 = 2⁻¹
  inv_le (n : ℕ) : qtNorm ((n : ★ℚ_[2])⁻¹) ≤ n

attribute [scoped instance]
  TwoAdic.P
  TwoAdic.A
  TwoAdic.NP
  TwoAdic.ZP
  TwoAdic.QP
  TwoAdic.AP
  TwoAdic.NA
  TwoAdic.ZA
  TwoAdic.NZP
  TwoAdic.NQP
  TwoAdic.ZQP
  TwoAdic.NZA
  TwoAdic.NAP
  TwoAdic.ZAP

private lemma padic_inv_le (n : ℕ) : ‖(n : ℚ_[2])⁻¹‖ ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with h | h
    · simp [h]
    by_cases d : 2 ∣ n
    · obtain ⟨m,rfl⟩ := d
      rw [Nat.cast_mul,Nat.cast_mul,mul_inv,norm_mul,norm_inv,Padic.norm_p,inv_inv]
      exact mul_le_mul_of_nonneg_left (ih m (by omega)) (by positivity)
    · rw [norm_inv,Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr d),inv_one]
      exact_mod_cast h

theorem TwoAdic.event : ∀ᵂ M, TwoAdic M := by
  eventually M =>
  constructor
  · exact ‡(HasField.event ℚ_[2])
  · exact ‡(HasCommRing.event ℤ_[2])
  · exact ‡(HasAlgebra.event ℕ ℚ_[2])
  · exact ‡(HasAlgebra.event ℤ ℚ_[2])
  · exact ‡(HasAlgebra.event ℚ ℚ_[2])
  · exact ‡(HasAlgebra.event ℤ_[2] ℚ_[2])
  · exact ‡(HasAlgebra.event ℕ ℤ_[2])
  · exact ‡(HasAlgebra.event ℤ ℤ_[2])
  · exact ‡(tower_event ℕ ℤ ℚ_[2])
  · exact ‡(tower_event ℕ ℚ ℚ_[2])
  · exact ‡(tower_event ℤ ℚ ℚ_[2])
  · exact ‡(tower_event ℕ ℤ ℤ_[2])
  · exact ‡(tower_event ℕ ℤ_[2] ℚ_[2])
  · exact ‡(tower_event ℤ ℤ_[2] ℚ_[2])
  · intro x y
    transfer
    exact fun h => PadicInt.ext h
  · transfer; simp
  · transfer; simp
  · transfer; exact norm_add_le
  · transfer; simp
  · transfer; intro x; rfl
  · transfer; intro x; exact x.property
  · transfer; exact fun x h => ⟨⟨x,h⟩,rfl⟩
  · transfer; exact Padic.norm_p
  · intro n; transfer; exact padic_inv_le _

variable [M : World] [Arith M] [TwoAdic M]

scoped instance algNP : Algebra (★ℕ) (★ℚ_[2]) := starAlgebra ℕ ℚ_[2]
scoped instance algZP : Algebra (★ℤ) (★ℚ_[2]) := starAlgebra ℤ ℚ_[2]
scoped instance algQP : Algebra (★ℚ) (★ℚ_[2]) := starAlgebra ℚ ℚ_[2]
scoped instance algAP : Algebra (★ℤ_[2]) (★ℚ_[2]) := starAlgebra ℤ_[2] ℚ_[2]
scoped instance algNA : Algebra (★ℕ) (★ℤ_[2]) := starAlgebra ℕ ℤ_[2]
scoped instance algZA : Algebra (★ℤ) (★ℤ_[2]) := starAlgebra ℤ ℤ_[2]

lemma coeNP (x : ★ℕ) : (x : ★ℚ_[2]) = algebraMap (★ℕ) (★ℚ_[2]) x := rfl
lemma coeZP (x : ★ℤ) : (x : ★ℚ_[2]) = algebraMap (★ℤ) (★ℚ_[2]) x := rfl
lemma coeQP (x : ★ℚ) : (x : ★ℚ_[2]) = algebraMap (★ℚ) (★ℚ_[2]) x := rfl
omit [Arith M] in
lemma coeAP (x : ★ℤ_[2]) : (x : ★ℚ_[2]) = algebraMap (★ℤ_[2]) (★ℚ_[2]) x := rfl
lemma coeNA (x : ★ℕ) : (x : ★ℤ_[2]) = algebraMap (★ℕ) (★ℤ_[2]) x := rfl
lemma coeZA (x : ★ℤ) : (x : ★ℤ_[2]) = algebraMap (★ℤ) (★ℤ_[2]) x := rfl

scoped instance charZeroP : CharZero (★ℚ_[2]) :=
  Algebra.charZero_of_charZero (★ℚ) _

scoped instance charZeroA : CharZero (★ℤ_[2]) :=
  RingHom.charZero (algebraMap _ (★ℚ_[2]))

scoped instance isDomainA : IsDomain (★ℤ_[2]) :=
  Function.Injective.isDomain (algebraMap _ (★ℚ_[2])) TwoAdic.injective

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
