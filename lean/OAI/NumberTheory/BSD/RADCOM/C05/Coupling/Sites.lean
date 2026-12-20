module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover

/-! Bilateral sequence of torsion sites for Coupling. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable [UnaryCover] (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]

theorem exists_addOrderOf_prime_pow {p : ℕ} (hp : p.Prime) (h : (p : F) ≠ 0) (n : ℕ) :
    ∃ x : E.Point F, addOrderOf x = p ^ n := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ n =>
    let S := {x : E.Point F // p • x = 0}
    have gt : 1 < Nat.card S := by
      unfold S
      rw [E.card_nsmul_fiber F h]
      exact one_lt_pow₀ hp.one_lt (by decide)
    have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite S
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Nat.card_eq_fintype_card] using gt)
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨0, smul_zero _⟩ : S)
    obtain ⟨y, hy⟩ := E.nsmul_surjective_algClosed F (pow_ne_zero n hp.ne_zero) x
    beta_reduce at hy
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨y, addOrderOf_eq_prime_pow ?_ ?_⟩
    · rw [hy]
      exact fun e => hne (Subtype.ext e)
    · rw [pow_succ', mul_smul, hy, hx]

theorem exists_sites :
    ∃ f : ℤ → E.Point F, Function.Injective f ∧ f 0 = 0 ∧ (∀ j, f (-j) = -f j) ∧
      (∀ j, IsOfFinAddOrder (f j)) := by
  have h : ((2 : ℕ) : F) ≠ 0 := by simpa using (Smooth.two (E := E) (R := F)).ne_zero
  choose g hg using fun n => E.exists_addOrderOf_prime_pow F Nat.prime_two h (2 * n)
  let f : ℤ → E.Point F := fun j => if j < 0 then -g j.natAbs else g j.natAbs
  have order (j : ℤ) : addOrderOf (f j) = 2 ^ (2 * j.natAbs) := by
    unfold f; split <;> simp [hg]
  have zero : f 0 = 0 := by simpa using order 0
  have neg (j : ℤ) : f (-j) = -f j := by
    rcases lt_trichotomy j 0 with n | rfl | p
    · simp [f, n, not_lt.mpr (le_of_lt n)]
    · rw [neg_zero, zero, neg_zero]
    · simp [f, p, not_lt.mpr (le_of_lt p)]
  refine ⟨f, ?_, zero, neg, fun j => addOrderOf_pos_iff.mp
    (by rw [order]; positivity)⟩
  intro j k e
  have e' := congrArg addOrderOf e
  rw [order, order] at e'
  have := pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) |>.injective e'
  by_contra ne
  have kj : k = -j := by omega
  rw [kj, neg] at e
  have low : addOrderOf (f j) ≤ 2 := by
    apply Nat.le_of_dvd (by decide)
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  have high : (2:ℕ)^2 ≤ addOrderOf (f j) := by
    rw [order]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end OAI.NumberTheory.BSD.RADCOM.Curve
