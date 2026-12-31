module

public import OAI.NumberTheory.Langlands.Digit.Row

/-!
# The cyclic label
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


open Function

namespace DA

open ArithmeticGeometry.Langlands Langlands

variable (p : ℕ) [Fact p.Prime]

lemma cyclic_surjective (n : ℕ) :
    Surjective (fun a : AinfC p => a • ι p (1 : ZMod n)) := by
  intro x
  induction x using DA.induction_on with
  | smul a d =>
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective d
    refine ⟨a * i, ?_⟩
    simp only
    rw [mul_smul, Int.cast_smul_eq_zsmul, ← map_zsmul, zsmul_one]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, add_smul ..⟩

lemma cyclic_eq_zero (n : ℕ) (a : AinfC p) :
    a • ι p (1 : ZMod n) = 0 ↔ (n : AinfC p) ∣ a := by
  constructor
  · intro h
    let I := Ideal.span {(n : AinfC p)}
    have hn : (n : AinfC p ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr dvd_rfl
    let f := ZMod.castHom (ringChar.dvd hn) (AinfC p ⧸ I)
    have h' := congrArg (extend p f.toAddMonoidHom) h
    rw [map_smul, extend_ι, map_zero] at h'
    change a • f 1 = 0 at h'
    rw [map_one, Algebra.smul_def, mul_one] at h'
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem (I := I) |>.mp h')
  · rintro ⟨b, rfl⟩
    rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      nsmul_one, ZMod.natCast_self, map_zero, smul_zero]

lemma ofCoeff_surjective (k : ℕ) : Surjective (ofCoeff p k) :=
  cyclic_surjective p _

lemma ofCoeff_eq_zero (k : ℕ) (a : AinfC p) : ofCoeff p k a = 0 ↔ (p : AinfC p)^k ∣ a := by
  rw [ofCoeff_apply, cyclic_eq_zero, Nat.cast_pow]

private lemma mod_p (a : AinfC p) : (p : AinfC p) ∣ a ↔ a.coeff 0 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [mul_comm, WittVector.mul_charP_coeff_zero]
  · intro h
    simpa [WittVector.digit_zero_eq, h] using a.dvd_sub_sum 1

lemma prime_cyclic_zero (a : AinfC p) :
    a • ι p (1 : ZMod p) = 0 ↔ a.coeff 0 = 0 := by
  rw [cyclic_eq_zero, mod_p]

lemma prime_bracket (q : ℚ) {x : DA p (ZMod p)} (h : boxBracket p q • x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := cyclic_surjective p p x
  change a • ι p 1 = x at ha
  subst x
  rw [← mul_smul, prime_cyclic_zero, WittVector.mul_coeff_zero,
    boxBracket_eq, WittVector.teichmuller_coeff_zero, mul_eq_zero] at h
  rw [prime_cyclic_zero]
  apply h.resolve_left
  intro hz
  exact boxBracket_ne_zero p q (by simp [boxBracket_eq, hz])

end DA
end OAI.NumberTheory.Langlands.Digit
