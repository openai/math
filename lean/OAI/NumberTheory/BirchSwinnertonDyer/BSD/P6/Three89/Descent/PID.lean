module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Cubic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# The cubic ring of integers is a PID
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent

open NumberField

private lemma over {p : ℕ} (hp : p.Prime) (I : Ideal (𝓞 K)) (h : p ∣ I.absNorm) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ (p:𝓞 K) ∈ P ∧ P ∣ I := by
  obtain ⟨P,m,e,d⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I h
  have v : (p:ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  change (algebraMap ℤ _) _ ∈ _ at v
  exact ⟨P,m,by simpa using v,d⟩

private lemma gen_two (P : Ideal (𝓞 K)) [P.IsPrime] (h : (2:𝓞 K) ∈ P) : gen ∈ P := by
  have v : gen^3 ∈ P := by
    rw [show gen^3 = -(gen^2 - 4*gen + 1) * 2 by linear_combination rel_int]
    exact Ideal.mul_mem_left _ _ h
  exact Ideal.IsPrime.mem_of_pow_mem ‹_› _ v

private lemma principal (P : Ideal (𝓞 K)) (h : P ≠ ⊤) (x : 𝓞 K) (hx : x ∈ P)
    (hp : (Algebra.norm ℤ x).natAbs.Prime) : P = Ideal.span {x} := by
  rw [← Ideal.absNorm_span_singleton] at hp
  have m := (Ideal.isPrime_of_irreducible_absNorm hp.prime.irreducible).isMaximal
    (by rw [Ne,← Ideal.absNorm_eq_zero_iff]; exact hp.ne_zero)
  exact (m.eq_of_le h ((Ideal.span_singleton_le_iff_mem _).mpr hx)).symm

public lemma dyadic (P : Ideal (𝓞 K)) [m : P.IsPrime] (h : (2:𝓞 K) ∈ P) :
    P = Ideal.span {gen} :=
  principal P m.ne_top gen (gen_two P h) (by rw [norm_gen]; decide)

private lemma odd_root (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7) :
    ∀ t : ZMod p, t^3 + 2*t^2 - 8*t + 2 = 0 → t = 1 := by
  rcases hp with rfl|rfl|rfl <;> decide

private lemma small_principal (P : Ideal (𝓞 K)) [hp : P.IsPrime]
    (hn : P.absNorm ≠ 0) (ht : P.absNorm < 9) : Submodule.IsPrincipal P := by
  have h1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hp.ne_top
  by_cases h2 : 2 ∣ P.absNorm
  · obtain ⟨Q,m,q,d⟩ := over Nat.prime_two P h2
    have e := (hp.isMaximal (mt Ideal.absNorm_eq_zero_iff.mpr hn)).eq_of_le m.ne_top
      (Ideal.dvd_iff_le.mp d)
    refine ⟨gen, ?_⟩
    rw [Ideal.submodule_span_eq]
    exact dyadic P (by simpa [e] using q)
  · have hp' : P.absNorm = 3 ∨ P.absNorm = 5 ∨ P.absNorm = 7 := by omega
    have pr : P.absNorm.Prime := by rcases hp' with e|e|e <;> rw [e] <;> decide
    have := (Ideal.absNorm_ne_zero_iff P).mp hn
    let := Fintype.ofFinite ((𝓞 K) ⧸ P)
    let f := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ P) pr Nat.card_eq_fintype_card.symm).symm
    refine ⟨-1+gen, ?_⟩
    rw [Ideal.submodule_span_eq]
    refine principal P hp.ne_top (-1 + gen) ?_ ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← f.injective.eq_iff]
      have t := congrArg (fun x => f (Ideal.Quotient.mk P x)) rel_int
      simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at t
      simp [odd_root _ hp' _ t]
    · have v := norm_int (-1) 1 0
      norm_num [mag] at v
      rw [v]; decide

public instance : IsPrincipalIdealRing (𝓞 K) := by
  refine _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
    (fun I hp h => ?_)
  apply small_principal _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [nrComplex,finrank,discr] at h
  norm_num [Nat.factorial] at h
  have t : Real.sqrt 1556 < 40 := by rw [Real.sqrt_lt]; all_goals norm_num
  have : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 9 := by linarith
  exact_mod_cast this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
