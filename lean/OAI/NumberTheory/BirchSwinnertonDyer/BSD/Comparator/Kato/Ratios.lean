module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam.Train


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common BSDSpec.Kato
open Nat (Primes)

section Fourier
variable {G : Type} [CommGroup G] [Fintype G]
variable (f : (G →* ℂ) → ℂ)
variable [Fintype (G →* ℂ)]

private def echo (a : G) : ℂ :=
  (∑ χ : G →* ℂ, χ (a⁻¹) * f χ) / Fintype.card G

private lemma forward (χ : G →* ℂ) :
    ∑ a, χ a * echo f a = f χ := by
  simp only [echo, ← mul_div_assoc, ← Finset.sum_div]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Fintype.sum_eq_single χ]
  · simp only [← map_mul, mul_inv_cancel, map_one, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro ψ hne
    rw [← Finset.sum_mul]
    suffices ∑ a, χ a * ψ a⁻¹ = 0 by rw [this, zero_mul]
    by_contra h
    refine hne (MonoidHom.ext fun x => mul_right_cancel₀ h ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun a => by
      change _ = ψ x * (χ (x*a) * ψ (x*a)⁻¹)
      rw [mul_left_comm (ψ x), ← map_mul, mul_inv_rev, mul_comm (a⁻¹),
        mul_inv_cancel_left, map_mul]
      ring

private lemma move (σ : ℂ ≃+* ℂ) (b : G)
    (h : ∀ χ : G →* ℂ, σ (f χ) = (σ (χ b))⁻¹ * f (σ.toMonoidHom.comp χ))
    (a : G) :
    σ (echo f a) = echo f (b * a) := by
  rw [echo, echo, map_div₀, map_natCast, map_sum]
  congr 1
  let e : Equiv.Perm (G →* ℂ) :=
    { toFun := fun χ => σ.toMonoidHom.comp χ
      invFun := fun χ => σ.symm.toMonoidHom.comp χ
      left_inv := fun _ => MonoidHom.ext fun _ => σ.symm_apply_apply _
      right_inv := fun _ => MonoidHom.ext fun _ => σ.apply_symm_apply _ }
  refine Fintype.sum_equiv e _ _ fun χ => ?_
  rw [map_mul, h, ← mul_assoc]
  congr 1
  change _ = σ (χ ((b*a)⁻¹))
  rw [mul_inv_rev, map_mul, map_mul, χ.map_inv b, map_inv₀]

end Fourier

private lemma descend {G : Type} [CommGroup G] [Fintype G]
    (f : (G →* ℂ) → ℂ) (u : Γ →* G)
    (h : ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
      ∀ χ : G →* ℂ, σ (f χ) = (σ (χ (u g)))⁻¹ * f (σ.toMonoidHom.comp χ)) :
    ∃ d : G → Qbar, (∀ (g : Γ) a, g (d a) = d (u g * a)) ∧
      ∀ χ : G →* ℂ, ∑ a, χ a * qbarComplex (d a) = f χ := by
  have := (linearIndependent_monoidHom G ℂ).finite
  let := Fintype.ofFinite (G →* ℂ)
  have each (a : G) : ∃ c, qbarComplex c = echo f a := by
    let := qbarComplex.toRingHom.toAlgebra
    refine fixed_aut (K := Qbar) _ (fun σ hσ => ?_)
    simpa only [map_one, one_mul] using move f σ _ (h σ 1 hσ) a
  choose d hd using each
  refine ⟨d, fun g a => qbarComplex.injective ?_, fun χ => ?_⟩
  · obtain ⟨σ,hσ⟩ := extend_aut qbarComplex.toRingHom qbarComplex.injective g.toRingEquiv
    change ∀ c, σ (qbarComplex c) = qbarComplex (g c) at hσ
    change qbarComplex (g _) = qbarComplex _
    rw [← hσ, hd, hd, move _ _ _ (h σ g hσ)]
  · simpa only [hd] using forward f χ

open P6
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes} (R : Rig E W p)

private lemma component (v : E.cofShape → ℤ) (n : ℕ) (χ : Deck p n →* ℂ) :
    ∃ x : ℂ, ∀ (e : ℤ), χ (-1) = e →
      ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
      R.F.period (R.F.y e) * σ x =
        (σ (χ (reduce p n (cyc ℚ p g))))⁻¹ *
          (R.F.pair (R.F.y e) v * R.F.L n (σ.toMonoidHom.comp χ)) := by
  obtain ⟨T⟩ := Split.nonempty p
  obtain ⟨τ, f, hf, hp⟩ := T.test_label Classical.ofNonempty χ
  obtain ⟨x,hx⟩ := Steam.arithmetic (R.vane _ (Brand.sign_cases τ)) hf
  refine ⟨R.F.pair (R.F.y (Brand.sign τ)) v * x, fun e he σ g h => ?_⟩
  obtain rfl : e = Brand.sign τ := Int.cast_injective (he.symm.trans hp.sign)
  rw [R.period, map_mul, map_intCast, mul_left_comm, hx _ g h, mul_left_comm, R.L]
  simp only [hp.wind]
  rfl

public theorem Rig.ratios : Ratios R.F := by
  intro v n
  choose f hf using component R v n
  have meas (χ : Deck p n →* ℂ) (e : ℤ) (he : χ (-1) = e) :
      R.F.period (R.F.y e) * f χ =
        R.F.pair (R.F.y e) v * R.F.L n χ := by
    simpa only [map_one, inv_one, one_mul] using!
      hf χ e he (RingEquiv.refl _) 1 (fun _ => rfl)
  refine (descend f ((reduce p n).comp (cyc ℚ p)) ?_).elim fun d hd =>
    ⟨d, hd.1, fun χ e he => (congrArg (_ * ·) (hd.2 χ)).trans (meas χ e he)⟩
  intro σ g h χ
  have sq : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  obtain ⟨e,he,hχ⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ χ (-1) = e := by
    rcases sq_eq_one_iff.mp sq with h | h
    · exact ⟨1,.inl rfl,by simpa⟩
    · exact ⟨-1,.inr rfl,by simpa⟩
  have hΩ : R.F.period (R.F.y e) ≠ 0 := by
    rw [Ne, ← map_zero R.F.period, R.F.injective.eq_iff]
    exact (R.vane _ he).ne_zero
  apply mul_left_cancel₀ hΩ
  rw [mul_left_comm _ _ (f _), hf _ e hχ _ g h, meas]
  · rfl
  · change σ (χ (-1)) = ↑e
    rw [hχ, map_intCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
