module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction

/-!
# The arithmetic bound

This follows r:bound in the manuscript, in the adjusted context
of our finite comparison. It gives an upper bound of five for
the gain per lane.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor Real

namespace Activation

section

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
  {E ι : Type} {n : ℕ}

private lemma withFinal_conj [Finite ι] (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) (g : Gal(K/ℚ)) :
    V.withFinal lows (g • y) = V.withFinal lows y := by
  ext s e e'
  simp only [View.withFinal, View.rel_sup, View.rel_copy, funext_iff, Pi.smul_apply,
    smul_left_cancel_iff]

private lemma height_bounds (sa : ScaleParams) (s : Scale Q.q sa) (C : ℕ) :
    let h := High.height s (Module.finrank ℚ K) C
    0 ≤ h ∧ h ≤ (Q.c + C) * s.m := by
  change _ ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  constructor
  · change 0 ≤ s.m * Q.c + C * √(log s.m)
    have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))

end

private lemma residue {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i) {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 K →+* ZMod p) :
    ∃ J : ColdPrice (ZMod p), Extraction.IsReduction (H.global i) ρ J :=
  hPF.exists_reduction ρ (ZMod.ringHom_surjective ρ)

/-- The bound before existentially quantifying prices or the constant. -/
private theorem estimate [Extraction.Law] (low : LowSensors.Law) (high : High.Law)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain (H.restrict i) J V lows y ≤ 5 := by
  obtain ⟨D, hD, stage⟩ := high K cheb Q.q sa C
  have ext := Extraction.Law.extract K (Q.c + C) D 1
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le zero_lt_one
  filter_upwards [low Q sa C, stage, Scale.tendsto_m_real.eventually cheb.auxPrime,
    Scale.tendsto_m.eventually ext] with s low' stage' aux ext'
  intro excess E _ _ ι _ n _ V lows y adm
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := residue hPF ρ

  -- Install low sensors, then sensors on outputs (conjugated).
  obtain ⟨S, hS, hc, cover, cert⟩ := low' (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨h0, hw⟩ := height_bounds Q sa s C
  obtain ⟨T, hST, cover', hT⟩ := stage' g excess p.val p.property.one_lt hp'
    H i hPF V (g • y) S h0 hz hc (cert g)

  -- Recover the label tensor with final copies.
  have bound := ext' H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) cover' (fun j e => (hz j e).mono hw)
  rw [withFinal_conj] at bound
  rw [gain, H.restrict_center, div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  change _ ≤ H.center V + _ + _ at hS
  linarith only [hS, hT, bound]

end Activation

open Activation

/-- Upper bound on normalized excess price, following `r:bound`. -/
public theorem arithmeticBound : ArithmeticBound := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  have low : LowSensors.Law := LowSensors.law Transfer.transfer
  have high : High.Law := High.law
  obtain ⟨H, hPF⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  intro K _ _ _ cheb Q
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := residue (hPF i) Q.res
  exact ⟨H.restrict i, J, fun sa g C =>
    ⟨5, estimate low high cheb Q H i (hPF i) J hJ sa g C⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
