module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.Analysis.Langlands.SchwartzDensity
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# The prime prescription

Setup for `intro:prime` and its extension/uniqueness in the unnormalized
Fourier convention on Schwartz tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro

open Analysis.Langlands

open Complex _root_.MeasureTheory MeasureTheory SchwartzMap
open scoped Real ComplexConjugate

/-- Real Schwartz functions with compactly supported
`ĥ(x) = ∫ h(t) exp(-itx) dt`. -/
structure Test (h : 𝓢(ℝ, ℂ)) : Prop where
  real (t) : conj (h t) = h t
  compact : HasCompactSupport (negFTCLM h : ℝ → ℂ)

/-- The entire extension for these tests. -/
def extend (h : 𝓢(ℝ, ℂ)) (z : ℂ) : ℂ :=
  laplace (negFTCLM h) (I * z) / (2 * π)

open scoped Classical in
/-- Prime summand. -/
def term (S : Set Nat.Primes) (b : Nat.Primes × ℕ+ → ℂ) (h : 𝓢(ℝ, ℂ)) (q : Nat.Primes × ℕ+) : ℂ :=
  if q.1 ∈ S then 0 else primeWeight q * b q * negFTCLM h (primeTime q)

/-- Prime prescription on these tests. -/
def prescription (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (h : 𝓢(ℝ, ℂ)) : ℂ :=
  a * (2 * π) * (extend h (I/2) + extend h (-I/2)) -
    (↑(2 * (∑' q, term S b h q).re) : ℂ)

/-- The tempered signed measure `μ - ν` extends the prescription. -/
structure Extends (N : 𝓢(ℝ, ℂ) → ℂ) (μ ν : Measure ℝ) : Prop where
  pos : μ.HasTemperateGrowth
  neg : ν.HasTemperateGrowth
  eqn (h : 𝓢(ℝ, ℂ)) (hh : Test h) : (∫ t, h t ∂μ) - ∫ t, h t ∂ν = N h

namespace Test

variable {h : 𝓢(ℝ, ℂ)}

private lemma denom : (2 * π : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : 2 * π ≠ 0)

lemma entire (hh : Test h) : Differentiable ℂ (extend h) :=
  ((differentiable_laplace_of_compact (negFTCLM h).continuous hh.compact).comp
    (differentiable_const I |>.mul differentiable_id)).div_const _

lemma extend_real (h : 𝓢(ℝ, ℂ)) (t : ℝ) : extend h t = h t := by
  rw [extend, div_eq_iff denom, mul_comm (h t)]
  change angFTCLM (negFTCLM h) t = _
  rw [angFTCLM_negFTCLM, smul_apply, real_smul, ofReal_mul, ofReal_ofNat]

private lemma pp (hh : Test h) :
    2 * π * (extend h (I/2) + extend h (-I/2)) = pole (negFTCLM h) := by
  have e := laplaceIntegrable_of_compact (negFTCLM h).continuous hh.compact
  rw [extend, extend, ← add_div, mul_div_cancel₀ _ denom, add_comm, laplace, laplace,
    ← integral_add (e _) (e _), pole]
  apply integral_congr_ae
  filter_upwards with x
  have i₁ : I * (-I/2) * (x : ℂ) = (x : ℂ) / 2 := by
    linear_combination -(x : ℂ) / 2 * I_mul_I
  have i₂ : I * (I/2) * (x : ℂ) = -(x : ℂ) / 2 := by
    linear_combination (x : ℂ) / 2 * I_mul_I
  simp [smul_eq_mul, add_mul, i₁, i₂]

lemma finite (hh : Test h) (S : Set Nat.Primes) (b : Nat.Primes × ℕ+ → ℂ) :
    (Function.support (term S b h)).Finite := by
  apply (finite_support_comp_primeTime hh.compact).subset
  intro q hq z
  dsimp only at z
  exact hq (by rw [term, z, mul_zero, ite_self])

private lemma conjugate (hh : Test h) (x : ℝ) :
    negFTCLM h (-x) = conj (negFTCLM h x) := by
  simpa only [hh.real, negFTCLM_apply, neg_neg] using angFT_conj (⇑h) x

lemma prescription_eq (hh : Test h) (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) :
    prescription S a b h = timeKernel S a b (negFTCLM h) := by
  rw [prescription, mul_assoc, hh.pp, timeKernel, ← add_conj]
  have s : Summable (term S b h) := summable_of_hasFiniteSupport (hh.finite S b)
  have t : Summable (fun q => conj (term S b h q)) := s.map (starRingEnd ℂ) continuous_conj
  rw [conj_tsum, ← s.tsum_add t]
  congr 1
  refine tsum_congr fun q => ?_
  unfold term
  split
  · simp
  rw [hh.conjugate, map_mul, map_mul, conj_ofReal]
  ring

end Test

theorem extends_of_signed {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
    {μ ν : Measure ℝ} (p : IsSignedSpectrum S a b μ ν) :
    Extends (prescription S a b) μ ν := by
  refine ⟨p.pos, p.neg, fun h hh => ?_⟩
  have e := p.represents (negFTCLM h) ((negFTCLM h).smooth _) hh.compact
  rw [hh.prescription_eq, ← mul_right_inj' Test.denom, mul_sub, ← e,
    ← coe_angFTCLM, angFTCLM_negFTCLM, ← integral_const_mul, ← integral_const_mul]
  simp only [smul_apply, real_smul, ofReal_mul, ofReal_ofNat]

/-- Uniqueness even as a tempered distribution. -/
theorem unique (A B : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
    (agree : ∀ h, Test h → A h = B h) (h) : A h = B h := by
  obtain ⟨f, rfl⟩ := angFTEquiv.surjective h
  refine closure_minimal (t := {f | A (angFTCLM f) = B (angFTCLM f)}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (dense_hasCompactSupport f)
  intro g kg
  let φ (x : ℝ) := conj (g (-x))
  have k : HasCompactSupport φ :=
    (HasCompactSupport.comp_homeomorph kg (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))
  let g' := k.toSchwartzMap (Complex.conjCLE.contDiff.comp
    ((g.smooth _).comp contDiff_id.neg))
  let u := angFTCLM g
  let v := angFTCLM g'
  have hv (x) : v x = conj (u x) := by
    change angFT (fun y => conj (g (-y))) x = _
    rw [angFT_conj, angFT_comp_neg, neg_neg]
    rfl
  have k' (g : 𝓢(ℝ, ℂ)) (kg : HasCompactSupport (⇑g)) :
      HasCompactSupport (negFTCLM (angFTCLM g) : ℝ → ℂ) := by
    rw [negFTCLM_angFTCLM]
    exact kg.smul_left (f := fun _ => 2 * π)
  have a := agree (u + v)
    ⟨fun x => by simp [hv, add_comm], by rw [map_add]; exact (k' _ kg).add (k' g' k)⟩
  have b := agree (I • (u - v))
    ⟨fun x => by simp [hv, ← mul_neg], by
      rw [map_smul, map_sub]
      exact ((k' _ kg).sub (k' g' k)).smul_left (f := fun _ => I)⟩
  rw [map_add, map_add] at a
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_inj' I_ne_zero,
    map_sub, map_sub] at b
  change A u = B u
  linear_combination (a + b) / 2

theorem Extends.unique {N : 𝓢(ℝ, ℂ) → ℂ} {μ ν μ' ν' : Measure ℝ}
    (e : Extends N μ ν) (e' : Extends N μ' ν') : μ + ν' = μ' + ν := by
  have := e.pos
  have := e.neg
  have := e'.pos
  have := e'.neg
  refine Measure.ext_of_integral_schwartz
    (Intro.unique (integralCLM ℂ _) (integralCLM ℂ _) (fun h hh => ?_))
  change (∫ x, h x ∂(μ + ν')) = ∫ x, h x ∂(μ' + ν)
  rw [integral_add_measure h.integrable h.integrable, integral_add_measure h.integrable h.integrable]
  linear_combination e.eqn h hh - e'.eqn h hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro
