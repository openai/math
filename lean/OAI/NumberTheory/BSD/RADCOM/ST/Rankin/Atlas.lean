module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Euler
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Atlas weak Rankin bound
-/

noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped UpperHalfPlane
open AddCircle

namespace OAI.NumberTheory.BSD.RADCOM.ST.Rankin



private lemma bessel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℕ → E} (hv : Orthonormal ℂ v) {a : ℕ → ℂ} {x : E}
    (hs : HasSum (fun n => a n • v n) x) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have e (n : ℕ) : inner ℂ (v n) x = a n := by
    apply tendsto_nhds_unique ((innerSL ℂ (v n)).continuous.continuousAt.tendsto.comp hs)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with t ht
    exact (hv.inner_right_sum a (ht (Finset.mem_singleton_self n))).symm
  simpa only [e] using hv.sum_inner_products_le (s := s) x

private lemma circle_bessel {a : ℕ → ℂ} {F : C(AddCircle (1 : ℝ), ℂ)}
    (hs : HasSum (fun n : ℕ => a n • fourier n) F) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  let L := ContinuousMap.toLp (E := ℂ) (α := AddCircle (1 : ℝ)) 2 haarAddCircle ℂ
  have hL : ‖L‖ ≤ 1 := by
    apply le_trans (ContinuousMap.toLp_norm_le _)
    simp [measureUnivNNReal]
  have hs' := L.hasSum hs
  simp only [map_smul] at hs'
  apply le_trans (bessel (orthonormal_fourier.comp _ Nat.cast_injective) hs' s)
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((L.le_opNorm F).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) _

open Real

private def point {y : ℝ} (hy : 0 < y) (x : ℝ) : ℍ := ⟨⟨x,y⟩,hy⟩

private def damp (y : ℝ) (n : ℕ) := exp (-2 * π * y * n)

private lemma q_pow {y : ℝ} (hy : 0 < y) (x : ℝ) (n : ℕ) :
    Function.Periodic.qParam 1 (point hy x) ^ n =
      damp y n * fourier n (x : AddCircle (1 : ℝ)) := by
  have e : (point hy x : ℂ) = x + y * Complex.I := by
    apply Complex.ext <;> simp [point]
  rw [e, Function.Periodic.qParam, ← Complex.exp_nat_mul, fourier_coe_apply, damp]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  linear_combination 2 * (π : ℂ) * (y : ℂ) * (n : ℂ) * Complex.I_sq

private lemma score_bound {b : ℕ → ℂ} {f : ℍ → ℂ} (hf : Score f b)
    {y : ℝ} (hy : 0 < y) {D : ℝ} (h : ∀ x, ‖f (point hy x)‖ ≤ D) (s : Finset ℕ) :
    ∑ n ∈ s, ‖b n * damp y n‖ ^ 2 ≤ D ^ 2 := by
  let a n : ℂ := b n * damp y n
  have series (x : ℝ) : HasSum (fun n => a n * fourier n (x : AddCircle (1 : ℝ)))
      (f (point hy x)) := by
    simpa only [a, q_pow, ← mul_assoc] using hf (point hy x)
  have ha : Summable a := by simpa using (series 0).summable
  have hs : Summable (fun n : ℕ => a n • (fourier n : C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using ha.norm
  obtain ⟨F,hF⟩ := hs
  apply le_trans (circle_bessel hF s)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [F.norm_le ((norm_nonneg _).trans (h 0))]
  intro t
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ t
  have e : F x = f (point hy x) :=
    (ContinuousMap.hasSum_apply hF (x : AddCircle (1 : ℝ))).unique (series x)
  exact e.symm ▸ h x

private def number (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

private lemma dvd_number (p : Nat.Primes) (s : Finset Nat.Primes) :
    p.val ∣ number s ↔ p ∈ s := by
  rw [number, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hd⟩
    rwa [show p = q from Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd)]
  · exact fun hp => ⟨p,hp,dvd_rfl⟩

private lemma number_inj : Function.Injective number := by
  intro s t h
  exact Finset.ext fun p => by rw [← dvd_number, ← dvd_number, h]

variable (A : Atlas)

private lemma coeff_number (s : Finset Nat.Primes) :
    A.coeff (number s) = ∏ p ∈ s, A.trace p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [number, A.coeff_one]
  | @insert p s hp ih =>
    have cop : Nat.Coprime p.val (number s) := by
      rwa [p.property.coprime_iff_not_dvd, dvd_number]
    rw [show number (insert p s) = p.val * number s from Finset.prod_insert hp,
      Finset.prod_insert hp, A.coeff_mul cop, A.coeff_prime, ih]

private lemma weight_product (s : Finset Nat.Primes) :
    ∏ p ∈ s, ((A.trace p : ℝ) / p.val)^2 =
      ((A.coeff (number s) : ℝ) / number s)^2 := by
  rw [coeff_number, number, Finset.prod_pow, Finset.prod_div_distrib]
  push_cast
  rfl

private def K := exp (-2 * π * exp 1)

private lemma weighted_le_damped {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : (n : ℝ) ∈ Ico x (exp 1 * x)) (a : ℤ) :
    (x*K)^2 * ((a : ℝ)/n)^2 ≤ ‖(a : ℂ) * damp x⁻¹ n‖^2 := by
  have hk : K ≤ damp x⁻¹ n := by
    unfold K damp
    rw [mul_assoc (-2 * π), exp_le_exp]
    exact mul_le_mul_of_nonpos_left
      (by rw [inv_mul_eq_div, div_le_iff₀ hx]; exact hn.2.le)
      (by linarith [Real.pi_pos])
  have hd : 0 < damp x⁻¹ n := exp_pos _
  have hK : 0 < K := exp_pos _
  have hn0 := hx.trans_le hn.1
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ ((n : ℝ) * damp x⁻¹ n)^2 * ((a : ℝ)/n)^2 := by gcongr; exact hn.1
    _ = _ := by
      rw [mul_pow |(a : ℝ)|, sq_abs]
      field_simp

private lemma band (h : A.Strong) :
    Band (fun p => ((A.trace p : ℝ) / p.val)^2) := by
  obtain ⟨N,hN⟩ := h
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f,hf,-⟩ := hN.cusp
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
  have hK : 0 < K := exp_pos _
  refine ⟨(C/K)^2, ?_⟩
  intro x hx W hW
  have hy := inv_pos.mpr hx
  have hb (t) : ‖f (point hy t)‖ ≤ C*x := by
    simpa [point] using hC (point hy t)
  apply le_of_mul_le_mul_left _ (show 0 < (x*K)^2 by positivity)
  rw [show (x*K)^2 * (C/K)^2 = (C*x)^2 by field_simp]
  apply le_trans _ (score_bound hf hy hb (W.image number))
  rw [Finset.mul_sum, Finset.sum_image number_inj.injOn]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [weight_product]
  apply weighted_le_damped hx
  simpa [number] using hW s hs

public theorem rankinBound_of_atlas (h : A.Strong) (a : Nat.Primes → ℤ)
    (he : ∀ᶠ p in cofinite, a p = A.trace p) : RankinBound a :=
  rankinBound_congr (rankinBound_of_band _ (band A h)) he

end OAI.NumberTheory.BSD.RADCOM.ST.Rankin
