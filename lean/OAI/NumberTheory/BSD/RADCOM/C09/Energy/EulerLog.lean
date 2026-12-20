module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
public import OAI.NumberTheory.RankCircuits.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Elliptic log derivative from the actual Euler product

Use the atlas polynomial at every prime, including bad primes.
Compare RankCircuits.Analytic.HW.Euler, which used a series omitting
finitely many primes.
-/

noncomputable section

open Filter
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.DirSeries OAI.NumberTheory.RankCircuits.XL.Classic
open Complex
open scoped Topology ComplexConjugate

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy.Elliptic

/-- Normalized roots of an atlas Euler factor. -/
structure Roots (A : Atlas) (p : Nat.Primes) where
  α : ℂ
  β : ℂ
  add : α + β = A.trace p / (Real.sqrt p.val)
  mul : α * β = A.det p / (p.val : ℂ)
  norm_α : ‖α‖ ≤ 1
  norm_β : ‖β‖ ≤ 1
  im (k : ℕ) : (α^k + β^k).im = 0

lemma roots (A : Atlas) (p : Nat.Primes) : Nonempty (Roots A p) := by
  let t : ℝ := A.trace p / Real.sqrt p.val
  have et : (t:ℂ) = A.trace p / (Real.sqrt p.val) := by unfold t; push_cast; rfl
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hs : 1 ≤ Real.sqrt p.val := (Real.one_le_sqrt).mpr hp
  by_cases h : A.good p
  · have ht : t^2 ≤ 4 := by
      unfold t
      rw [div_pow, Real.sq_sqrt (by positivity),
        div_le_iff₀ (by positivity)]
      exact_mod_cast A.hasse p

    let z : ℂ := ⟨t/2, Real.sqrt (1-(t/2)^2)⟩
    have hz : normSq z = 1 := by
      rw [normSq_apply, ← sq, ← sq, Real.sq_sqrt (by nlinarith : 0 ≤ 1-(t/2)^2)]
      dsimp [z]; ring
    have hzn : ‖z‖ ≤ 1 := by nlinarith [Complex.sq_norm z]
    refine ⟨z, conj z, ?_, ?_, hzn, by simpa, ?_⟩
    · rw [← et]
      apply Complex.ext <;> simp [z]
    · rw [mul_conj, hz, Atlas.det, ite_eq_left h]
      push_cast
      rw [div_self (by exact_mod_cast p.property.pos.ne')]
    · intro k
      rw [← map_pow, add_im, conj_im, add_neg_cancel]
  · refine ⟨t, 0, by rw [add_zero, et], ?_, ?_, by simp, ?_⟩
    · simp [Atlas.det, h]
    · unfold t
      rw [norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by positivity : 0 < Real.sqrt p.val),
          div_le_iff₀ (by positivity), one_mul]
      exact le_trans (by exact_mod_cast A.bad p h) hs
    · intro k
      rw [← ofReal_pow, ← ofReal_zero, ← ofReal_pow, ← ofReal_add]
      rfl


variable {A : Atlas} (r : ∀ p, Roots A p)

def table : Table where
  a q := ((r q.p).α^q.k + (r q.p).β^q.k).re
  bound q := by
    apply (abs_re_le_norm _).trans
    apply (norm_add_le ..).trans
    rw [norm_pow, norm_pow, show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (pow_le_one₀ (norm_nonneg _) (r _).norm_α)
      (pow_le_one₀ (norm_nonneg _) (r _).norm_β)

lemma a_eq (p : Nat.Primes) (k : ℕ+) :
    ((table r).a (p,k) : ℂ) = (r p).α^k.val + (r p).β^k.val :=
  Complex.ext rfl ((r p).im _).symm

lemma agrees {tr : Nat.Primes → ℤ} (h : tr =ᶠ[cofinite] A.trace) :
    Agrees (table r) (pairTrace tr) := by
  filter_upwards [h, A.often] with p he hp j hj
  have hm : (r p).α*(r p).β = 1 := by
    rw [(r p).mul, Atlas.det, ite_eq_left hp]
    push_cast
    exact div_self (by exact_mod_cast p.property.pos.ne')
  apply ofReal_injective
  rw [a_eq, pairTrace, he]
  have h₁ : 0 < j.val := j.property
  rcases (show j.val = 1 ∨ j.val = 2 by clear * - hj h₁; omega) with e|e
  · simp [e, (r p).add]
  · simp only [e, OfNat.ofNat_ne_one, ↓reduceIte]
    push_cast
    rw [← (r p).add]
    linear_combination -2*hm


/-- Attenuation so `jac p s = sqrt(p) * p^(-(s+1))`. -/
def jac (p : Nat.Primes) (s : ℂ) := exp (-(s+1/2)*logPrime p)

lemma jac_lt (p : Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * jac p s‖ < 1 := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt ?_
  rw [jac, norm_exp, Real.exp_lt_one_iff, mul_re, ofReal_im, ofReal_re, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos (by simp; linarith) (logPrime_pos p)

lemma jac_eq (p : Nat.Primes) (s : ℂ) :
    jac p s = Real.sqrt p.val * (p.val:ℂ)^(-(s+1)) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hs : Real.sqrt p.val = Real.exp (logPrime p * (1/2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; rfl
  rw [jac, cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), hs, ofReal_exp, ← exp_add,
    ofReal_mul, show log (p.val:ℂ) = logPrime p by
      rw [logPrime, ofReal_log hp.le, ofReal_natCast]]
  push_cast
  congr 1
  ring


open Polynomial in
lemma poly (p : Nat.Primes) (s : ℂ) :
    (A.poly p).eval₂ (Int.castRingHom ℂ) ((p.val:ℂ)^(-(s+1))) =
      (1-(r p).α * jac p s) * (1-(r p).β * jac p s) := by
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.pos.ne'
  have hs : (Real.sqrt p.val:ℂ)^2 = (p.val:ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (p.val:ℝ))
  have hs' : (Real.sqrt p.val:ℂ) ≠ 0 := pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hs ▸ hp)
  calc
    _ = 1 - ((r p).α + (r p).β) * jac p s + ((r p).α * (r p).β) * jac p s ^ 2 := by
      rw [(r p).add, (r p).mul, jac_eq, mul_pow, hs, ← mul_assoc,
        div_mul_cancel₀ _ hs', ← mul_assoc (_ / (p.val:ℂ)), div_mul_cancel₀ _ hp]
      simp only [Atlas.poly, eval₂_pow, eval₂_mul, eval₂_C, eval₂_add, eval₂_sub,
        eval₂_one, eval₂_X]
      rfl
    _ = _ := by ring

lemma logsum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z^k.val / k.val) (-log (1-z)) := by
  -- As in RankCircuits.Analytic.HW.Euler
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ+ => k.val)
    Subtype.val_injective ?_).mpr (hasSum_taylorSeries_neg_log hz)
  rintro (_|n) hn
  · simp
  · exact False.elim (hn ⟨⟨_, n.succ_pos⟩, rfl⟩)


variable {E : WeierstrassCurve ℚ}
  (he : ∀ p : Nat.Primes,
    let : Fact (Nat.Prime p.val) := ⟨p.property⟩
    (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p)

include he in
lemma local_eq (p : Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) :
    localFactor E (s+1) p =
      exp (∑' k, term (table r).coeff (s+1/2) (p,k)) := by
  have ha := jac_lt p hs (r p).norm_α
  have hb := jac_lt p hs (r p).norm_β
  have hn {z : ℂ} (h : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h)
  unfold localFactor
  dsimp only
  specialize he p
  rw [he, poly r,
    (logsum ha |>.add (logsum hb) |>.congr_fun (g := fun k => term (table r).coeff
      (s+1/2) (p,k)) ?_).tsum_eq, exp_add, exp_neg, exp_neg,
    exp_log (hn ha), exp_log (hn hb), mul_inv]
  intro k
  rw [term, Table.coeff, a_eq, show PP.y (p,k) = k.val * logPrime p from rfl,
    ofReal_mul, ofReal_natCast,
    show -(s+1/2)*((k.val:ℂ)*logPrime p) = k.val*(-(s+1/2)*logPrime p) by ring,
    exp_nat_mul, jac, mul_pow, mul_pow, show PP.k (p,k) = k.val from rfl]
  ring


variable {L : ℂ → ℂ}

include he in
lemma euler (h : Euler E L) {s : ℂ} (hs : 1/2 < s.re) :
    L (s+1) = exp (total (table r).coeff (s+1/2)) := by
  apply (h _ (by simp; linarith : 3/2 < (s+1).re)).unique
  have ha := ((table r).coeff_abs (show 1 < (s+1/2).re by simp; linarith)).sum
  rw [total, ha.tsum_prod]
  unfold HasProd
  simp_rw [local_eq r he _ hs, ← exp_sum]
  exact (continuous_exp.tendsto _).comp ha.prod.hasSum

include he in
public theorem logarithm (h : Euler E L)
    {tr : Nat.Primes → ℤ} (ht : tr =ᶠ[cofinite] A.trace) :
    ∃ T : Table, Agrees T (pairTrace tr) ∧
      ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s := by
  let r := fun p => (roots A p).some
  refine ⟨table r, agrees r ht, fun s hs => ?_⟩
  have hh := euler r he h hs
  have hne : L (s+1) ≠ 0 := hh.trans_ne (exp_ne_zero _)
  refine ⟨hne, ?_⟩
  obtain ⟨u,hu,hu'⟩ := exists_between (show 1 < (s+1/2).re by simp; linarith)
  have hd : HasDerivAt (fun z => total (table r).coeff (z+1/2)) (-(table r).tone s) s := by
    simpa only [Table.tone, mul_one] using! (((table r).coeff_abs hu).hasDerivAt hu').comp s
      ((hasDerivAt_id' s).add_const _)
  have hd' : HasDerivAt (fun z => L (z+1))
      (exp (total (table r).coeff (s+1/2)) * (-(table r).tone s)) s := by
    refine hd.cexp.congr_of_eventuallyEq ?_
    filter_upwards [(half_open _).mem_nhds hs] with z hz using euler r he h hz
  rw [logDeriv_apply, ← deriv_comp_add_const, hd'.deriv, ← hh, mul_div_cancel_left₀ _ hne]

end OAI.NumberTheory.BSD.RADCOM.C09.Energy.Elliptic
