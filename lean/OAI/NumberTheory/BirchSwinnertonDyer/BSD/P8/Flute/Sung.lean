module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Parseval
import Mathlib.NumberTheory.LSeries.SumCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.ExactProof
import Mathlib.NumberTheory.EulerProduct.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series

/-!
# Cusp form L-series (entire and absolutely convergent for Re s > 3/2)

Parseval on y=1/n bounds sums of squares by O(n²), hence sums of
absolute values by O(n^(3/2)). Then use Mellin continuation.
Cf. also the use of Parseval in Lift/Rankin/Cross (P6/CAL).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Flute

open Modular CongruenceSubgroup P6.TwistMoment
open MeasureTheory UpperHalfPlane Filter
open scoped Real

variable {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℂ}
variable (hc : IsCuspForm (Gamma N) 2 f) (hq : QSeries 1 f a) (ha : a 0 = 0)

def z (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ := ⟨x + y * Complex.I, by simpa⟩

include hq ha in
lemma horizontal {y} (hy : 0 < y) :
    HasSum (fun n => (‖a n‖ * Real.exp (-2 * π * n * y)) ^ 2)
      (∫ x in Set.Ioc 0 1, ‖f (z y hy x)‖ ^ 2) := by
  have h (x : ℝ) :
      HasSum (fun n : ℕ+ => (a n * Real.exp (-2 * π * n * y)) * emono n x) (f (z y hy x)) := by
    refine ((hasSum_subtype_iff_of_support_subset
      (s := {n : ℕ | 0 < n}) ?_).mpr (hq (z y hy x))).congr_fun (fun n => ?_)
    · rw [Function.support_subset_iff]; rintro (_ | _) <;> simp [ha]
    rw [emono, Function.comp_apply, Function.Periodic.qParam, ← Complex.exp_nat_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    simp [z]
    congr 2
    linear_combination (norm := ring!) -2 * π * n * y * Complex.I_sq
  refine (hasSum_subtype_iff_of_support_subset (s := {n : ℕ | 0 < n}) ?_).mp
    ((parseval h).congr_fun (fun n => ?_))
  · rw [Function.support_subset_iff]; rintro (_ | _) <;> simp [ha]
  simp [Complex.norm_exp]
  rfl

include hc hq ha

lemma partial_bound :
    (fun n => ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] (fun n => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := hc.bound_two
  refine Asymptotics.isBigO_iff.mpr ⟨|C| / Real.exp (-2 * π), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let y := (n : ℝ)⁻¹
  have hy : 0 < y := by unfold y; positivity
  let S := Finset.Icc 1 n
  let u := Real.exp (-2 * π)
  have hu : 0 < u := Real.exp_pos _
  have hb : ∑ k ∈ S, (‖a k‖ * u) ^ 2 ≤ (C * n) ^ 2 := by
    refine le_trans ?_ ((sum_le_hasSum S (fun _ _ => sq_nonneg _)
      (horizontal hq ha hy)).trans ((le_abs_self _).trans ?_))
    · refine Finset.sum_le_sum (fun k hk => ?_)
      have hk' := (Finset.mem_Icc.mp hk).2
      gcongr
      apply Real.exp_le_exp.mpr
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hk') (by nlinarith [Real.pi_pos])
    · conv_rhs => rw [← mul_one ((C * n) ^ 2), ← (show volume.real (Set.Ioc (0 : ℝ) 1) = 1 by simp)]
      rw [← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      intro x _
      rw [Real.norm_eq_abs, abs_sq]
      gcongr
      rw [← div_inv_eq_mul, le_div_iff₀ hy]
      simpa [show (z y hy x).im = y by simp [z]] using hC (z y hy x)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (fun k => ‖a k‖ * u)
  simp [← Finset.sum_mul, S] at cs
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow]
  refine cs.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  rw [mul_pow |C|, sq_abs, Real.norm_eq_abs, sq_abs, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact le_of_eq (by ring)

theorem wave :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasSum (fun n => a n / (n : ℂ) ^ s) (F s) := by
  refine ⟨_, ?_, fun s hs => hq.hasSum_plumb ha (by linarith) ?_⟩
  · refine Differentiable.mul ?_ hc.diff_mellin_plumb
    simp only [div_eq_mul_inv]
    refine Differentiable.mul ?_ Complex.differentiable_one_div_Gamma
    apply Differentiable.cpow (by fun_prop) (by fun_prop)
    intro s
    left
    simp [Real.pi_pos]
  · have h := LSeriesSummable_of_sum_norm_bigO (partial_bound hc hq ha) (by norm_num) hs
    exact h.congr (fun n => by rw [LSeries.term_def₀ ha, Complex.cpow_neg, div_eq_mul_inv])

end BSD.P8.Flute

/-!
## Invariance of order under finitely many changed Euler factors
-/

namespace BSD.P8.Flute
open BSDSpec.Abelian Filter
open scoped Topology

variable {g F : ℂ → ℂ} {d e : Nat.Primes → ℂ}

lemma change_finitely {a b : ℂ} (hd : HasProd (fun p => (d p)⁻¹) a)
    (he : HasProd (fun p => (e p)⁻¹) b) (S : Finset Nat.Primes)
    (nd : ∀ p ∈ S, d p ≠ 0) (ne : ∀ p ∈ S, e p ≠ 0)
    (eq : ∀ p ∉ S, d p = e p) :
    a * ∏ p ∈ S, d p = b * ∏ p ∈ S, e p := by
  have h (f : Nat.Primes → ℂ) : HasProd (fun p => if p ∈ S then f p else 1) (∏ p ∈ S, f p) := by
    simpa using (hasProd_prod_of_ne_finset_one (s := S)
      (f := fun p => if p ∈ S then f p else 1) (fun _ hp => _root_.ite_eq_right hp))
  refine (hd.mul (h d)).unique ((he.mul (h e)).congr_fun (fun p => ?_))
  split
  · rw [inv_mul_cancel₀ (nd p ‹_›), inv_mul_cancel₀ (ne p ‹_›)]
  · rw [eq p ‹_›]

abbrev bank := {s : ℂ | 1 < s.re ∨ s = 1}

lemma extends_one (hf : AnalyticOnNhd ℂ F bank) (hg : AnalyticOnNhd ℂ g bank)
    (h : ∀ s : ℂ, 3 / 2 < s.re → F s = g s) : F =ᶠ[𝓝 1] g := by
  let U := {s : ℂ | 1 < s.re}
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reCLM.isLinear 1).isPreconnected
  have sub : U ⊆ bank := fun _ hs => .inl hs
  have he : Set.EqOn F g U :=
    (hf.mono sub).eqOn_of_preconnected_of_eventuallyEq (hg.mono sub) hc
      (show (2 : ℂ) ∈ U by norm_num [U])
      ((Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 3 / 2 < (2 : ℂ).re by norm_num))).mono h)
  have h1 : 1 ∈ bank := .inr rfl
  apply ((hf 1 h1).frequently_eq_iff_eventually_eq (hg 1 h1)).mp
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [ContinuousWithinAt] using
        Complex.continuous_ofReal.continuousAt.continuousWithinAt (x := 1) (s := Set.Ioi 1)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    simpa using hx.ne'
  apply t.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact he (show (x : ℂ) ∈ U from hx)

abbrev v : Nat.Primes ≃ FinitePrime ℚ := FPlace.equivPrime (K := ℚ)
lemma qv (p) : q (v p) = p.val := FPlace.q_eq (ratPlace p) |>.symm

open Polynomial

theorem shift (hF : Differentiable ℂ F) (S : Finset Nat.Primes)
    (den : Nat.Primes → ℂ → ℂ)
    (hd : ∀ p, Differentiable ℂ (den p))
    (prod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p => (den p s)⁻¹) (F s) ∧ ∀ p, den p s ≠ 0)
    (nz : ∀ p ∈ S, den p 1 ≠ 0)
    {D : EulerProduct ℚ} {r : ℕ} {c : ℂ}
    (conv : D.Converges) (lead : D.HasLeading r c) (ok : ∀ w, D.factor w 1 ≠ 0)
    (match_ : ∀ p ∉ S, ∀ w, q w = p.val → ∀ s : ℂ,
      den p s = (D w).eval ((p.val : ℂ) ^ (-s))) :
    analyticOrderAt F 1 = r := by
  obtain ⟨g, hg, hgD, _, hr, _⟩ := lead
  let e (p : Nat.Primes) (s : ℂ) := (D (v p)).eval ((q (v p) : ℂ) ^ (-s))
  have de (p) : Differentiable ℂ (e p) := by
    unfold e
    simp_rw [qv]
    refine (D _).differentiable.comp (f := fun s : ℂ => (p.val : ℂ) ^ (-s)) ?_
    apply Differentiable.cpow (by fun_prop) (by fun_prop)
    intro s
    left
    simpa using p.prop.pos
  let l (s) := ∏ p ∈ S, den p s
  let k (s) := ∏ p ∈ S, e p s
  have dl : Differentiable ℂ l := by unfold l; fun_prop
  have dk : Differentiable ℂ k := by unfold k; fun_prop
  have E : F * l =ᶠ[𝓝 1] g * k := by
    refine extends_one (fun s _ => (hF.analyticAt s).mul (dl.analyticAt s))
      (hg.mul (fun s _ => dk.analyticAt s)) (fun s hs => ?_)
    obtain ⟨hw, _, hw'⟩ := conv s hs
    rw [Pi.mul_apply, Pi.mul_apply, hgD s hs]
    obtain ⟨hx, hx'⟩ := prod s hs
    have hw'' := v.hasProd_iff.mpr hw'
    refine change_finitely hx (e := (e · s)) hw'' S (fun p _ => hx' p)
      (fun p _ => mt inv_eq_zero.mpr (hw (v p))) ?_
    intro p hp
    unfold e
    rw [match_ p hp _ (qv p), qv]
  rw [← hr]
  have h := analyticOrderAt_congr E
  rw [analyticOrderAt_mul (hF.analyticAt _) (dl.analyticAt _),
    analyticOrderAt_mul (hg _ (.inr rfl)) (dk.analyticAt _),
    (dl.analyticAt _).analyticOrderAt_eq_zero.mpr (Finset.prod_ne_zero_iff.mpr nz),
    (dk.analyticAt _).analyticOrderAt_eq_zero.mpr
      (Finset.prod_ne_zero_iff.mpr (fun p _ => mt inv_eq_zero.mpr (ok (v p)))),
    add_zero, add_zero] at h
  exact h

end BSD.P8.Flute

namespace BSD.P8.Flute
open UpperHalfPlane Modular CongruenceSubgroup BSDSpec.Abelian Polynomial

variable {N : ℕ} {η : DirichletCharacter ℂ N} {a : ℕ → ℂ}

def Recurs (η : DirichletCharacter ℂ N) (a : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, a p * a n =
    a (p * n) + if p ∣ n then p * η p * a (n / p) else 0

lemma recurrence (ha0 : a 0 = 0) (ha1 : a 1 = 1) (h : Recurs η a) (m n : ℕ)
    (hc : m.Coprime n) : a (m * n) = a m * a n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m = 0
    · simp [z, ha0]
    by_cases o : m = 1
    · simp [o, ha1]
    obtain ⟨p, pp, k, rfl⟩ := Nat.exists_prime_and_dvd o
    obtain ⟨hp, hk⟩ := Nat.coprime_mul_iff_left.mp hc
    have lk : k < p * k := by
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul z))
    have eq x := eq_sub_of_add_eq (h p pp x).symm
    rw [eq k, mul_assoc, eq, ih _ lk hk]
    by_cases dvd : p ∣ k
    · rw [_root_.ite_eq_left (dvd_mul_of_dvd_left dvd _), _root_.ite_eq_left dvd,
        mul_comm k n, Nat.mul_div_assoc _ dvd, mul_comm n, ih _ ((Nat.div_le_self ..).trans_lt lk)
          (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd dvd) hk)]
      ring
    · rw [_root_.ite_eq_right (fun h' => dvd (hp.dvd_of_dvd_mul_right h')), _root_.ite_eq_right dvd]
      ring

lemma reciprocate {f : ℕ → ℂ} {x y : ℂ} (hf : Summable f)
    (h0 : f 0 = 1) (h1 : f 1 = x) (h : ∀ n, f (n + 2) = x * f (n + 1) - y * f n) :
    (∑' n, f n) * (1 - x + y) = 1 := by
  have hf' := (summable_nat_add_iff 1).mpr hf
  have e := hf.tsum_eq_zero_add
  have d : ∑' n, f (n + 1) = x + (x * ∑' n, f (n + 1) - y * ∑' n, f n) := by
    conv_lhs => rw [hf'.tsum_eq_zero_add]
    simp_rw [show ∀ n, f (n + 1 + 1) = _ from h]
    rw [(hf'.mul_left _).tsum_sub (hf.mul_left _), tsum_mul_left, tsum_mul_left, h1]
  rw [h0] at e
  linear_combination (1 - x) * e + d

def chan (η : DirichletCharacter ℂ N) (a : ℕ → ℂ) (p : Nat.Primes) (s : ℂ) :=
  1 - a p * ((p.val : ℂ) ^ (-s)) + p.val * η p.val * (((p.val : ℂ) ^ (-s)) ^ 2)

lemma product (ha0 : a 0 = 0) (ha1 : a 1 = 1) (h : Recurs η a) {s z : ℂ}
    (hf : HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) z) :
    HasProd (fun p => (chan η a p s)⁻¹) z ∧ ∀ p, chan η a p s ≠ 0 := by
  let f (n) := a n * (n : ℂ) ^ (-s)
  have hf : HasSum f z := hf.congr_fun (fun n => by simp [f, Complex.cpow_neg, div_eq_mul_inv])
  have hm {m n : ℕ} (hc : m.Coprime n) : f (m * n) = f m * f n := by
    unfold f
    rw [recurrence ha0 ha1 h _ _ hc, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have reci (p : Nat.Primes) : (∑' k : ℕ, f (p.val ^ k)) * chan η a p s = 1 := by
    refine reciprocate (hf.summable.comp_injective (pow_right_strictMono₀ p.prop.one_lt).injective)
      (by simp [f, ha1]) (by simp [f]) (fun k => ?_)
    dsimp only [Function.comp_apply, f]
    rw [pow_succ' p.val (k + 1), eq_sub_of_add_eq (h _ p.prop _).symm,
      pow_succ' p.val k, _root_.ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ p.prop.pos]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  refine ⟨?_, fun p => right_ne_zero_of_mul ((reci p).symm ▸ one_ne_zero)⟩
  rw [← hf.tsum_eq]
  exact (EulerProduct.eulerProduct_hasProd (by simp [f, ha1]) hm hf.summable.norm
    (by simp [f, ha0])).congr_fun (fun p => (eq_inv_of_mul_eq_one_left (reci p)).symm)

lemma reverse_eval (x y z : ℂ) (hz : z ≠ 0) :
    1 - x * z + y * z ^ 2 = (X ^ 2 - C x * X + C y).reverse.eval z := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ (X ^ 2 - C x * X + C y)
  have deg : (X ^ 2 - C x * X + C y).natDegree = 2 := by
    simpa [sub_eq_add_neg] using natDegree_quadratic (a := 1) (b := -x) (c := y) one_ne_zero
  rw [invOf_eq_inv, inv_inv, deg, eval₂_id, eval₂_id, eval_add, eval_sub, eval_pow, eval_X,
    eval_mul, eval_C, eval_C, eval_X] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (inv_ne_zero hz))
  rw [h]
  field_simp

/-- Classical series conclusion. -/
public theorem sung [NeZero N] (eigen : BSDSpec.P8.Flute.Eigen a η)
    {D : EulerProduct ℚ} {r : ℕ} {c : ℂ}
    (conv : D.Converges) (lead : D.HasLeading r c) (ok : ∀ w, D.factor w 1 ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ w, q w = p → D w =
      (X ^ 2 - C (a p) * X + C (p * η p)).reverse) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (F s)) ∧
      analyticOrderAt F 1 = r := by
  obtain ⟨f, hq', _, ha, h⟩ := eigen
  change QSeries 1 f a at hq'
  have hf := (IsCuspForm.of_cuspForm f).mono (gamma_le_gamma1 N)
  have zero : a 0 = 0 := tendsto_nhds_unique (hq'.limit zero_lt_one)
    (CuspFormClass.zero_at_infty hf.toCuspForm)
  obtain ⟨F, dF, series⟩ := wave hf hq' zero
  let S := N.primeFactors.preimage (fun p : Nat.Primes => p.val) Subtype.val_injective.injOn
  have bad (p) : p ∈ S ↔ p.val ∣ N := by
    simp [S, Nat.mem_primeFactors, p.prop, NeZero.ne]
  refine ⟨F, dF, series, shift dF S (chan η a) ?_ (fun s hs => product zero ha h (series s hs))
    ?_ conv lead ok ?_⟩
  · intro p
    have dc : Differentiable ℂ (fun s : ℂ => (p.val : ℂ) ^ (-s)) := by
      apply Differentiable.cpow (by fun_prop) (by fun_prop)
      intro s
      left
      simpa using p.prop.pos
    unfold chan
    exact ((differentiable_const _).sub (dc.const_mul _)).add ((dc.pow 2).const_mul _)
  · intro p hp contra
    have ηp : η p.val = 0 :=
      MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime, p.prop.coprime_iff_not_dvd]
                                exact not_not.mpr ((bad p).mp hp))
    have nz : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have ap : a p = p.val := by
      simp only [chan, ηp, mul_zero, zero_mul, add_zero, Complex.cpow_neg, Complex.cpow_one,
        ← div_eq_mul_inv] at contra
      simpa using (div_eq_iff nz).mp (sub_eq_zero.mp contra).symm
    apply Honda.no_p p hf hq' ha
    intro n
    simpa [ap, ηp] using (h p p.prop n).symm
  · intro p hp w hw s
    rw [good p p.prop (mt (bad p).mpr hp) w hw]
    apply reverse_eval
    exact Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast p.prop.ne_zero))

end BSD.P8.Flute

end OAI.NumberTheory.BirchSwinnertonDyer
