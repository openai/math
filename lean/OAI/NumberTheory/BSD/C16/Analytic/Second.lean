module

public import OAI.NumberTheory.BSD.C16.Analytic.Curve
import Mathlib.NumberTheory.ModularForms.Bounds
import OAI.NumberTheory.RankCircuits.Cash

/-!
Second-moment deficit from modularity (no Sato-Tate needed).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic.CurveForm

open RankCircuits
open RankCircuits.EC (Geo)
open RankCircuits.XL.Classic
open UpperHalfPlane CongruenceSubgroup
open Finset Filter Topology
open scoped Real

variable {E : Geo} {N : ℕ} [NeZero N] (F : CurveForm E N)

section Parseval

open Complex MeasureTheory
open scoped ComplexConjugate


def wave (n : ℕ) (x : ℝ) := exp (n * ((2:ℂ)*π*Complex.I) * x)

@[fun_prop]
lemma wave_cont (n : ℕ) : Continuous (wave n) := by unfold wave; fun_prop

lemma wave_norm (n : ℕ) (x : ℝ) : ‖wave n x‖ = 1 := by
  simp [wave,norm_exp]

lemma cross (n m : ℕ) :
    ∫ x in (0:ℝ)..1, wave n x * conj (wave m x) = if m = n then 1 else 0 := by
  have eq x : wave n x * conj (wave m x) = exp (((n:ℂ)-m) * ((2:ℂ)*π*Complex.I)*x) := by
    rw [wave,wave, ← exp_conj, ← exp_add]
    congr 1
    simp [map_ofNat]
    ring
  simp_rw [eq]
  split
  · rename_i h; simp [h]
  · rename_i h
    rw [integral_exp_mul_complex]
    · rw [ofReal_one,mul_one,sub_mul,exp_sub,exp_nat_mul_two_pi_mul_I,
        exp_nat_mul_two_pi_mul_I]
      simp
    · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) (by simp [Real.pi_ne_zero])

lemma bessel_aux (a : ℕ → ℂ) (s : Finset ℕ) {C : ℝ}
    (h : ∀ x, ‖∑ n ∈ s, a n * wave n x‖ ≤ C) : ∑ n ∈ s, ‖a n‖^2 ≤ C^2 := by
  let g (x : ℝ) := ∑ n ∈ s, a n * wave n x
  have eq : ∫ x in (0:ℝ)..1, g x * conj (g x) = (↑(∑ n ∈ s, ‖a n‖^2) : ℂ) := by
    simp only [g, map_sum, sum_mul, mul_sum, map_mul, ofReal_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [mul_mul_mul_comm _ _ (conj (a n)),
          intervalIntegral.integral_const_mul, cross, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq _ _, ite_eq_left hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) ..
    · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) ..
  have nn : 0 ≤ ∑ n ∈ s, ‖a n‖^2 := by positivity
  rw [← Complex.norm_of_nonneg nn, ← eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C^2) ?_).trans (by simp)
  intro x _
  rw [norm_mul,norm_conj, ← sq]
  gcongr
  exact h x

lemma bessel (a : ℕ → ℂ) (f : ℝ → ℂ) (s : Finset ℕ) (C : ℝ)
    (h : ∀ x, HasSum (fun n => a n * wave n x) (f x)) (bound : ∀ x, ‖f x‖ ≤ C) :
    ∑ n ∈ s, ‖a n‖^2 ≤ C^2 := by
  have u := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum
    (f := fun n x => a n * wave n x) (h 0).summable.norm
    (by simp [wave_norm]))
  have ht : Tendsto (fun ε => (C + ε)^2) (𝓝[>] 0) (𝓝 (C^2)) := by
    have h : Tendsto (fun ε => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((tendsto_const_nhds (x := C)).add h).pow 2
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t,hst,ht⟩ := ((eventually_ge_atTop s).and (u ε hε)).exists
  refine (sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => sq_nonneg _)).trans ?_
  apply bessel_aux
  intro x
  have d := ht x
  rw [(h x).tsum_eq] at d
  simpa using (dist_triangle 0 (f x) (∑ n ∈ t, a n * wave n x)).trans
      (add_le_add (by simpa using bound x : dist 0 (f x) ≤ C) d.le)

def square (n : ℕ) := (F.A.coeff n : ℝ)^2

lemma partial_bound : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
    ∑ n ∈ range (M+1), F.square n ≤ C * M^2 := by
  obtain ⟨B,hB⟩ := CuspFormClass.exists_bound F.f
  norm_num at hB
  refine ⟨(B^2+1)*Real.exp (4*π), by positivity, fun M => ?_⟩
  rcases eq_or_ne M 0 with rfl|hM
  · simp [square]
  have hM : 0 < (M : ℝ) := by positivity
  let z (x : ℝ) : ℍ := ⟨⟨x, (M : ℝ)⁻¹⟩, by change 0 < (M : ℝ)⁻¹; positivity⟩
  let a (n : ℕ) := F.A.tune n * (Real.exp (-2*π/M*n) : ℂ)
  have h (x : ℝ) : HasSum (fun n => a n * wave n x) (F.f (z x)) := by
    refine (F.score (z x)).congr_fun fun n => ?_
    rw [Function.Periodic.qParam, ← exp_nat_mul]
    dsimp only [a]
    rw [mul_assoc, wave, ofReal_exp, ← exp_add,
      show (z x : ℂ) = x + (↑((M:ℝ)⁻¹)) * Complex.I from (z x).re_add_im.symm]
    push_cast
    congr 2
    linear_combination -(n * (2 * π) / M) * Complex.I_sq
  have hf (x : ℝ) : ‖F.f (z x)‖ ≤ B * M :=
    (hB _).trans (by change B / ((M:ℝ)⁻¹) ≤ _; simp)
  calc
    _ ≤ (∑ n ∈ range (M+1), ‖a n‖^2) * Real.exp (4*π) := by
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      have hn' : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn)
      dsimp only [a, Atlas.tune, square]
      rw [norm_mul,mul_pow,Complex.norm_intCast, sq_abs,Complex.norm_of_nonneg
        (Real.exp_pos _).le, mul_assoc,sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
      apply le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      cash only [hn',hM,Real.pi_pos]
    _ ≤ (B*M)^2 * Real.exp (4*π) := mul_le_mul_of_nonneg_right
      (bessel a _ _ _ h hf) (Real.exp_pos _).le
    _ ≤ _ := by cash only [Real.exp_pos (4*π)]

end Parseval

lemma abel {ι : Type*} [LinearOrder ι] (s : Finset ι) (a w : ι → ℝ)
    (hw : Antitone w) (nw : ∀ i, 0 ≤ w i) (K W : ℝ) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (bw : ∀ i ∈ s, w i ≤ W)
    (ha : ∀ i ∈ s, ∑ j ∈ s with j ≤ i, a j ≤ K) :
    ∑ i ∈ s, w i * a i ≤ W*K := by
  induction s using Finset.induction_on_min generalizing K W with
  | empty => simpa using mul_nonneg hW hK
  | insert i s hi ih =>
    have hni : i ∉ s := fun h => lt_irrefl i (hi i h)
    have hki : a i ≤ K := by
      have h : ({j ∈ s | j ≤ i}) = (∅ : Finset ι) := by
        apply filter_false_of_mem; exact fun j hj => (hi j hj).not_ge
      simpa [filter_insert,h] using ha i (by simp)
    rw [sum_insert hni]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bw i (by simp)) hK)
    rw [← le_sub_iff_add_le', ← mul_sub]
    refine ih _ _ (sub_nonneg.mpr hki) (nw _) (fun j hj => hw (hi j hj).le) ?_
    intro j hj
    have hx := ha j (mem_insert_of_mem hj)
    rwa [filter_insert, ite_eq_left (hi j hj).le, sum_insert (by simp [hni]),
      ← le_sub_iff_add_le'] at hx

def zetaTerm (s : ℝ) (n : ℕ) := 1 / (n:ℝ)^s
def zeta (s : ℝ) := ∑' n, zetaTerm s n
def coef (s : ℝ) (n : ℕ) := F.square n / ((n:ℝ)^s * n)
def mass (s : ℝ) := ∑' n, F.coef s n

lemma coef_nonneg (s : ℝ) (n : ℕ) : 0 ≤ F.coef s n := by
  unfold coef square; positivity
lemma zeta_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaTerm s n := by
  unfold zetaTerm; positivity
lemma zeta_summable {s : ℝ} (hs : 1 < s) : Summable (zetaTerm s) :=
  Real.summable_one_div_nat_rpow.mpr hs

lemma mass_bound : ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 < s →
    Summable (F.coef s) ∧ F.mass s ≤ D * zeta s := by
  obtain ⟨C,hC,h⟩ := F.partial_bound
  refine ⟨2*C, by positivity, fun s hs => ?_⟩
  suffices b : ∀ m, ∑ n ∈ range m, F.coef s n ≤ 2*C * zeta s by
    have sm := summable_of_sum_range_le (F.coef_nonneg s) b
    exact ⟨sm,le_of_tendsto' sm.hasSum.tendsto_sum_nat b⟩
  intro m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((zeta_summable hs).sum_le_tsum (range m) (fun n _ => zeta_nonneg s n))
    (by positivity))
  rw [mul_sum, ← sub_nonpos, ← sum_sub_distrib]
  let w (n : ℕ) := 1 / ((max (n:ℝ) 1)^s * max (n:ℝ) 1)
  have hw : Antitone w := by
    intro i j hij
    have hs0 : 0 ≤ s := by linarith
    unfold w; gcongr
  have nw : ∀ n, 0 ≤ w n := by intro; unfold w; positivity
  have eq n : F.coef s n - 2*C * zetaTerm s n = w n * (F.square n - 2*C*n) := by
    unfold coef w zetaTerm
    rcases eq_or_ne n 0 with rfl|hn
    · simp [square, Real.zero_rpow (by linarith : s ≠ 0)]
    rw [max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]
    have hpos : 0 < (n:ℝ) := by positivity
    field_simp
  simp_rw [eq]
  refine (abel _ _ _ hw nw 0 (w 0) le_rfl (nw 0)
    (fun i _ => hw (Nat.zero_le _)) ?_).trans (by simp)
  intro i hi
  have filt : ({j ∈ range m | j ≤ i}) = range (i+1) := by
    simp only [mem_range] at hi
    ext; simp; omega
  rw [filt,sum_sub_distrib,sub_nonpos, ← mul_sum]
  refine (h i).trans ?_
  have id := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (i+1))
  simp at id
  cash only [id,hC]

variable {s : ℝ}

lemma coef_summable (hs : 1 < s) : Summable (F.coef s) := by
  obtain ⟨_,_,h⟩ := F.mass_bound; exact (h s hs).1

lemma coef_one (s : ℝ) : F.coef s 1 = 1 := by simp [coef,square]

lemma mass_pos (hs : 1 < s) : 0 < F.mass s :=
  (F.coef_summable hs).tsum_pos (F.coef_nonneg s) 1 (by simp [coef_one])

lemma zeta_pos (hs : 1 < s) : 0 < zeta s :=
  (zeta_summable hs).tsum_pos (zeta_nonneg s) 1 (by simp [zetaTerm])

lemma zeta_unbounded (C : ℝ) : ∃ s, 1 < s ∧ C < Real.log (zeta s) := by
  by_contra! h
  apply Real.not_summable_one_div_natCast
  refine summable_of_sum_range_le (c := Real.exp C) (fun n => by positivity) ?_
  intro n
  have t : Tendsto (fun s => ∑ j ∈ range n, zetaTerm s j) (𝓝[>] 1)
      (𝓝 (∑ j ∈ range n, 1/(j:ℝ))) := by
    refine tendsto_finsetSum _ (fun j _ => ?_)
    rcases eq_or_ne j 0 with rfl|hj
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simp [zetaTerm,Real.zero_rpow (by linarith : s ≠ 0)]
    have hj' : 0 < (j:ℝ) := by positivity
    have c : ContinuousAt (fun s => zetaTerm s j) 1 := by
      simp_rw [zetaTerm,Real.rpow_def_of_pos hj']
      exact continuousAt_const.div (by fun_prop)
        (Real.exp_ne_zero _)
    simpa [ContinuousWithinAt,zetaTerm] using c.continuousWithinAt (s := Set.Ioi 1)
  refine le_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact ((zeta_summable hs).sum_le_tsum _ (fun j _ => zeta_nonneg s j)).trans
    ((Real.log_le_iff_le_exp (zeta_pos hs)).mp (h s hs))

def zetaFactor (s : ℝ) (p : Nat.Primes) := (1 - zetaTerm s p.val)⁻¹
def massFactor (s : ℝ) (p : Nat.Primes) := ∑' j : ℕ, F.coef s (p.val ^ j)

lemma zeta_prod (hs : 1 < s) : HasProd (zetaFactor s) (zeta s) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := zetaTerm s
      map_zero' := by simp [zetaTerm,Real.zero_rpow (by linarith : s ≠ 0)]
      map_one' := by simp [zetaTerm]
      map_mul' := fun m n => by simp [zetaTerm,Real.mul_rpow,mul_comm] }
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f)
    (zeta_summable hs).norm

lemma mass_prod (hs : 1 < s) : HasProd (F.massFactor s) (F.mass s) := by
  refine EulerProduct.eulerProduct_hasProd (F.coef_one s) ?_ (F.coef_summable hs).norm
    (by simp [coef])
  intro m n h
  unfold coef square
  rw [F.A.coeff_mul h, Int.cast_mul,mul_pow,Nat.cast_mul,Real.mul_rpow
    (by positivity) (by positivity), mul_mul_mul_comm ((m:ℝ)^s), mul_div_mul_comm]

lemma zetaTerm_bound (hs : 1 < s) (p : Nat.Primes) : zetaTerm s p.val ≤ 1 / p.val := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact one_div_le_one_div_of_le (by linarith)
    (Real.self_le_rpow_of_one_le hp.le hs.le)

lemma zetaTerm_half (hs : 1 < s) (p : Nat.Primes) : zetaTerm s p.val ≤ 1/2 :=
  (zetaTerm_bound hs p).trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast p.property.two_le))

lemma zetaFactor_pos (hs : 1 < s) (p : Nat.Primes) : 0 < zetaFactor s p :=
  inv_pos.mpr (by linarith [zetaTerm_half hs p])

lemma massFactor_bound (hs : 1 < s) (p : Nat.Primes) :
    1 + F.coef s p.val ≤ F.massFactor s p := by
  have h : Summable (fun j : ℕ => F.coef s (p.val ^ j)) :=
    (F.coef_summable hs).comp_injective (pow_right_strictMono₀ p.property.one_lt).injective
  simpa [coef_one,massFactor] using h.sum_le_tsum {0,1} (fun j _ => F.coef_nonneg s _)

lemma one_mass (hs : 1 < s) (p : Nat.Primes) : 1 ≤ F.massFactor s p :=
  (le_add_of_nonneg_right (F.coef_nonneg s _)).trans (F.massFactor_bound hs p)

def ratio (E : Geo) (p : Nat.Primes) := (frobTrace E p : ℝ)^2 / p.val
def gap (E : Geo) (p : Nat.Primes) := primeMass p * (3/2 - ratio E p)
def weight (s : ℝ) (p : Nat.Primes) := (9/10) / (logp p * (p.val:ℝ)^(s-1))

lemma weight_eq (E : Geo) (p : Nat.Primes) :
    weight s p * gap E p = 9/10 * zetaTerm s p.val * (3/2 - ratio E p) := by
  have hl := logp_pos p
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [weight,gap,primeMass,zetaTerm,Real.rpow_sub hp,Real.rpow_one]
  field_simp

lemma compare_eventually :
    ∀ᶠ p in cofinite, ∀ s : ℝ, 1 < s →
      6/5 * Real.log (zetaFactor s p) - Real.log (F.massFactor s p)
        ≤ weight s p * gap E p := by
  have large : ∀ᶠ p : Nat.Primes in cofinite, 100 ≤ (p.val:ℝ) := by
    filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
      (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop (100 : ℕ))] with p hp
    exact_mod_cast hp
  filter_upwards [large,F.trace] with p hp ht s hs
  rw [weight_eq]
  have hb : ratio E p ≤ 4 := by
    unfold ratio
    rw [← ht]
    cash only [hp,F.A.trace_bound p]
  have eq : F.coef s p.val = zetaTerm s p.val * ratio E p := by
    rw [coef,square,F.A.coeff_prime,ht,zetaTerm,ratio]; ring
  have hz := zeta_nonneg s p.val
  have zsmall : zetaTerm s p.val ≤ 1/100 := (zetaTerm_bound hs p).trans
    (one_div_le_one_div_of_le (by norm_num) hp)
  have zlog : Real.log (zetaFactor s p) ≤ 11/10 * zetaTerm s p.val := by
    refine (Real.log_le_sub_one_of_pos (zetaFactor_pos hs p)).trans ?_
    unfold zetaFactor
    cash only [hz,zsmall]
  have msmall : F.coef s p.val ≤ 1/10 := by rw [eq]; cash only [hb,hz,zsmall]
  have mlog : 9/10 * F.coef s p.val ≤ Real.log (F.massFactor s p) := by
    have hm := F.coef_nonneg s p.val
    have pos : 0 < 1 + F.coef s p.val := by positivity
    refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos pos).trans
      (Real.log_le_log pos (F.massFactor_bound hs p)))
    cash only [hm,msmall]
  cash only [zlog,mlog,eq,hz]

lemma compare_uniform :
    ∃ e : Nat.Primes → ℝ, Summable e ∧ (∀ p, 0 ≤ e p) ∧ ∀ s : ℝ, 1 < s → ∀ p,
      6/5 * Real.log (zetaFactor s p) - Real.log (F.massFactor s p)
        ≤ weight s p * gap E p + e p := by
  classical
  obtain ⟨S,hS,h⟩ := eventually_iff_exists_mem.mp F.compare_eventually
  have hr p : 0 ≤ ratio E p := by unfold ratio; positivity
  refine ⟨Sᶜ.indicator (fun p => 2 + ratio E p), ?_, ?_, fun s hs p => ?_⟩
  · exact summable_of_hasFiniteSupport ((mem_cofinite.mp hS).subset Set.support_indicator_subset)
  · intro p
    exact Set.indicator_nonneg (fun p _ => add_nonneg (by norm_num) (hr p)) _
  · by_cases hp : p ∈ S
    · simpa [hp] using h p hp s hs
    rw [Set.indicator_of_mem (Set.mem_compl hp), weight_eq]
    have hz := zeta_nonneg s p.val
    have hb := zetaTerm_half hs p
    have hl : Real.log (zetaFactor s p) ≤ 1 := by
      refine (Real.log_le_sub_one_of_pos (zetaFactor_pos hs p)).trans ?_
      unfold zetaFactor; cash only [hb]
    cash only [hz,hb,hl,hr p,Real.log_nonneg (F.one_mass hs p)]

local instance : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {n // Nat.Prime n})

lemma weight_mono (hs : 1 < s) : Antitone (weight s) := by
  intro p q h
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hpq : (p.val : ℝ) ≤ q.val := by exact_mod_cast (show p.val ≤ q.val from h)
  have := logp_pos p
  have := logp_pos q
  have := sub_nonneg.mpr hs.le
  unfold weight
  gcongr
  exact Real.log_le_log hp hpq

lemma log_limit {f : Nat.Primes → ℝ} {L : ℝ} (h : HasProd f L)
    (hf : ∀ p, 0 < f p) (hL : 0 < L) :
    Tendsto (fun x => ∑ p ∈ primesLE x, Real.log (f p)) atTop (𝓝 (Real.log L)) := by
  have t : Tendsto primesLE atTop atTop := by
    refine tendsto_atTop.2 fun s => ?_
    have u : ∀ᶠ x in atTop, ∀ p ∈ s, logp p ≤ x :=
      s.eventually_all.mpr fun _ _ => eventually_ge_atTop _
    exact u.mono fun x hx p hp => mem_primesLE.mpr (hx p hp)
  simp_rw [← Real.log_prod (fun p _ => (hf p).ne')]
  exact (h.comp t).log hL.ne'

def prefixGap (E : Geo) (x : ℝ) := ∑ p ∈ primesLE x, gap E p

include F in
lemma unbounded (C : ℝ) : ∃ x, C < prefixGap E x := by
  by_contra! h
  obtain ⟨D,hD,b⟩ := F.mass_bound
  obtain ⟨e,he,ne,a⟩ := F.compare_uniform
  let W := (9/10) / Real.log 2
  let T := W * |C| + ∑' p, e p
  obtain ⟨s,hs,hz⟩ := zeta_unbounded (5 * (T + Real.log D))
  have mb := Real.log_le_log (F.mass_pos hs) (b s hs).2
  rw [Real.log_mul hD.ne' (zeta_pos hs).ne'] at mb
  suffices 6/5 * Real.log (zeta s) - Real.log (F.mass s) ≤ T by linarith
  refine le_of_tendsto' (((log_limit (zeta_prod hs) (zetaFactor_pos hs)
    (zeta_pos hs)).const_mul _).sub (log_limit (F.mass_prod hs)
      (fun p => lt_of_lt_of_le zero_lt_one (F.one_mass hs p)) (F.mass_pos hs))) ?_
  intro x
  simp only [mul_sum, ← sum_sub_distrib]
  refine (sum_le_sum (fun p _ => a s hs p)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (he.sum_le_tsum _ (fun p _ => ne p))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine abel _ _ _ (weight_mono hs) ?_ _ _ (abs_nonneg _) (by unfold W; positivity) ?_ ?_
  · intro p; have := logp_pos p; unfold weight; positivity
  · intro p _
    have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.two_le
    exact div_le_div_of_nonneg_left (by norm_num) hl
      ((Real.log_le_log (by norm_num) hp).trans (le_mul_of_one_le_right (logp_pos p).le
        (Real.one_le_rpow (by linarith) (by linarith))))
  · intro p hp
    have eq : ({q ∈ primesLE x | q ≤ p}) = primesLE (logp p) := by
      ext q
      have rel : logp q ≤ logp p ↔ q ≤ p := by
        rw [← Real.exp_le_exp, exp_logp, exp_logp,Nat.cast_le]
        rfl
      simp only [mem_filter,mem_primesLE, ← rel]
      exact and_iff_right_of_imp (fun h => h.trans (mem_primesLE.mp hp))
    rw [eq]
    exact (h _).trans (le_abs_self _)

lemma maximum (E : Geo) (x : ℝ) : ∃ y ≤ x, ∀ t ≤ x, prefixGap E t ≤ prefixGap E y := by
  classical
  let s := (primesLE x).powerset.filter (fun u => ∃ t ≤ x, primesLE t = u)
  have mem (t) (ht : t ≤ x) : primesLE t ∈ s :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun _ hp => mem_primesLE.mpr
      ((mem_primesLE.mp hp).trans ht)), t,ht,rfl⟩
  obtain ⟨u,hu,h⟩ := s.exists_max_image (fun u => ∑ p ∈ u, gap E p) ⟨_,mem x le_rfl⟩
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hu).2
  exact ⟨y,hy,fun t ht => h _ (mem t ht)⟩

include F in
public theorem second (B : ℝ) :
    ∃ Y, B < Y ∧ ∀ t < Y,
      (∑ p ∈ primesOC t Y, primeMass p * ((frobTrace E p : ℝ)^2 / p.val - 3/2)) ≤ 0 := by
  obtain ⟨u,_,hu⟩ := maximum E B
  obtain ⟨x,hx⟩ := F.unbounded (prefixGap E u)
  obtain ⟨Y,hy,h⟩ := maximum E x
  refine ⟨Y,not_le.mp (fun hB => hx.not_ge ((h x le_rfl).trans (hu Y hB))), fun t ht => ?_⟩
  have eq : primesOC t Y = primesLE Y \ primesLE t := by
    ext; simp [mem_primesOC,mem_primesLE,and_comm]
  have sub : primesLE t ⊆ primesLE Y := fun _ hp => mem_primesLE.mpr
    ((mem_primesLE.mp hp).trans ht.le)
  rw [eq, ← neg_nonneg, ← sum_neg_distrib]
  simp_rw [← mul_neg, neg_sub]
  rw [sum_sdiff_eq_sub sub, sub_nonneg]
  exact h t (ht.le.trans hy)

end OAI.NumberTheory.BSD.C16.Analytic.CurveForm
