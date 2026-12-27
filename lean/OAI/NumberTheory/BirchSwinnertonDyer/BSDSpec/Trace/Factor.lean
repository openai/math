module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
public import Mathlib.Analysis.PSeries

/-!
# Multisets to Euler polynomials
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Polynomial Set Filter
namespace BSDSpec.Trace

variable {ι : Type}

namespace Sums

variable {q : ι → ℕ}

lemma GoodQ.summable_comp (g : GoodQ q) {f : ℕ → ℝ} (h : Summable f) (hp : ∀ n, 0 ≤ f n) :
    Summable fun v ↦ f (q v) := by
  obtain ⟨N,hN⟩ := g.bound
  suffices Summable (fun p : (n : ℕ) × {v // q v = n} ↦ f p.1) by
    refine (Equiv.sigmaFiberEquiv q).summable_iff.mp (this.congr ?_)
    rintro ⟨n, v⟩
    exact congrArg f v.2.symm
  rw [summable_sigma_of_nonneg (fun _ ↦ hp _)]
  let (n : ℕ) : Fintype {v // q v = n} := (g.finite n).fintype
  refine ⟨fun n ↦ (hasSum_fintype _).summable, .of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ hp _) ?_
    (h.mul_left (N:ℝ))⟩
  intro n
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hp n)
  simpa only [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq] using! hN n

abbrev GoodQ.base (g : GoodQ q) : Euler.Base ι where
  q := q
  one_lt := g.ge
  summable {x} hx := g.summable_comp (f := fun n ↦ (n : ℝ) ^ (-x)) (Real.summable_nat_rpow.mpr (neg_lt_neg hx)) (by
    intros; positivity)

lemma GoodQ.hasSum_aggregate (g : GoodQ q) {c : ι → ℂ} {x : ℂ} (h : HasSum c x) :
    HasSum (aggregate q c) x := by
  apply HasSum.sigma ((Equiv.sigmaFiberEquiv q).hasSum_iff.mpr h)
  intro n
  let : Fintype {v // q v = n} := (g.finite n).fintype
  change HasSum (fun v : {v // q v = n} ↦ c v.val) (∑ᶠ v, ∑ᶠ _ : q v = n, c v)
  rw [← finsum_subtype_eq_finsum_cond]
  simpa [finsum_eq_sum_of_fintype] using hasSum_fintype (fun v : {v // q v = n} ↦ c v.val)

lemma GoodQ.of_finset (hq : ∀ v, 2 ≤ q v)
    (h : ∃ N, ∀ n, ∃ s : Finset ι, s.card ≤ N ∧ ∀ v, v ∈ s ↔ q v = n) :
    GoodQ q := by
  obtain ⟨N,h⟩ := h
  choose s hs hs' using h
  have he (n : ℕ) : {v | q v = n} = ↑(s n) := Set.ext fun v ↦ (hs' n v).symm
  exact ⟨hq, fun n ↦ he n ▸ Finset.finite_toSet _, N, fun n ↦ by simpa [he] using hs n⟩

end Sums

namespace Log

def euler (Λ : ι → Multiset ℂ) : Euler ι :=
  fun v ↦ ofMultiset (Λ v)

open Sums

lemma monic (Λ : ι → Multiset ℂ) (v : ι) : (euler Λ v).Monic :=
  monic_multisetProd_X_sub_C _

@[simp]
lemma roots (Λ : ι → Multiset ℂ) (v : ι) : (euler Λ v).roots = Λ v :=
  roots_ofMultiset _

lemma map_ofMultiset (σ : ℂ →+* ℂ) (s : Multiset ℂ) :
    (ofMultiset s).map σ = ofMultiset (s.map σ) := by
  simp [ofMultiset_apply, Polynomial.map_multiset_prod]

@[simp]
lemma natDegree (Λ : ι → Multiset ℂ) (v : ι) : (euler Λ v).natDegree = (Λ v).card := by
  have h := ((euler Λ).tr_zero v).symm
  simp [Euler.tr] at h
  exact_mod_cast h

section

variable [Euler.Base ι] {α : ℝ} {Λ : ι → Multiset ℂ}

lemma Valid.good (h : Valid Euler.q Λ α) : (euler Λ).Good α where
  monic := monic Λ
  degree_bdd := by simpa only [natDegree] using h.card_le
  root_le := by simpa only [roots] using h.bound

lemma factor_eq (Λ : ι → Multiset ℂ) (v : ι) (s : ℂ) :
    factor (Euler.q v) (Λ v) s = ((euler Λ).D v s)⁻¹ := by
  rw [Euler.D_eq_prod (monic Λ v), roots, factor]

lemma Valid.hasProd (h : Valid Euler.q Λ α) {s : ℂ} (hs : α+1 < s.re) :
    HasProd (fun v ↦ factor (Euler.q v) (Λ v) s) (Complex.exp ((euler Λ).logL s)) := by
  simpa only [factor_eq] using h.good.hasProd_exp hs

end

section Base

open scoped Topology

variable [Euler.Base ι] {Λ Λ' : ι → Multiset ℂ} {α : ℝ}

def tail (Λ : ι → Multiset ℂ) := (euler Λ).tail 1

lemma Valid.tail_analytic (h : Valid Euler.q Λ α) :
    AnalyticOnNhd ℂ (tail Λ) {s | α + 1/2 < s.re} := fun s hs ↦
  h.good.analyticAt_tail (by norm_num; exact hs)

lemma Valid.tail_bound (h : Valid Euler.q Λ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, α + 1/2 + δ ≤ s.re → ‖tail Λ s‖ ≤ C := by
  obtain ⟨d,hd⟩ := h.good.degree_bdd
  exact ⟨max (d * Euler.bound ι (1/2+δ) 1) 1, by positivity, fun s hs ↦
    (h.good.norm_tail_le hd (by push_cast; linarith) (by rwa [← add_assoc])).trans
      (le_max_left ..)⟩

lemma Valid.hasSum_first (h : Valid Euler.q Λ α) {s : ℂ} (hs : α+1 < s.re) :
    HasSum (fun v ↦ (Λ v).sum * (Euler.q v : ℂ) ^ (-s))
      ((euler Λ).logL s - tail Λ s) := by
  rw [h.good.logL_eq_tail hs, tail, add_sub_cancel_right]
  simpa only [Euler.tr_one, roots] using (h.good.summable_tr hs).hasSum

lemma Valid.hasSum_coeffs (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
    (g : GoodQ (Euler.q (ι := ι))) {s : ℂ} (hs : α+1 < s.re) :
    HasSum (fun n : ℕ ↦ coeffs Euler.q Λ Λ' n * (n:ℂ) ^ (-s))
      (((euler Λ).logL s - tail Λ s) - ((euler Λ').logL s - tail Λ' s)) := by
  have h1 := g.hasSum_aggregate ((h.hasSum_first hs).sub (h'.hasSum_first hs))
  convert h1 using 1
  funext n
  rw [coeffs, aggregate, aggregate, finsum_mem_mul]
  exact finsum_mem_congr rfl fun v (hv : Euler.q v = n) ↦ by rw [sub_mul, hv]

/-- Build a ratio logarithm from an analytic candidate in absolute convergence. -/
lemma ratio_mk (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
    {f : ℂ → ℂ} (hf : ∀ s : ℂ, α+1 < s.re → f s = (euler Λ).logL s - (euler Λ').logL s)
    (ha : AnalyticOnNhd ℂ f {s | α+1/2 < s.re})
    (hb : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ C > (0 : ℝ),
      ∀ s : ℂ, α + 1/2 + δ ≤ s.re → ‖f s‖ ≤ C * (2 + |s.im|) ^ k) :
    IsLog (factors Euler.q Λ / factors Euler.q Λ') α f := by
  have hl (s : ℂ) (hs : α+1 < s.re) :
      HasSum (fun v ↦ (euler Λ).logLocal v s - (euler Λ').logLocal v s) (f s) := by
    rw [hf s hs]
    exact (h.good.hasSum_logL hs).sub (h'.good.hasSum_logL hs)
  have he (s : ℂ) (hs : α+1 < s.re) (v : ι) :
      Complex.exp ((euler Λ).logLocal v s - (euler Λ').logLocal v s) =
        (factors Euler.q Λ / factors Euler.q Λ') v s := by
    simp only [Pi.div_apply, factors, Complex.exp_sub, factor_eq,
      h.good.exp_logLocal (by linarith : α < s.re),
      h'.good.exp_logLocal (by linarith : α < s.re)]
  refine ⟨ha, ?_, ?_, ?_, hb⟩
  · intro s hs
    have ht := (hl s hs).summable
    apply Summable.norm
    refine (ht.norm.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [ht.tendsto_cofinite_zero.eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)] with v hv
    rw [← he s hs]
    exact Complex.norm_exp_sub_one_le (mem_ball_zero_iff.mp hv).le
  · intro s hs
    have ht := hl s hs
    unfold HasSum at ht
    simpa only [HasProd, Complex.exp_sum, he s hs] using! ht.cexp
  · have ht := h.good.tendsto_logL.sub h'.good.tendsto_logL
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (α+1))]
      with s hs using (hf s hs).symm

end Base

variable {q : ι → ℕ} {Λ Λ' : ι → Multiset ℂ} {α : ℝ}

lemma Valid.norm_sum (h : Valid q Λ α) :
    ∃ N : ℝ, ∀ v, ‖(Λ v).sum‖ ≤ N * (q v : ℝ)^α := by
  obtain ⟨N,hN⟩ := h.card_le
  refine ⟨N, fun v ↦ ?_⟩
  calc
    _ ≤ ↑(Λ v).card * (q v : ℝ)^α := by
      apply (norm_multiset_sum_le _).trans
      simpa [Multiset.map_const'] using
        Multiset.sum_map_le_sum_map (‖·‖) (fun _ ↦ (q v : ℝ)^α) (h.bound v)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN v)) (by positivity)

lemma Valid.growth (h : Valid q Λ α) (h' : Valid q Λ' α) (g : GoodQ q) :
    Growth (coeffs q Λ Λ') α := by
  obtain ⟨N,hN⟩ := h.norm_sum
  obtain ⟨N',hN'⟩ := h'.norm_sum
  apply g.growth (C := N+N')
  exact Eventually.of_forall fun v ↦ by
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add (hN v) (hN' v))

lemma coeffs_small (g : GoodQ q) (Λ Λ' : ι → Multiset ℂ) {n : ℕ} (hn : n < 2) :
    coeffs q Λ Λ' n = 0 := by
  have e : {v | q v = n} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun v ↦ (hn.trans_le (g.ge v)).ne'
  simp [coeffs, aggregate, e]

lemma Valid.zero : Valid q 0 α where
  card_le := ⟨0, by simp⟩
  bound := by simp

@[simp] lemma factors_zero : factors q 0 = 1 := by
  ext v s : 2
  simp [factors, factor]

@[simp] lemma coeffs_zero : coeffs q Λ 0 = aggregate q (fun v ↦ (Λ v).sum) := by
  simp [coeffs]

end Log
end BSDSpec.Trace

end OAI.NumberTheory.BirchSwinnertonDyer
