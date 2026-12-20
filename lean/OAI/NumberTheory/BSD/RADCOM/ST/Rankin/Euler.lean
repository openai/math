module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import Mathlib.Analysis.PSeries

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST.Rankin

open Real Finset
open Nat (Primes)

@[expose] public def Band (v : Primes → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ W : Finset (Finset Primes),
    (∀ s ∈ W, ∏ p ∈ s, (p.val : ℝ) ∈ Set.Ico x (exp 1 * x)) →
    ∑ s ∈ W, ∏ p ∈ s, v p ≤ C

private lemma geo {α : Type} (f X : α → ℝ) (V : Finset α)
    (fp : ∀ a, 0 ≤ f a) (Xp : ∀ a, 0 < X a) {c C : ℝ} (hc : 1 < c)
    (b : ∀ x, 0 < x → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico x (c*x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) (x : ℝ) (hx : 0 < x) (lo : ∀ a ∈ V, x ≤ X a) :
    (∑ a ∈ V, f a * X a ^ s) * (1 - c^s) ≤ C * x^s := by
  classical
  induction V using Finset.strongInductionOn generalizing x with
  | _ V ih =>
  have cp : 0 ≤ C := by simpa using b x hx ∅ (by simp) (by simp)
  obtain rfl | ne := V.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨a,ha,m⟩ := V.exists_min_image X ne
  have hsub : 0 ≤ 1-c^s := sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hc.le hs.le)
  have c' : 0 < c := by linarith
  rw [← sum_filter_add_sum_filter_not V (fun a' => X a' < c*X a), add_mul]
  calc
    _ ≤ C*X a^s*(1-c^s) + C*(c*X a)^s := by
      apply add_le_add
      · refine mul_le_mul_of_nonneg_right ?_ hsub
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (b _ (Xp a) _ (filter_subset (fun r => X r < c*X a) V) ?_) (rpow_nonneg (Xp a).le s))

        · rw [sum_mul]
          exact sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (Xp a) (m _ (mem_filter.mp ha').1) hs.le) (fp _)
        · exact fun a' ha' => ⟨m _ (mem_filter.mp ha').1,(mem_filter.mp ha').2⟩
      · apply ih
        · exact ⟨filter_subset ..,fun h =>
            (mem_filter.mp (h ha)).2 (lt_mul_of_one_lt_left (Xp a) hc)⟩
        · exact fun y yp W h => b y yp W (h.trans (filter_subset ..))
        · exact mul_pos c' (Xp _)
        · exact fun _ ha' => le_of_not_gt (mem_filter.mp ha').2
    _ = C*X a^s := by rw [mul_rpow c'.le (Xp a).le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx (lo a ha) hs.le) cp


variable {v : Primes → ℝ}

private def factor (v : Primes → ℝ) (ε : ℝ) (p : Primes) :=
  1 + v p * (p.val : ℝ)^(-ε)

private lemma Q (p : Primes) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos

private lemma factor_nonneg (hv : 0 ≤ v) (ε : ℝ) (p : Primes) :
    0 ≤ factor v ε p :=
  add_nonneg zero_le_one (mul_nonneg (hv p) (rpow_nonneg (Q p).le _))

private lemma euler (hv : 0 ≤ v) (hb : Band v) :
    ∃ C, ∀ ε > 0, ∀ V : Finset Primes,
      (∏ p ∈ V, factor v ε p) * (1 - exp (-ε)) ≤ C := by
  obtain ⟨C,b⟩ := hb
  refine ⟨C,fun ε hε V => ?_⟩
  have h := geo (fun s => ∏ p ∈ s, v p) (fun s => ∏ p ∈ s, (p.val : ℝ)) V.powerset
    (fun _ => prod_nonneg fun p _ => hv p)
    (fun _ => prod_pos fun p _ => Q p)
    (one_lt_exp_iff.mpr one_pos) (fun y yp W _ => b y yp W)
    (neg_lt_zero.mpr hε) 1 one_pos (fun _ _ => one_le_prod₀ (by
      intro p _; exact_mod_cast p.property.one_lt.le))
  unfold factor
  rw [prod_one_add]
  rw [one_rpow,mul_one, ← exp_mul, one_mul] at h
  convert h using 2
  apply sum_congr rfl
  intro s _
  rw [← Real.finsetProd_rpow _ _ (fun p _ => (Q p).le), prod_mul_distrib]

private lemma singleton_terms {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h₁ := sum_nonneg (s := s) fun i _ => h i
    nlinarith [h i]

private lemma block (hv : 0 ≤ v) {ε δ c : ℝ} (hε : 0 < ε)
    {n : ℕ} (hδ : ((n : ℝ)+1) * ε ≤ δ)
    (s : Finset Primes) (hs : ∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n+1))
    (h : c ≤ ∑ p ∈ s, logPrime p * v p) :
    1 + c * exp (-δ) / ((n : ℝ)+1) ≤ ∏ p ∈ s, factor v ε p := by
  refine le_trans ?_ (singleton_terms s _ (fun p => mul_nonneg (hv p) (rpow_nonneg (Q p).le _)))
  gcongr
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hlog := (hs p hp).2.le
  rw [rpow_def_of_pos (Q p), mul_comm (v p * _), ← mul_assoc]
  have : 0 ≤ v p := hv p
  gcongr
  · unfold logPrime at hlog
    nlinarith

private def lower (b : ℝ) (N k : ℕ) :=
  ∏ i ∈ range k, (1 + b / (i + (N : ℝ) + 1))

private def excess (b : ℝ) (N k : ℕ) :=
  ∏ i ∈ range k, (1 + (b-1) / (i + (N : ℝ) + 2))

private lemma telescoping (b : ℝ) (N k : ℕ) :
    lower b N k = (k + (N : ℝ) + 1) / (N + 1) * excess b N k := by
  unfold lower excess
  induction k with
  | zero =>
    simp [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

private lemma excess_large {b : ℝ} (hb : 1 < b) (N : ℕ) (D : ℝ) :
    ∃ k, D < excess b N k := by
  by_contra! h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (N+2)).mp
  refine summable_of_sum_range_le (c := D/(b-1)) (fun _ => by positivity) (fun k => ?_)
  rw [le_div_iff₀ (sub_pos.mpr hb), sum_mul]
  apply le_trans _ (h k)
  unfold excess
  apply le_trans _ (singleton_terms _ _ (fun _ => div_nonneg (by linarith) (by positivity)))
  apply le_add_of_nonneg_of_le zero_le_one
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [← add_assoc]
  ring

private lemma product_lower (hv : 0 ≤ v) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : ∀ n ≥ N, ∃ s : Finset Primes,
      (∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n+1)) ∧
      c ≤ ∑ p ∈ s, logPrime p * v p)
    (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hd : (k + (N : ℝ) + 1) * ε = δ) :
    ∃ V : Finset Primes, lower (c * exp (-δ)) N k ≤ ∏ p ∈ V, factor v ε p := by
  classical
  choose s hs hlo using (fun i => h (i+N) (by omega))
  have dis (i j : ℕ) (hij : i < j) : Disjoint (s i) (s j) := by
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have : ((i+N : ℕ) : ℝ) + 1 ≤ ((j+N : ℕ) : ℝ) := by exact_mod_cast (show i+N+1 ≤ j+N by omega)
    linarith [(hs i p hpi).2, (hs j p hpj).1]
  refine ⟨(range k).biUnion s, ?_⟩
  rw [prod_biUnion]
  · refine prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => ?_)
    rw [← Nat.cast_add]
    apply block hv hε _ _ (hs i) (hlo i)
    rw [← hd]
    push_cast
    gcongr
    exact (mem_range.mp hi).le
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact dis _ _ h
    · exact (dis _ _ h).symm

private lemma exp_loss {ε δ : ℝ} (h : 0 < ε) (h' : ε ≤ δ) :
    ε * exp (-δ) ≤ 1 - exp (-ε) := by
  calc
    _ ≤ ε * exp (-ε) := by gcongr
    _ ≤ (exp ε - 1) * exp (-ε) := by
      gcongr
      linarith [add_one_le_exp ε]
    _ = _ := by rw [sub_mul, ← exp_add]; simp

public theorem rankinBound_of_band (a : Primes → ℤ)
    (hb : Band (fun p => ((a p : ℝ) / p.val)^2)) : RankinBound a := by
  intro c hc h
  let v (p : Primes) := ((a p : ℝ) / p.val)^2
  have hv : 0 ≤ v := fun _ => sq_nonneg _
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,upper⟩ := euler hv hb
  obtain ⟨δ, hδ, hd⟩ := exists_between (log_pos hc)
  have hc₀ : 0 < c := by linarith
  let b := c * exp (-δ)
  have hb₁ : 1 < b := by
    rw [show b = c / exp δ by simp [b, exp_neg, div_eq_mul_inv], one_lt_div (exp_pos δ)]
    exact (exp_lt_exp.mpr hd).trans_eq (exp_log hc₀)
  let scale := δ * exp (-δ) / (N + 1)
  obtain ⟨k, hk⟩ := excess_large hb₁ N (C / scale)
  let ε := δ / (k + (N : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := div_le_self hδ.le (le_add_of_nonneg_left (by positivity))
  obtain ⟨V,hV⟩ := product_lower hv hc₀ hN k hε (δ := δ) (by unfold ε; field_simp)
  apply (upper ε hε V).not_gt
  calc
    C < excess b N k * scale := (div_lt_iff₀ (by unfold scale; positivity)).mp hk
    _ = lower b N k * (ε * exp (-δ)) := by
      rw [telescoping]
      unfold scale ε
      field_simp
    _ ≤ _ := mul_le_mul hV (exp_loss hε hεδ) (by positivity)
      (prod_nonneg fun p _ => factor_nonneg hv ε p)

public lemma rankinBound_congr {a b : Primes → ℤ} (h : RankinBound a)
    (he : ∀ᶠ p in cofinite, b p = a p) : RankinBound b := by
  intro c hc bad
  apply h c hc
  have hf : {p | b p = a p}ᶜ.Finite := he
  obtain ⟨M,hM⟩ := (hf.image logPrime).bddAbove
  filter_upwards [bad, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
    with n hn hMn
  obtain ⟨s,hs,hlo⟩ := hn
  refine ⟨s,hs,hlo.trans_eq (sum_congr rfl fun p hp => ?_)⟩
  rw [show b p = a p from by_contra fun ne =>
    (hs p hp).1.not_ge ((hM ⟨p,ne,rfl⟩).trans hMn)]

end OAI.NumberTheory.BSD.RADCOM.ST.Rankin
