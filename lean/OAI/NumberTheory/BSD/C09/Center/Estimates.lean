module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.QuadraticDiscriminant
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Helpers for uniform volume and loss bounds
-/

public section
noncomputable section
open Real

namespace OAI.NumberTheory.BSD.C09.Numerics

section Envelope

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exponential upper bound on the positive-part box volume. -/
@[expose] def envelope (k : ι → ℝ) : ℝ :=
  exp (∑ i, (k i - 1))

lemma envelope_pos (k : ι → ℝ) : 0 < envelope k := exp_pos _

lemma box_le_envelope (k : ι → ℝ) : ∏ i, max 0 (k i) ≤ envelope k := by
  rw [envelope, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => le_max_left ..) fun i _ => max_le (exp_pos _).le ?_
  simpa using add_one_le_exp (k i - 1)

lemma envelope_mono : Monotone (envelope (ι := ι)) := fun _ _ h =>
  exp_le_exp.mpr (Finset.sum_le_sum fun i _ => sub_le_sub (h i) le_rfl)

@[fun_prop] lemma continuous_envelope : Continuous (envelope (ι := ι)) := by
  unfold envelope
  fun_prop

lemma envelope_add (k d : ι → ℝ) :
    envelope (k + d) = envelope k * exp (∑ i, d i) := by
  rw [envelope, envelope, ← exp_add, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_sub_right_comm]

lemma envelope_add_single [DecidableEq ι] (k : ι → ℝ) (i : ι) (s : ℝ) :
    envelope (k + Pi.single i s) = envelope k * exp s := by
  simp [envelope_add, Pi.single_apply]

lemma envelope_elim (k : ι → ℝ) (l : κ → ℝ) :
    envelope (Sum.elim k l) = envelope k * envelope l := by
  rw [envelope, Fintype.sum_sum_type, exp_add]
  rfl

lemma envelope_equiv (e : κ ≃ ι) (k : ι → ℝ) :
    envelope (fun i => k (e i)) = envelope k :=
  congrArg exp (e.sum_comp (fun i => k i - 1))

end Envelope

/-! ## Convex estimates and optimization -/

/-- Telescope a one-sided error through a sequence of increments.
`P` (e.g. a box bound) must be stable. -/
lemma sum_error_bound {M ι : Type*} [AddCommMonoid M] [Fintype ι]
    (P : M → Prop) (f : M → ℝ) (a : M) (b : ι → M) (e : ι → ℝ) (ha : P a)
    (hs : ∀ x i, P x → P (x + b i))
    (h : ∀ x i, P x → f (x + b i) - f x ≤ e i) :
    f (a + ∑ i, b i) - f a ≤ ∑ i, e i := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc]
    cash only [h a i ha, ih _ (hs a i ha)]

/-- Convex bound for one width, moving backwards. -/
lemma convex_backward {f : ℝ → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hn : 0 ≤ f 0) {t : ℝ} (ht : 0 ≤ t) :
    f 0 - f (-t) ≤ t * f 1 := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  · cash only [hn, ht, hc.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _)
      (neg_neg_of_pos ht) zero_lt_one]

/-- Convex bound for one width, moving forwards by at most one unit. -/
lemma convex_forward {f : ℝ → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hn : 0 ≤ f 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    f t - f 0 ≤ t * f 1 := by
  have h := hc.2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  cash

/-- Width modulus of continuity with an exponential box bound. The parameter
`d` can in particular be the absolute difference of the widths.
Only the envelope at the starting widths occurs. -/
lemma envelope_shrink {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (fm : Monotone f)
    (fc : ∀ (x : ι → ℝ) (i : ι), ConvexOn ℝ Set.univ (fun t : ℝ => f (x + Pi.single i t)))
    (fn : ∀ x, 0 ≤ f x) (fb : ∀ x, f x ≤ envelope x)
    {d k l : ι → ℝ} (hd : 0 ≤ d) (h : k - d ≤ l) :
    f k - f l ≤ (exp 1 * envelope k) * ∑ i, d i := by
  refine (sub_le_sub_left (fm h) _).trans ?_
  rw [sub_eq_add_neg k, ← Finset.univ_sum_single (-d), Finset.mul_sum, ← neg_sub_neg (f _) (f _)]
  refine sum_error_bound (· ≤ k) (fun x => -f x) k _ _ le_rfl ?_ ?_
  · intro x i hx
    rw [Pi.neg_apply, Pi.single_neg, ← sub_eq_add_neg]
    exact (sub_le_self _ (Pi.single_nonneg.mpr (hd i))).trans hx
  intro x i hx
  rw [neg_sub_neg, Pi.neg_apply]
  have hi := convex_backward (fc x i) (fn _) (hd i)
  rw [Pi.single_zero, add_zero] at hi
  refine hi.trans ?_
  have he := fb (x + Pi.single i 1)
  rw [envelope_add_single] at he
  rw [mul_comm (exp 1 * _), mul_comm (exp 1)]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right (envelope_mono hx) (exp_pos 1).le)) (hd i)

/-- Optimize a two-term error. -/
private lemma amgm_opt {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : c^2 = 4 * a * b)
    (h : ∀ t : ℝ, 0 < t → x ≤ t * a + b / t) :
    x ≤ c := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans hc
  have hd : discrim a (-x) b ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    rcases le_or_gt t 0 with ht|ht
    · cash only [ht, hx, ha, hb]
    · cash only [ht, h t ht]
  cash only [hc, he, hd] unfold [discrim]

lemma linear_opt {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → x ≤ (t + b^2 / t) * a) :
    x ≤ 2 * a * b := by
  refine amgm_opt (b := b^2 * a) ha (by positivity) (by positivity) (by ring) ?_
  exact fun t ht => by cash only [h t ht]

lemma sqrt_opt {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → x ≤ (1 + t) * (a + b / t)) :
    √x ≤ √a + √b := by
  have hbnd : x - a - b ≤ 2 * √a * √b := by
    refine amgm_opt ha hb (by positivity) ?_ ?_
    · rw [mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb]
      ring
    · exact fun t ht => by cash only [ht, h t ht]
  cash only [ha, hb, hbnd, (√a + √b)^2]

open Filter

variable {ι : Type} {R : (ι → ℝ) → ℝ → ℝ} {e : ι → ℝ}
variable {S K ε s : ℝ}

/-- Hypotheses for the large-width comparison. The base widths are translated
by `d`, and relevant translations lie in the negative orthant. -/
structure LargeStep (R : (ι → ℝ) → ℝ → ℝ) (e : ι → ℝ) (S K : ℝ) : Prop where
  nonneg : 0 ≤ e
  probe (d : ι → ℝ) : Monotone (R d)
  base {d d' : ι → ℝ} (h : d ≤ d') {t : ℝ} (ht : 0 ≤ t) : R d t ≤ R d' t
  step (s : ℝ) (hs : S ≤ s) :
    ∃ (v : ι → ℝ) (f : (ι → ℝ) → ℝ), 0 ≤ v ∧ v ≤ (K * exp (-7*s)) • e ∧
      ∀ d, d ≤ 0 → 0 ≤ f d ∧ f d ≤ K * exp (2*s) ∧
        R d (exp (9*s)) ≤ R d (exp (8*s)) + K/s + (f d - f (d - v))

namespace LargeStep

private lemma grid_mvt (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (a : ℝ)
    (h : g 0 - g n ≤ n * a) : ∃ k < n, g k - g (k + 1) ≤ a := by
  by_contra! hb
  apply h.not_gt
  rw [← Finset.sum_range_sub' g, ← nsmul_eq_mul,
    show n • a = ∑ _i ∈ Finset.range n, a by simp]
  exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩
    (fun i hi => hb i (Finset.mem_range.mp hi))

private lemma grid (hK : 0 ≤ K) (hs : 0 < s) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hg₀ : g 0 ≤ K * exp (2*s)) :
    ∃ k : ℕ, k * (K * exp (-7*s)) ≤ K/s ∧ g k - g (k + 1) ≤ K/s := by
  let n := ⌈exp (4*s)⌉₊
  have : K * exp (2*s) ≤ n * (K/s) := calc
    _ ≤ exp (4*s) * (K/s) := by
      rw [show 4*s = 2*s + 2*s by ring, exp_add]
      rw [← mul_div_assoc, le_div_iff₀ hs]
      cash only [hs, hK, add_one_le_exp (2*s)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  obtain ⟨k, hk, hk'⟩ := grid_mvt g n (Nat.ceil_pos.mpr (exp_pos _)) (K/s)
    ((sub_le_self _ (hg n)).trans (hg₀.trans this))
  refine ⟨k, ?_, hk'⟩
  calc
    _ ≤ exp (4*s) * (K * exp (-7*s)) :=
      mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp hk).le (by positivity)
    _ = K / exp (3*s) := by
      rw [mul_left_comm, ← exp_add, show 4*s + -7*s = -(3*s) by ring,
        exp_neg, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_left hK hs (by cash only [hs, add_one_le_exp (3*s)])

/-- One scale step, averaging over base-width translations between d' and d. -/
private lemma advance (h : LargeStep R e S K) (hK : 0 ≤ K) (hs : 0 < s) (hsS : S ≤ s)
    {d d' : ι → ℝ} (hd : d ≤ 0) (hd' : d' ≤ d - (K/s) • e) :
    R d' (exp (9*s)) ≤ R d (exp (8*s)) + 2*K/s := by
  obtain ⟨v, f, hv, hv', hf⟩ := h.step s hsS
  have hdv (i : ℕ) : d - i • v ≤ d := sub_le_self _ (nsmul_nonneg hv i)
  obtain ⟨k, hk, hdiff⟩ := grid hK hs (fun i => f (d - i • v))
    (fun i => (hf _ ((hdv i).trans hd)).1) (by simpa using (hf _ hd).2.1)
  rw [add_nsmul, one_nsmul, ← sub_sub] at hdiff
  have hkv : k • v ≤ (K/s) • e := by
    apply (nsmul_le_nsmul_right hv' k).trans
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    exact smul_le_smul_of_nonneg_right hk h.nonneg
  have hdk : d' ≤ d - k • v := hd'.trans (sub_le_sub_left hkv _)
  refine (h.base hdk (exp_pos _).le).trans ?_
  refine ((hf _ ((hdv k).trans hd)).2.2).trans ?_
  cash only [hdiff, h.base (hdv k) (exp_pos (8*s)).le]

/-- Finite iteration over log-widths s, qs, ..., q^n s with q=9/8.
The step errors bound the tail by 2(K/s)·(1−q⁻¹)⁻¹=18K/s. -/
private lemma iter (h : LargeStep R e S K) (hK : 0 ≤ K) (n : ℕ)
    (hs : 0 < s) (hsS : S ≤ s) {d : ι → ℝ} (hd : d ≤ 0) :
    R (d - (9*K/s) • e) (exp (8 * ((9/8)^n * s))) ≤ R d (exp (8*s)) + 18*K/s := by
  induction n generalizing s d with
  | zero =>
    rw [pow_zero, one_mul]
    have hd' : d - (9*K/s) • e ≤ d := sub_le_self _ (smul_nonneg (by positivity) h.nonneg)
    exact (h.base hd' (exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have hd₁ : d - (K/s) • e ≤ 0 :=
      (sub_le_self _ (smul_nonneg (by positivity) h.nonneg)).trans hd
    specialize ih (s := 9/8*s) (by positivity) (by cash only [hs, hsS]) hd₁
    rw [sub_sub, ← add_smul, show K/s + 9*K/(9/8*s) = 9*K/s by field_simp; ring,
      show 8*(9/8*s) = 9*s by ring] at ih
    rw [pow_succ, mul_assoc ((9/8)^n)]
    apply ih.trans
    cash only [hs, h.advance hK hs hsS hd le_rfl]

/-- At sufficiently large probe width, all later probe growth is paid for
by a small base width shift and small additive error. Threshold uniform in
the index type and data, given common constants. -/
theorem uniform (S : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ {ι : Type} {R : (ι → ℝ) → ℝ → ℝ} {e : ι → ℝ},
      LargeStep R e S K → ∀ T, R (-(ε • e)) T ≤ R 0 t + ε := by
  obtain ⟨s, hs, hsS, hsε⟩ : ∃ s : ℝ, 0 < s ∧ S ≤ s ∧ 18*K/s ≤ ε :=
    ⟨max 1 (max S (18*K/ε)), by cash, by cash, by cash⟩
  filter_upwards [eventually_ge_atTop (exp (8*s))] with t ht
  intro ι R e h T
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T/(8*s)) (show (1 : ℝ) < 9/8 by norm_num)
  have hT : T ≤ exp (8 * ((9/8)^n * s)) := by
    cash only [hs, hn, add_one_le_exp (8 * ((9/8)^n * s))]
  have he : -(ε • e) ≤ (0 : ι → ℝ) - (9*K/s) • e := by
    rw [zero_sub, neg_le_neg_iff]
    exact smul_le_smul_of_nonneg_right (by cash only [hε, hsε]) h.nonneg
  exact (h.probe _ hT).trans <| (h.base he (exp_pos _).le).trans <|
    (h.iter hK n hs hsS le_rfl).trans (add_le_add (h.probe _ ht) hsε)

end LargeStep
end OAI.NumberTheory.BSD.C09.Numerics
