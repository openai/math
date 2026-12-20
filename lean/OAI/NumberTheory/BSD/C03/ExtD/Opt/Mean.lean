module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

/-- Unnormalized expectation. -/
def mean (f : ι → ℝ) : ℝ := ∑ i, w i * f i

lemma mean_const (c : ℝ) : mean w (fun _ => c) = (∑ i, w i) * c :=
  (Finset.sum_mul ..).symm

lemma mean_zero : mean w (fun _ => 0) = 0 := by rw [mean_const, mul_zero]

lemma mean_add (f g : ι → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

lemma mean_sub (f g : ι → ℝ) :
    mean w (fun i => f i - g i) = mean w f - mean w g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_mul (c : ℝ) (f : ι → ℝ) :
    mean w (fun i => c * f i) = c * mean w f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma mean_mul' (f : ι → ℝ) (c : ℝ) :
    mean w (fun i => f i * c) = mean w f * c := by
  unfold mean
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

lemma mean_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    mean w (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mean w (f j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

variable {w}

lemma mean_mono (hw : ∀ i, 0 ≤ w i) {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma mean_nonneg (hw : ∀ i, 0 ≤ w i) {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean w f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (h i)

lemma mean_le_max (hw : ∀ i, 0 ≤ w i) (f : ι → ℝ) :
    mean w f ≤ mean w (fun i => max (f i) 0) :=
  mean_mono hw fun _ => le_max_left ..

/-- Small parameter choice admitting a given scale. -/
lemma room (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, r * ε < δ := by
  have : 0 < |r| + 1 := by positivity
  let ε := δ / (|r|+1)
  have he : 0 < ε := div_pos hδ this
  exact ⟨ε, he, calc
    r * ε < (|r|+1) * ε := mul_lt_mul_of_pos_right
      ((le_abs_self _).trans_lt (lt_add_of_pos_right _ one_pos)) he
    _ = _ := mul_div_cancel₀ _ this.ne'⟩

lemma close_err {x y : ℝ} (r : ℝ) (h : ∀ ε : ℝ, 0 < ε → x ≤ y + r * ε) :
    x ≤ y := by
  refine le_of_forall_pos_le_add fun _ hδ => ?_
  obtain ⟨ε, he, hε⟩ := room r hδ
  exact (h ε he).trans (add_le_add le_rfl hε.le)

lemma close_zero {x : ℝ} (r : ℝ) (h : ∀ ε : ℝ, 0 < ε → x ≤ r * ε) :
    x ≤ 0 :=
  close_err r fun ε he => by simpa using h ε he

/-! ## A finite menu -/

/-- To bound a finite average at arbitrarily varying points in a compactum, it suffices
to control averages of positive parts at finitely many common points. -/
lemma test_points {K : Set ℝ} (hK : IsCompact K) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ s : Finset ℝ, ∃ ε > 0, ∀ {ι : Type} [Fintype ι] (w : ι → ℝ),
     (∀ i, 0 ≤ w i) → ∀ f : ι → ℝ → ℝ,
     (∀ i t u, f i t - f i u ≤ L * |t - u|) →
     (∀ u ∈ s, mean w (fun i => max (f i u) 0) ≤ (∑ i, w i) * ε) →
     ∀ y : ι → ℝ, (∀ i, y i ∈ K) →
     mean w (fun i => f i (y i)) ≤ (∑ i, w i) * δ := by
  obtain ⟨r, hr, hr'⟩ := room L (half_pos hδ)
  obtain ⟨T, -, hT, cover⟩ := hK.finite_cover_balls hr
  let s := hT.toFinset
  obtain ⟨ε, he, hε⟩ := room (s.card : ℝ) (half_pos hδ)
  refine ⟨s, ε, he, ?_⟩
  intro ι _ w hw f hf h y hy
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  calc
    _ ≤ mean w (fun i => (∑ u ∈ s, max (f i u) 0) + δ/2) := by
      refine mean_mono hw fun i => ?_
      obtain ⟨u, hu, hu'⟩ := Set.mem_iUnion₂.mp (cover (hy i))
      rw [Metric.mem_ball, Real.dist_eq] at hu'
      refine (sub_le_iff_le_add'.mp (hf i _ u)).trans (add_le_add ?_ ?_)
      · exact (le_max_left ..).trans (Finset.single_le_sum (f := fun u => max (f i u) 0)
          (fun _ _ => le_max_right ..) (hT.mem_toFinset.mpr hu))
      · exact (mul_le_mul_of_nonneg_left hu'.le hL).trans hr'.le
    _ ≤ (∑ _ ∈ s, W * ε) + W * (δ/2) := by
      rw [mean_add, mean_const, mean_sum w s (fun u i => max (f i u) 0)]
      exact add_le_add (Finset.sum_le_sum h) le_rfl
    _ ≤ W * δ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm _ W, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add hε.le le_rfl).trans_eq (add_halves δ)) hW

/-- Score parameters, leaving aside weighted references. -/
structure Bid where
  t : ℝ
  β : ℝ
  pos : 0 < β

namespace Bid

variable (b : Bid)

/-- Score as a function of net and length. -/
def prize (a r : ℝ) := a - b.t * r + b.β * r^2

/-- Linearized strike. -/
def strike (r : ℝ) := b.t - 2 * b.β * r

lemma prize_zero : b.prize 0 0 = 0 := by simp [prize]

lemma prize_mono {a c : ℝ} (h : a ≤ c) (r : ℝ) :
    b.prize a r ≤ b.prize c r :=
  add_le_add (sub_le_sub h le_rfl) le_rfl

lemma prize_lo (a r : ℝ) : a - b.t * r ≤ b.prize a r :=
  le_add_of_nonneg_right (mul_nonneg b.pos.le (sq_nonneg _))

lemma prize_hi (a : ℝ) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    b.prize a r ≤ a - b.t * r + R^2 * b.β := by
  rw [mul_comm _ b.β]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) b.pos.le)

lemma prize_bound {a c r R : ℝ} (ha : a ≤ c) (hr : 0 ≤ r) (h : r ≤ R) :
    b.prize a r ≤ c + |b.t| * R + R^2 * b.β := by
  refine (b.prize_hi a hr h).trans (add_le_add ?_ le_rfl)
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add ha (mul_le_mul (neg_le_abs _) h hr (abs_nonneg _))

/-- Exact second-order expansion in the length. -/
lemma prize_sub (a c r s : ℝ) :
    b.prize a r - b.prize c s =
      (a - c) - b.strike s * (r - s) + b.β * (r - s)^2 := by
  unfold prize strike
  ring

/-- A maximizer is also a maximizer with the linearized strike.
Returns a strict bound unless lengths match. -/
lemma tangent {a c r s : ℝ} (h : b.prize a r ≤ b.prize c s) :
    a - b.strike s * r + b.β * (r - s)^2 ≤ c - b.strike s * s := by
  replace h := sub_nonpos.mpr h
  rw [prize_sub, mul_sub] at h
  linear_combination h

end Bid

/-! ## Gain and covariance -/

/-- Shape of the lower bound for the expected change of score. c = weighted
discrepancy, x = fluctuations in length (mean zero), y = bin centers.
We use unnormalized expectations throughout. -/
def Gain (w : ι → ℝ) (β : ℝ) (x y : ι → ℝ) (c change : ℝ) : Prop :=
  c - mean w (fun i => y i * x i) + β * mean w (fun i => (x i)^2) ≤ change

lemma gain_prize (b : Bid) {W d k r c : ℝ} {d' k' r' y : ι → ℝ}
    (hm : ∑ i, w i = W)
    (hr : mean w r' = W * r)
    (hk : mean w k' ≤ W * k)
    (hd : W * d + mean w y * r + c ≤ mean w (fun i => d' i + y i * r' i)) :
    Gain w b.β (fun i => r' i - r) y c
      (mean w (fun i => b.prize (d' i - k' i) (r' i) - b.prize (d - k) r)) := by
  unfold Gain
  simp only [b.prize_sub]
  rw [mean_add, mean_mul]
  refine add_le_add ?_ le_rfl
  rw [mean_sub, mean_mul, mean_sub w r', mean_const, hm, hr, sub_self, mul_zero, sub_zero]
  simp only [mul_sub, mean_sub, mean_mul', mean_const, hm]
  rw [mean_add] at hd
  linear_combination hd + hk

namespace Gain

variable {W β ε z change : ℝ} {x y : ι → ℝ}

private lemma young (hβ : 0 ≤ β) {y : ℝ} (hy : |y| ≤ β * ε) (x : ℝ) :
    y * x ≤ β * x^2 + β * ε^2 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hy (abs_nonneg x)).trans ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [← sq_abs x]
  linear_combination (sq_nonneg (ε - |x|))/2 + (sq_nonneg ε)/2 + (sq_nonneg |x|)/2

private lemma cancel (hβ : 0 < β) (he : 0 < ε)
    (h : β * ε * z ≤ W * (β * ε^2) + W * (β * ε^2)) :
    z ≤ (2 * W) * ε :=
  le_of_mul_le_mul_left (h.trans_eq (by ring)) (mul_pos hβ he)

private lemma cov_le (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = W) (hβ : 0 ≤ β)
    (hy : ∀ i, |y i| ≤ β * ε) (x : ι → ℝ) :
    mean w (fun i => y i * x i) ≤ β * mean w (fun i => (x i)^2) + W * (β * ε^2) := by
  have h := mean_mono hw fun i => young hβ (hy i) (x i)
  rwa [mean_add, mean_mul, mean_const, hm] at h

/-- With small slopes, absorb the covariance into variance with quadratic error. -/
lemma bounded (h : Gain w β x y (β * ε * z) change)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = W)
    (hβ : 0 < β) (he : 0 < ε) (hy : ∀ i, |y i| ≤ β * ε)
    (hchange : change ≤ W * (β * ε^2)) :
    z ≤ (2 * W) * ε := by
  unfold Gain at h
  apply cancel hβ he
  linear_combination h + hchange + cov_le hw hm hβ.le hy x

/-- With covariance nonpositive and zero discrepancy, variance lower bound. -/
lemma variance (h : Gain w β x y 0 change)
    (hy : mean w (fun i => y i * x i) ≤ 0) :
    β * mean w (fun i => (x i)^2) ≤ change :=
  (le_add_of_nonneg_left (sub_nonneg.mpr hy)).trans h

/-- Small variance controls discrepancy with a prefix. Only the lower
bound is needed, since we already know a nonpositive upper bound. -/
lemma prefix_bound
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = W)
    (hβ : 0 < β) (he : 0 < ε)
    (hv : β * mean w (fun i => (x i)^2) ≤ W * (β * ε^2))
    (s : Finset ι) :
    -(∑ i ∈ s, w i * x i) ≤ (2 * W) * ε := by
  classical
  let y (i : ι) := if i ∈ s then -(β * ε) else 0
  have hy (i : ι) : |y i| ≤ β * ε := by
    have hb := (mul_pos hβ he).le
    dsimp only [y]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, abs_neg, abs_of_nonneg hb]
    · rwa [ite_eq_right hi, abs_zero]
  apply cancel hβ he
  have h : mean w (fun i => y i * x i) = β * ε * -(∑ i ∈ s, w i * x i) := by
    rw [mul_neg, ← neg_mul]
    simp only [mean, y, ite_mul, zero_mul, mul_ite, mul_zero, ← Finset.sum_filter]
    rw [Finset.mul_sum, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  exact h ▸ (cov_le hw hm hβ.le hy x).trans (add_le_add hv le_rfl)

end Gain

end OAI.NumberTheory.BSD.C03.ExtD
