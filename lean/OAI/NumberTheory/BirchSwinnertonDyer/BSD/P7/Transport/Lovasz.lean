module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Transport
open Finset
open scoped Classical

section

variable {α κ : Type*}

def increment (C : Finset α → ℝ) (S : Finset α) (x : α) : ℝ :=
  C (insert x S) - C S

theorem increment_eq [DecidableEq α] (C : Finset α → ℝ) (S : Finset α) (x : α) :
    increment C S x = C (insert x S) - C S := by
  unfold increment
  congr
  exact Subsingleton.elim _ _

/-- Normalized, monotone, submodular cost. -/
structure Subcost (C : Finset α → ℝ) : Prop where
  empty : C ∅ = 0
  mono : Monotone C
  diminishing : ∀ {S T : Finset α}, S ⊆ T → ∀ x, increment C T x ≤ increment C S x

variable [LinearOrder κ] (k : α ↪ κ)

/-- Elements strictly before x, within S. -/
def prior (S : Finset α) (x : α) : Finset α := S.filter (k · < k x)

theorem prior_last [DecidableEq α] (S : Finset α) (x : α) (hx : ∀ y ∈ S, k y ≤ k x) :
    prior k S x = S.erase x := by
  ext y
  rw [prior, mem_filter, mem_erase]
  exact ⟨fun ⟨hy, h⟩ => ⟨ne_of_apply_ne _ h.ne, hy⟩,
    fun ⟨h, hy⟩ => ⟨hy, (hx y hy).lt_of_ne (k.injective.ne h)⟩⟩

theorem sum_increment_prior (C : Finset α → ℝ) (S : Finset α) :
    ∑ x ∈ S, increment C (prior k S x) x = C S - C ∅ := by
  induction S using strongInductionOn with
  | _ S ih =>
    obtain h | h := S.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image k h
    rw [← sum_erase_add _ _ hx, prior_last k S x hmax, increment_eq C (S.erase x),
      insert_erase hx, ← sub_add_sub_cancel (C S) (C (S.erase x)) (C ∅)]
    rw [← ih _ (erase_ssubset hx), add_comm]
    congr 1
    refine sum_congr rfl (fun y hy => ?_)
    have hyn := not_lt_of_ge (hmax y (mem_of_mem_erase hy))
    have : prior k (S.erase x) y = prior k S y := by
      ext z
      simp only [prior, mem_filter, mem_erase]
      by_cases hzx : z = x <;> simp [hzx, hyn]
    rw [this]

variable [Fintype α]

abbrev before := prior k univ

/-- Greedy marginal in the order k. -/
def marginal (C : Finset α → ℝ) (x : α) := increment C (before k x) x

variable {C : Finset α → ℝ}

theorem Subcost.marginal_nonneg (h : Subcost C) (x : α) : 0 ≤ marginal k C x :=
  sub_nonneg.mpr (h.mono (subset_insert ..))

theorem Subcost.sum_marginal_le (h : Subcost C) (S : Finset α) :
    ∑ x ∈ S, marginal k C x ≤ C S := by
  have hsum := sum_increment_prior k C S
  rw [h.empty, sub_zero] at hsum
  rw [← hsum]
  apply sum_le_sum
  intro x _
  exact h.diminishing (filter_subset_filter _ (subset_univ S)) x

theorem Subcost.sum_marginal (h : Subcost C) :
    ∑ x, marginal k C x = C univ := by
  simpa [h.empty, marginal] using sum_increment_prior k C univ

theorem Subcost.sum_marginal_of_lower (h : Subcost C) (S : Finset α)
    (hlow : ∀ x ∈ S, ∀ y, k y < k x → y ∈ S) :
    ∑ x ∈ S, marginal k C x = C S := by
  have hsum := sum_increment_prior k C S
  rw [h.empty, sub_zero] at hsum
  rw [← hsum]
  refine sum_congr rfl (fun x hx => ?_)
  have : prior k S x = before k x := by
    ext y
    simpa [prior, before] using hlow x hx y
  rw [this, marginal]

/-- Order by increasing value with arbitrary tie breaking. -/
def increasing (a : α → ℝ) : α ↪ ℝ ×ₗ ℕ where
  toFun x := toLex (a x, (Fintype.equivFin α x).val)
  inj' _ _ h := (Fintype.equivFin α).injective (Fin.ext (congrArg (fun p => (ofLex p).2) h))

theorem increasing_le {a : α → ℝ} {x y : α}
    (h : increasing a x ≤ increasing a y) : a x ≤ a y := Prod.Lex.monotone_fst _ _ h

def decreasing (a : α → ℝ) : α ↪ ℝ ×ₗ ℕ := increasing (-a)

theorem decreasing_le {a : α → ℝ} {x y : α}
    (h : decreasing a x ≤ decreasing a y) : a y ≤ a x := neg_le_neg_iff.mp (increasing_le (a := -a) h)

open MeasureTheory

def threshold (a : α → ℝ) (t : ℝ) := univ.filter (fun x => t ≤ a x)

/-- Lovász extension at weights in [0,1]. -/
def lovasz (C : Finset α → ℝ) (a : α → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, C (threshold a t)

omit [Fintype α] in
private theorem integral_sum_filter (S : Finset α) (m : α → ℝ) {a : α → ℝ}
    (ha : ∀ x, a x ∈ Set.Icc 0 1) :
    (∫ t in (0:ℝ)..1, ∑ x ∈ S with t ≤ a x, m x) = ∑ x ∈ S, m x * a x := by
  have hind (t : ℝ) (x : α) : (if t ≤ a x then m x else 0) =
      {r | r ≤ a x}.indicator (fun _ => m x) t := by simp [Set.indicator]
  simp only [sum_filter, hind]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl (fun x _ => ?_)
    rw [intervalIntegral.integral_indicator (ha x), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  · intro x _
    rw [intervalIntegrable_iff]
    exact IntegrableOn.indicator (intervalIntegrable_iff.mp intervalIntegrable_const) measurableSet_Iic

theorem Subcost.lovasz_eq (h : Subcost C) {a : α → ℝ} (ha : ∀ x, a x ∈ Set.Icc 0 1) :
    lovasz C a = ∑ x, marginal (decreasing a) C x * a x := by
  rw [lovasz, ← integral_sum_filter _ _ ha]
  refine intervalIntegral.integral_congr (fun t _ => (h.sum_marginal_of_lower _ _ ?_).symm)
  intro x hx y hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (decreasing_le hy.le)⟩

/-- Supporting inequality from any greedy chain, restricting to
coordinates on which even the underlying subcost agrees. -/
theorem Subcost.le_lovasz (h : Subcost C) {D : Finset α → ℝ} (hD : Subcost D)
    (J : Finset α) (hJ : ∀ S ⊆ J, C S = D S)
    {a : α → ℝ} (ha : ∀ x, a x ∈ Set.Icc 0 1) :
    ∑ x ∈ J, marginal k C x * a x ≤ lovasz D a := by
  rw [lovasz, ← integral_sum_filter _ _ ha]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Antitone.intervalIntegrable
    intro s t hst
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => h.marginal_nonneg k x)
    exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hst.trans (mem_filter.mp hx).2⟩
  · apply Antitone.intervalIntegrable
    intro s t hst
    apply hD.mono
    exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hst.trans (mem_filter.mp hx).2⟩
  intro t _
  apply (h.sum_marginal_le _ _).trans
  rw [hJ _ (filter_subset _ _)]
  exact hD.mono (filter_subset_filter _ (subset_univ J))

end

/-- Activation cost system: assign each source a label, and pay the
cost for any subset actually activated. -/
structure Activation (α β : Type*) where
  C : (α → β) → Finset α → ℝ
  sub : ∀ o, Subcost (C o)
  congr : ∀ (S : Finset α) {o o'}, (∀ y ∈ S, o y = o' y) → C o S = C o' S
  cap : α → ℝ
  cap_nonneg : ∀ y, 0 ≤ cap y
  cap_bound : ∀ o S y, increment (C o) S y ≤ cap y

variable {α β : Type*}

namespace Activation

variable [Fintype α] (A : Activation α β)

def budget := ∑ y, A.cap y

theorem budget_nonneg : 0 ≤ A.budget := sum_nonneg (fun y _ => A.cap_nonneg y)

end Activation

end BSD.P7.Transport


namespace BSD.P7.Transport

open Finset

variable {α : Type*}

private theorem exists_crossing {κ : Type*} [LinearOrder κ]
    (k : α ↪ κ) (f : α → ℝ) (S : Finset α) {t : ℝ} (ht : 0 < t) (h : t ≤ ∑ x ∈ S, f x) :
    ∃ x ∈ S, (∑ y ∈ prior k S x, f y) ≤ t ∧ t ≤ (∑ y ∈ prior k S x, f y) + f x := by
  classical
  induction S using strongInductionOn with
  | _ S ih =>
    obtain hs | hs := S.eq_empty_or_nonempty
    · simp [hs] at h; exact (ht.not_ge h).elim
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image k hs
    by_cases ha : (∑ y ∈ S.erase x, f y) ≤ t
    · exact ⟨x, hx, by rw [prior_last _ _ _ hmax, sum_erase_add _ _ hx]; exact ⟨ha,h⟩⟩
    obtain ⟨y,hy,lo,hi⟩ := ih _ (erase_ssubset hx) (le_of_not_ge ha)
    have hy' := mem_of_mem_erase hy
    have heq : prior k (S.erase x) y = prior k S y := by
      ext z
      simp only [prior, mem_filter, mem_erase]
      by_cases hzx : z = x <;> simp [hzx, not_lt_of_ge (hmax y hy')]
    exact ⟨y, hy', by rw [← heq]; exact ⟨lo,hi⟩⟩

variable [Fintype α]

private theorem exists_median (f m : α → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ x, 0 ≤ f x) (hfδ : ∀ x, f x ≤ δ)
    (hm : ∀ x, 0 ≤ m x) (hm0 : ∀ x, f x = 0 → m x = 0) :
    ∃ (r : ℝ) (A : Finset α), 0 ≤ r ∧
      (∑ x ∈ A, f x) ≤ (∑ x, f x) / 2 ∧ (∑ x, f x) / 2 ≤ (∑ x ∈ A, f x) + δ ∧
      (∀ x ∈ A, m x ≤ f x * r) ∧ ∀ x ∉ A, f x * r ≤ m x := by
  obtain hz | h := (sum_nonneg (s := univ) (fun x _ => hf x)).eq_or_lt
  · exact ⟨0, ∅, by simp [← hz, hδ, hm]⟩
  let ratio x := m x / f x
  have hratio (x : α) : f x * ratio x = m x := by
    by_cases hx : f x = 0
    · rw [hx, hm0 x hx, zero_mul]
    · exact mul_div_cancel₀ _ hx
  obtain ⟨x, _, lo, hi⟩ := exists_crossing (increasing ratio) f univ
    (half_pos h) (half_le_self h.le)
  refine ⟨ratio x, prior (increasing ratio) univ x, div_nonneg (hm x) (hf x), lo,
    hi.trans (by gcongr; apply hfδ), ?_, ?_⟩
  · intro y hy
    rw [← hratio y]
    exact mul_le_mul_of_nonneg_left (increasing_le (mem_filter.mp hy).2.le) (hf y)
  · intro y hy
    simp [prior] at hy
    rw [← hratio y]
    exact mul_le_mul_of_nonneg_left (increasing_le hy) (hf y)

private theorem median_spread (f m : α → ℝ) (A : Finset α) (r : ℝ) (hr : 0 ≤ r)
    (hmass : (∑ x ∈ A, f x) ≤ (∑ x, f x) / 2)
    (hlo : ∀ x ∈ A, m x ≤ f x * r) (hhi : ∀ x ∉ A, f x * r ≤ m x) :
    ∑ x, |m x - f x * r| ≤ (∑ x, m x) - 2 * ∑ x ∈ A, m x := by
  classical
  have h (x : α) : |m x - f x * r| =
      m x - f x * r - 2 * (if x ∈ A then m x - f x * r else 0) := by
    split
    next hx => rw [abs_of_nonpos (sub_nonpos.mpr (hlo x hx))]; ring
    next hx => rw [abs_of_nonneg (sub_nonneg.mpr (hhi x hx))]; ring
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul]
  linarith [mul_le_mul_of_nonneg_right hmass hr]

private theorem recenter (f m : α → ℝ) (r u : ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, |m x - f x * u| ≤ 2 * (∑ x, |m x - f x * r|) + |(∑ x, m x) - (∑ x, f x) * u| := by
  have h (x : α) : |m x - f x * u| ≤ |m x - f x * r| + f x * |r - u| := by
    simpa [← mul_sub, abs_mul, abs_of_nonneg (hf x)] using abs_sub_le (m x) (f x * r) (f x * u)
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  have heq : (∑ x, f x) * |r - u| = |(∑ x, f x) * r - (∑ x, f x) * u| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sum_nonneg (fun x _ => hf x))]
  rw [sum_add_distrib, ← sum_mul, heq]
  have hd := abs_sum_le_sum_abs (fun x => m x - f x * r) univ
  rw [sum_sub_distrib, ← sum_mul, abs_sub_comm] at hd
  linarith [abs_sub_le ((∑ x, f x) * r) (∑ x, m x) ((∑ x, f x) * u)]

/-- Distribution bound per source, to sum using the signed total-cost
comparison. Here u is its marginal, m the edge marginals, f the edge
weights on two sides pooled together, and c sets the local cost scale. -/
theorem median_bound (f m : α → ℝ) {δ c u : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hu' : u ≤ 2 * c)
    (hf : ∀ x, 0 ≤ f x) (hfδ : ∀ x, f x ≤ δ)
    (hm : ∀ x, 0 ≤ m x) (hm0 : ∀ x, f x = 0 → m x = 0)
    (keep : ∀ A : Finset α, u ≤ (∑ x ∈ A, m x) + c * (max (1 - ∑ x ∈ A, f x) 0 + δ)) :
    ∑ x, |m x - f x * u| ≤
      3 * ((∑ x, m x) - 2 * u) + 16 * c * δ + 6 * c * |(∑ x, f x) - 2| := by
  let s := ∑ x, f x
  let M := ∑ x, m x
  let err := c * (|s - 2| + 4 * δ)
  have herr : 0 ≤ err := by unfold err; positivity
  obtain ⟨r,A,hr,lo,hi,hlo,hhi⟩ := exists_median f m hδ hf hfδ hm hm0
  let D := ∑ x, |m x - f x * r|
  have hd : 0 ≤ D := sum_nonneg (fun _ _ => abs_nonneg _)
  have hD : D ≤ M - 2 * u + err := by
    apply (median_spread f m A r hr lo hlo hhi).trans
    have hmass : max (1 - ∑ x ∈ A, f x) 0 ≤ |s - 2| / 2 + δ :=
      max_le (by linarith only [hi, neg_le_abs (s - 2)]) (by positivity)
    unfold err
    linarith only [keep A, mul_le_mul_of_nonneg_left hmass hc]
  have hM : |M - 2 * u| ≤ M - 2 * u + 2 * err := by
    rw [abs_le]
    constructor <;> linarith only [hD, hd, herr]
  have hs : |2 * u - s * u| ≤ |s - 2| * (2 * c) := by
    rw [abs_sub_comm, ← sub_mul, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
  apply (recenter f m r u hf).trans
  unfold err at hD hM
  linarith only [hD, abs_sub_le M (2 * u) (s * u), hs, hM]

end BSD.P7.Transport

end OAI.NumberTheory.BirchSwinnertonDyer
