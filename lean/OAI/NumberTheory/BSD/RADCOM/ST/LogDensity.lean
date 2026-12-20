module
public import OAI.NumberTheory.BSD.RADCOM.LogPrime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

open Classical in
/-- Primes in a log window `s`, centered at `n`. Defaults to empty if unbounded above. -/
def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : BddAbove s then
    have hf : {p | logPrime p - n ∈ s}.Finite :=
      (finite_logPrime_le (h.choose + n)).subset fun _ hp ↦
        sub_le_iff_le_add.mp (h.choose_spec hp)
    hf.toFinset
  else ∅

lemma mem_logWindow {n : ℝ} {s : Set ℝ} {p : Nat.Primes} (hs : BddAbove s) :
    p ∈ logWindow n s ↔ logPrime p - n ∈ s := by
  rw [logWindow, dite_eq_left hs]
  exact Set.Finite.mem_toFinset _

lemma eventually_logWindow {s : Set ℝ} (hs : BddBelow s)
    {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ n in atTop, ∀ p ∈ logWindow n s, P p := by
  by_cases hs' : BddAbove s
  · obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ((eventually_cofinite.mp h).image logPrime).bddAbove
    filter_upwards [eventually_gt_atTop (b-a)] with n hn p hp
    by_contra hp'
    exact not_le.mpr hn <| by
      linarith [ha ((mem_logWindow hs').mp hp), show logPrime p ≤ b from hb ⟨p,hp',rfl⟩]
  · simp [logWindow, hs']

/-- Asymptotic of prime weights on log windows with null boundary. -/
def LogDensity (w : Nat.Primes → ℝ) (d : ℝ) : Prop :=
  ∀ ⦃s : Set ℝ⦄, MeasurableSet s → Bornology.IsBounded s → volume (frontier s) = 0 →
    Tendsto (fun n ↦ ∑ p ∈ logWindow n s, w p) atTop (𝓝 (volume.real s * d))

namespace LogDensity

variable {w w' : Nat.Primes → ℝ} {d d' : ℝ}

lemma congr (h : LogDensity w d) (h' : w =ᶠ[cofinite] w') : LogDensity w' d :=
  fun _ hm hb h0 ↦ (h hm hb h0).congr' <|
    (eventually_logWindow hb.bddBelow h').mono fun _ hmem ↦ Finset.sum_congr rfl hmem

lemma zero : LogDensity (fun _ ↦ 0) 0 := by
  intro s hm hb h0
  simp

lemma add (h : LogDensity w d) (h' : LogDensity w' d') :
    LogDensity (fun p ↦ w p + w' p) (d + d') := by
  intro s hm hb h0
  simpa only [mul_add, Finset.sum_add_distrib] using (h hm hb h0).add (h' hm hb h0)

lemma const_mul (c : ℝ) (h : LogDensity w d) :
    LogDensity (fun p ↦ c * w p) (c * d) := by
  intro s hm hb h0
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm]
  exact (h hm hb h0).const_mul c

lemma sum {ι : Type*} {t : Finset ι} {w : ι → Nat.Primes → ℝ} {d : ι → ℝ}
    (h : ∀ i ∈ t, LogDensity (w i) (d i)) :
    LogDensity (fun p ↦ ∑ i ∈ t, w i p) (∑ i ∈ t, d i) := by
  intro s hm hb h0
  rw [Finset.mul_sum]
  exact (tendsto_finsetSum _ fun i hi ↦ h i hi hm hb h0).congr fun _ ↦ Finset.sum_comm

lemma null_frontier_interval {a b : ℝ} {s : Set ℝ}
    (hl : Ioo a b ⊆ s) (hr : s ⊆ Icc a b) :
    volume (frontier s) = 0 := by
  refine measure_mono_null (t := {a,b}) ?_ ((finite_singleton b).insert a |>.measure_zero _)
  intro x hx
  have h₁ : x ∈ Icc a b := closure_minimal hr isClosed_Icc hx.1
  have h₂ : x ∉ Ioo a b := fun h ↦ hx.2 (interior_maximal hl isOpen_Ioo h)
  rcases h₁.1.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr (h₁.2.eq_or_lt.resolve_right fun hx ↦ h₂ ⟨h,hx⟩)

lemma tendsto_interval (h : LogDensity w d) {a b : ℝ} (hab : a ≤ b)
    {s : Set ℝ} (hm : MeasurableSet s) (hl : Ioo a b ⊆ s) (hr : s ⊆ Icc a b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n s, w p) atTop (𝓝 ((b-a)*d)) := by
  have hv : volume s = volume (Icc a b) := by
    refine (measure_mono hr).antisymm ?_
    simpa only [Real.volume_Icc, Real.volume_Ioo] using (measure_mono (μ := volume) hl)
  have hv' : volume.real s = b-a := by
    rw [Measure.real, hv, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simpa only [hv'] using h hm ((Metric.isBounded_Icc a b).subset hr)
    (null_frontier_interval hl hr)

lemma tendsto_Icc (h : LogDensity w d) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Icc a b), w p) atTop (𝓝 ((b-a)*d)) :=
  h.tendsto_interval hab measurableSet_Icc Ioo_subset_Icc_self Subset.rfl

lemma tendsto_Ioc (h : LogDensity w d) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), w p) atTop (𝓝 ((b-a)*d)) :=
  h.tendsto_interval hab measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self

lemma tendsto_Ico (h : LogDensity w d) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ico a b), w p) atTop (𝓝 ((b-a)*d)) :=
  h.tendsto_interval hab measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self

lemma tendsto_Ioo (h : LogDensity w d) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioo a b), w p) atTop (𝓝 ((b-a)*d)) :=
  h.tendsto_interval hab measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self

end LogDensity
end OAI.NumberTheory.BSD.RADCOM
