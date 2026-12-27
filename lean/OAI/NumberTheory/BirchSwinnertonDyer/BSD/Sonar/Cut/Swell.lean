module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Wallet
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# From shell estimates to Lp convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {d : ℝ} {m : ℂ → ℝ} {h : Shoal m d} {α : Type} [MeasurableSpace α]
variable {ν : Measure α} {p : ℕ} {f : ℂ → α → ℂ} {C : ℝ}

/-- All finite subsums starting at the n-th shell admit a uniform Lp budget,
with explicit dependence on p and n. -/
structure Bank (h : Shoal m d) (ν : Measure α) (f : ℂ → α → ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  zero (z : ℂ) : m z = 0 → ∀ x, f z x = 0
  pay {p : ℕ} (hp : p ≠ 0) (n : ℕ) (s : Finset ℂ) (hs : ∀ z ∈ s, n ≤ shell z) :
    Pays ν p (fun x => ∑ z ∈ s, f z x) (wallet d C p n)

namespace Bank

lemma ae (b : Bank h ν f C) :
    ∀ᵐ x ∂ν, HasSum (fun n => ∑ z ∈ h.rib n, f z x) (h.swell (fun z => f z x)) := by
  have g (n) := b.pay one_ne_zero n (h.rib n) (fun z hz => (h.mem_rib.mp hz).1.ge)
  refine (summable_norm_of_tsum_eLpNorm_ne_top (g 0).one_le
    (f := fun n x => ∑ z ∈ h.rib n, f z x) ?_).mono
    (fun _ hs => hs.of_norm.hasSum)
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum (fun n => (g n).le)).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (g n).nonneg)
    (summable_wallet ..)]
  exact ENNReal.ofReal_lt_top

private lemma ae_residual (b : Bank h ν f C) (s : Finset ℂ) :
    ∀ᵐ x ∂ν, Tendsto (fun k => ∑ z ∈ h.through k \ s, f z x) atTop
      (𝓝 (h.swell (fun z => f z x) - ∑ z ∈ s, f z x)) := by
  filter_upwards [b.ae] with x hx
  refine (hx.tendsto_sum_nat.sub_const _).congr' ?_
  have a : ∀ᶠ k in atTop, ∀ z ∈ s, shell z < k :=
    s.eventually_all.mpr (fun _ _ => eventually_gt_atTop _)
  filter_upwards [a] with k hk
  rw [← h.sum_through, ← Finset.sum_subset (s₁ := h.through k ∩ s)
    (s₂ := s) Finset.inter_subset_right, ← Finset.sum_sdiff_eq_sub Finset.inter_subset_left]
  · simp
  · intro z hz hz'
    exact b.zero z (by
      by_contra g
      exact hz' (Finset.mem_inter.mpr ⟨h.mem_through.mpr ⟨hk z hz,g⟩, hz⟩)) x

lemma tail_of (b : Bank h ν f C) (hp : p ≠ 0) (n : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ h.through n, z ∉ s → ∀ x, f z x = 0) :
    Pays ν p (fun x => h.swell (fun z => f z x) - ∑ z ∈ s, f z x) (wallet d C p n) := by
  have g k : Pays ν p (fun x => ∑ z ∈ h.through k \ s, f z x) (wallet d C p n) := by
    refine (b.pay hp n ((h.through k \ s).filter (n ≤ shell ·)) (fun z hz =>
      (Finset.mem_filter.mp hz).2)).congr (.of_forall fun x => ?_)
    refine Finset.sum_subset (Finset.filter_subset ..) (fun z hz hz' => ?_)
    rw [Finset.mem_filter, and_iff_right hz, not_le] at hz'
    obtain ⟨r,t⟩ := Finset.mem_sdiff.mp hz
    exact hs z (h.mem_through.mpr ⟨hz',(h.mem_through.mp r).2⟩) t x
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun k => (g k).meas) (b.ae_residual s)
  exact ⟨hp, (g 0).nonneg, hm,
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun k => (g k).le)
      (fun k => (g k).meas) hm (b.ae_residual s)⟩

lemma tail (b : Bank h ν f C) (hp : p ≠ 0) (n : ℕ) (s : Finset ℂ) (hs : h.through n ⊆ s) :
    Pays ν p (fun x => h.swell (fun z => f z x) - ∑ z ∈ s, f z x) (wallet d C p n) :=
  b.tail_of hp n s (fun _ hz g => (g (hs hz)).elim)

lemma total (b : Bank h ν f C) (hp : p ≠ 0) :
    Pays ν p (fun x => h.swell (fun z => f z x)) (wallet d C p 0) := by
  simpa using b.tail_of hp 0 ∅ (by simp [h.mem_through])

end Bank

/-- Uniform bound on spectral tails. Covers both the full series
(on any positive ray) and the critical-line subseries (on the whole line). -/
structure Current (h : Shoal m d) (a C : ℝ) : Prop where
  nonneg : 0 ≤ C
  pay (Y : ℝ) {p : ℕ} (hp : p ≠ 0) (n : ℕ) (s : Finset ℂ) (hs : ∀ z ∈ s, n ≤ shell z)
      (ha : ∀ z ∈ s, a ≤ Y ∨ z.re = 0) :
    Pays (tile Y) p (fun y => ∑ z ∈ s, slice m z y) (wallet d C p n)

variable {a : ℝ}

lemma Current.day (b : Current h a C) {Y : ℝ} (hY : a ≤ Y) :
    Bank h (tile Y) (slice m) C :=
  ⟨b.nonneg, fun _ => slice_zero,
    fun hp n s hs => b.pay Y hp n s hs (fun _ _ => Or.inl hY)⟩

lemma Current.night (b : Current h a C) (Y : ℝ) :
    Bank h (tile Y) (fun z y => crest m z (phase y)) C := by
  refine ⟨b.nonneg, fun _ hz _ => crest_zero hz _, ?_⟩
  intro p hp n s hs
  have t := b.pay Y hp n (s.filter (fun z => z.re = 0))
    (fun z hz => hs z (Finset.mem_filter.mp hz).1)
    (fun _ hz => Or.inr (Finset.mem_filter.mp hz).2)
  simpa [Finset.sum_filter, crest_phase] using t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
