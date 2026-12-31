module

public import OAI.Analysis.Fourier.Quadrature.TrapezoidalRule
public import OAI.Analysis.AsymptoticField.Growth
public import Mathlib.NumberTheory.Divisors
import OAI.Analysis.AsymptoticField.Symbol.Basic
import OAI.Analysis.AsymptoticField.Saturation
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Sparse palettes

Part of sparse longitude quadrature (Paper I `stroke:quadrature`).
Given countably many small frequency palettes, prescribe a nonnegative exponent
strictly greater than their cardinal exponent. We can choose a grid of size
controlled by the prescribed exponent, which is off resonance with all of the
palettes simultaneously. Use the elementary divisor estimate as in the paper,
and countable saturation. See `avoid_all`.

The palettes we'll need are sums of a "wide" palette (recent-level frequencies)
and `d` copies of a "thin" palette (older frequencies). The thinner the latter,
the higher the allowed degree `d`. See `select_grid`.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Fourier.Quadrature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Quads

open Analysis.AsymptoticField Finset
open scoped Pointwise

/-! ## Divisor estimate -/

section

private lemma bin_bound {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (m + 1) ^ d ≤ d ^ d * 2 ^ m := by
  have h : m + 1 ≤ d * (m / d + 1) := Nat.lt_mul_div_succ _ hd
  calc
    _ ≤ (d * 2 ^ (m / d)) ^ d :=
      Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) _
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul]
      gcongr
      exact Nat.div_mul_le_self _ _

/-- τ(n) ^ d ≤ C(d) n. -/
lemma divisor_bound {d : ℕ} (hd : 0 < d) (n : ℕ) :
    #n.divisors ^ d ≤ (d ^ d) ^ (2 ^ d) * n := by
  by_cases hn : n = 0
  · simp [hn, hd.ne']
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  refine le_trans (b := ∏ p ∈ n.primeFactors,
    (if p < 2 ^ d then d ^ d else 1) * p ^ (n.factorization p)) ?_ ?_
  · apply Finset.prod_le_prod
    intro p hp
    -- Pay a factor d^d for each small prime.
    split_ifs with h
    · have := (Nat.prime_of_mem_primeFactors hp).two_le
      apply (bin_bound hd _).trans
      gcongr
    · rw [one_mul]
      apply (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
      rw [pow_right_comm]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  · rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
    have eq := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at eq
    rw [eq]
    gcongr
    · refine (Finset.card_le_card (t := range (2 ^ d)) ?_).trans (card_range _).le
      exact fun _ h => mem_range.mpr (mem_filter.mp h).2

variable [Scale]

private lemma root_bound {x y : RepresentativeSequence ℕ} (hy : PolyGrowth fun i => (y i : ℝ))
    (h : ∀ d : ℕ, 0 < d → ∃ c, Ev i, x i ^ d ≤ c * y i) :
    (fun i => (x i : ℝ)) ≼ 1 := by
  -- The bound on x^d is always of power a; take d-th roots.
  obtain ⟨a, hy⟩ := hy
  rw [← scalePower_zero, growth_iff_le_scalePower]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 (a / ε))
  obtain ⟨hd, hda⟩ := max_lt_iff.mp hd
  rw [div_lt_iff₀' hε] at hda
  have hd' : 0 < d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ := h d hd'
  have hc' : (fun i => (x i : ℝ) ^ d) ≼ scalePower a := by
    rw [← one_mul (scalePower a)]
    apply (Growth.const (c : ℝ)).mul_bound hy
    internal i
    simp only [norm_pow, Real.norm_natCast]
    exact_mod_cast hc
  have hlt := hc'.lt_scalePower hda
  rw [scalePower_mul_natCast] at hlt
  internal i [hlt]
  rw [norm_pow] at hlt
  exact le_of_pow_le_pow_left₀ hd'.ne' (scalePower_pos ..).le hlt.le

lemma growth_divisors {y : RepresentativeSequence ℕ} (hy : PolyGrowth fun i => (y i : ℝ)) :
    (fun i => (#(y i).divisors : ℝ)) ≼ 1 :=
  root_bound hy (fun _ hd => ⟨_, holds_of_all fun _ => divisor_bound hd _⟩)

end

/-! ## Avoidance lemma -/

variable [Scale]

/-- A palette small in number and of polynomial frequency. -/
structure Sparse (a : ℝ) (S : RepresentativeSequence (Finset ℤ)) : Prop where
  card : (fun i => (#(S i) : ℝ)) ≼ scalePower a
  freq (k : RepresentativeSequence ℤ) : (Ev i, k i ∈ S i) → PolyGrowth fun i => (k i : ℝ)

variable {a b : ℝ} {S T : RepresentativeSequence (Finset ℤ)}

lemma Sparse.mono (hs : Sparse a S) (h : a ≤ b) : Sparse b S :=
  ⟨hs.card.mono_scalePower h, hs.freq⟩

lemma Sparse.add (hs : Sparse a S) (ht : Sparse b T) :
    Sparse (a + b) (fun i => S i + T i) where
  card := by
    apply hs.card.mul_bound_scalePower ht.card
    internal i
    simp only [Real.norm_natCast]
    exact_mod_cast Finset.card_add_le
  freq k hk := by
    simp only [Finset.mem_add] at hk
    nonstandard at hk
    obtain ⟨x, hx, y, hy, e⟩ := hk
    apply ((hs.freq x hx).add (ht.freq y hy)).congr
    internal i [e]
    simp [← e]

/-- Integer ceiling for a power scale. -/
def cut (a : ℝ) : RepresentativeSequence ℕ := fun i => ⌈scalePower a i⌉₊

lemma le_cut (a : ℝ) (i : ℕ) : scalePower a i ≤ cut a i :=
  Nat.le_ceil _

lemma growth_cut (ha : 0 ≤ a) : (fun i => (cut a i : ℝ)) ≼ scalePower a := by
  apply (Growth.refl (scalePower a)).add_bound (growth_scalePower ha)
  internal i
  simpa [Real.norm_eq_abs, abs_scalePower,
    scalePower_zero] using! (Nat.ceil_lt_add_one (scalePower_pos a i).le).le

/-- The set of grid sizes forbidden by a palette: positive divisors
of nonzero frequencies (`Nat` uses the empty divisor set for 0). -/
private def bad (S : Finset ℤ) := S.biUnion fun k => k.natAbs.divisors

private lemma Sparse.bad_growth (hs : Sparse a S) :
    (fun i => (#(bad (S i)) : ℝ)) ≼ scalePower a := by
  have h (k : RepresentativeSequence ℤ) (hk : Ev i, k i ∈ S i) :
      (fun i => (#(k i).natAbs.divisors : ℝ)) ≼ 1 := by
    apply growth_divisors
    simpa using! (hs.freq k hk).mag
  apply Growth.trans _ hs.card
  have cnt := Growth.sum_internal_const (f := fun _ (k : ℤ) => (#k.natAbs.divisors : ℝ)) h
  simp only [Pi.one_apply, one_mul] at cnt
  apply cnt.mono
  internal i
  rw [Real.norm_natCast]
  apply le_trans _ (Real.le_norm_self _)
  exact_mod_cast Finset.card_biUnion_le

/-- Simultaneous avoidance of countably many sparse palettes. -/
lemma avoid_all {ι : Type*} [Countable ι]
    {L : ι → RepresentativeSequence (Finset ℤ)} (hs : ∀ d, Sparse a (L d))
    (hab : a < b) (hb : 0 ≤ b) :
    ∃ n : RepresentativeSequence ℕ, (Ev i, 0 < n i) ∧ (fun i => (n i : ℝ)) ≼ scalePower b ∧
      ∀ d, Ev i, Trapezoidal.Avoid (n i) (L d i) := by
  let W i := Ioc 0 (cut b i)
  have inhabitedGrid : ∀ i, Nonempty (W i) := fun _ =>
    ⟨⟨_, mem_Ioc.mpr ⟨Nat.ceil_pos.mpr (scalePower_pos ..), le_rfl⟩⟩⟩
  suffices ∃ n : ∀ i, W i, ∀ d, Ev i, Trapezoidal.Avoid (n i) (L d i) by
    obtain ⟨n, hn⟩ := this
    have size i := mem_Ioc.mp (n i).property
    refine ⟨_, holds_of_all (fun i => (size i).1), (growth_cut hb).mono ?_, hn⟩
    internal i
    simp only [Real.norm_natCast]
    exact_mod_cast (size i).2
  apply saturation_countable (fun d => .ev (fun i (n : W i) => Trapezoidal.Avoid n (L d i)))
  intro s
  -- For finitely many palettes, counting suffices.
  have ex : Ev i, ∃ n : W i, ∀ d ∈ s, Trapezoidal.Avoid n (L d i) := by
    have cnt := (Growth.sum (fun d (_ : d ∈ s) => (hs d).bad_growth)).lt_scalePower hab
    internal i
    have lt : #(s.biUnion fun d => bad (L d i)) < #(W i) := by
      rw [Finset.sum_apply] at cnt
      rw [Nat.card_Ioc, tsub_zero]
      refine Finset.card_biUnion_le.trans_lt ?_
      exact_mod_cast ((Real.le_norm_self _).trans_lt cnt).trans_le (le_cut b i)
    obtain ⟨n, hn, ne⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨⟨n, hn⟩, fun d hd k hk hk0 dvd => ne (mem_biUnion.mpr ⟨d, hd, ?_⟩)⟩
    exact mem_biUnion.mpr ⟨k, hk, Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd.mp dvd, Int.natAbs_ne_zero.mpr hk0⟩⟩
  obtain ⟨n, hn⟩ := holds_exists_dep.mp ex
  exact ⟨n, fun d hd => hn.mono (fun _ h => h d hd)⟩

/-! ## Multiscale palettes -/

/-- Palette for frequencies up to n^a (rounded up), dilated by M^l at any level. -/
def palette (M J : RepresentativeSequence ℕ) (a : ℝ) : RepresentativeSequence (Finset ℤ) := fun i =>
  image₂ (fun k l => k * ((M i ^ l : ℕ) : ℤ)) (Trapezoidal.window (cut a i)) (range (J i + 1))

variable {M J : RepresentativeSequence ℕ}

lemma mem_palette {i : ℕ} {k : ℤ} {l : ℕ} (hk : k ∈ Trapezoidal.window (cut a i)) (hl : l ≤ J i) :
    k * ((M i ^ l : ℕ) : ℤ) ∈ palette M J a i :=
  mem_image₂_of_mem hk (mem_range.mpr (Nat.lt_succ_of_le hl))

lemma zero_palette (i : ℕ) : 0 ∈ palette M J a i := by
  have h : 0 ∈ Trapezoidal.window (cut a i) := mem_Icc.mpr (by omega)
  simpa using mem_palette (M := M) h (Nat.zero_le (J i))

lemma neg_palette {i : ℕ} {k : ℤ} (hk : k ∈ palette M J a i) :
    -k ∈ palette M J a i := by
  obtain ⟨k, hk', l, hl, rfl⟩ := mem_image₂.mp hk
  rw [← neg_mul]
  exact mem_image₂_of_mem (by simpa only [Trapezoidal.mem_window, abs_neg] using hk') hl

omit [Scale] in
lemma card_window (T : ℕ) : #(Trapezoidal.window T) = T + T + 1 := by
  rw [Trapezoidal.window, Int.card_Icc]
  omega

lemma growth_window (ha : 0 ≤ a) :
    (fun i => (#(Trapezoidal.window (cut a i)) : ℝ)) ≼ scalePower a := by
  convert ((growth_cut ha).add (growth_cut ha)).add (growth_scalePower ha) using 1
  rw [scalePower_zero]
  funext i
  simp [card_window]

/-- Allowed winding scales (the sparse quadrature theorem will
additionally impose M subpower). -/
structure Levels (M J : RepresentativeSequence ℕ) : Prop where
  base : Ev i, 2 ≤ M i
  poly : PolyGrowth fun i => (M i : ℝ) ^ J i

lemma Levels.one (h : Levels M J) : Ev i, (1 : ℝ) ≤ M i :=
  h.base.mono fun _ hi => by exact_mod_cast le_trans (by decide) hi

lemma Levels.growth_max (h : Levels M J) :
    (fun i => ((J i + 1 : ℕ) : ℝ)) ≼ 1 := by
  apply root_bound (y := fun i => M i ^ J i)
  · simpa using h.poly
  intro d hd
  use d ^ d
  have hm := h.base
  internal i
  apply (bin_bound hd _).trans
  gcongr

lemma sparse_palette (h : Levels M J) (ha : 0 ≤ a) : Sparse a (palette M J a) where
  card := by
    rw [← mul_one (scalePower a)]
    apply (growth_window ha).mul_bound h.growth_max
    internal i
    simp only [Real.norm_natCast]
    rw [← Nat.cast_mul, Nat.cast_le, ← card_range (J i + 1)]
    exact card_image₂_le ..
  freq k hk := by
    apply (growth_cut ha).polyGrowth.mul_bound h.poly
    have hb := h.one
    internal i
    obtain ⟨k', hk', l, hl, he⟩ := mem_image₂.mp hk
    rw [← he]
    push_cast
    rw [norm_mul, norm_pow, norm_pow, Real.norm_natCast, Real.norm_natCast, Real.norm_eq_abs]
    have hl' : l ≤ J i := Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact mul_le_mul (by exact_mod_cast Trapezoidal.mem_window.mp hk') (pow_le_pow_right₀ hb hl')
      (by positivity) (by positivity)

/-- Wide palette plus `d` thin palettes. -/
def ladder (M J : RepresentativeSequence ℕ) (w s : ℝ) : ℕ → RepresentativeSequence (Finset ℤ)
  | 0 => palette M J w
  | d + 1 => fun i => ladder M J w s d i + palette M J s i

variable {w s : ℝ}

lemma subset_ladder (d i : ℕ) :
    palette M J w i ⊆ ladder M J w s d i := by
  induction d with
  | zero => exact subset_rfl
  | succ d ih => exact ih.trans (subset_add_left _ (zero_palette _))

lemma add_ladder {d i : ℕ} (k : ℤ) (hk : k ∈ ladder M J w s d i)
    (l : ℤ) (hl : l ∈ palette M J s i) :
    k + l ∈ ladder M J w s (d + 1) i ∧ k - l ∈ ladder M J w s (d + 1) i :=
  ⟨Finset.add_mem_add hk hl, Finset.add_mem_add hk (neg_palette hl)⟩

lemma sparse_ladder (h : Levels M J) (hw : 0 < w) (hs : 0 < s) (d : ℕ) :
    Sparse (w + d * s) (ladder M J w s d) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact sparse_palette h hw.le
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ih.add (sparse_palette h hs.le)

/-- Allocate the margin over the wide palette: use frequency
cardinality exponent `c` strictly below the target grid exponent `b`,
so for degree `d` we can afford, say, `s = (c-w)/(d+1)`. -/
lemma select_grid (h : Levels M J) (hw : 0 < w) (hb : w < b) :
    ∃ n : RepresentativeSequence ℕ, (Ev i, 0 < n i) ∧ (fun i => (n i : ℝ)) ≼ scalePower b ∧
      ∀ d : ℕ, ∃ s > 0, Ev i, Trapezoidal.Avoid (n i) (ladder M J w s d i) := by
  obtain ⟨c, hwc, hc⟩ := exists_between hb
  have hw' := sub_pos.mpr hwc
  let s (d : ℕ) := (c - w) / (d + 1)
  have hs (d : ℕ) : 0 < s d := by unfold s; positivity
  have sparse (d : ℕ) : Sparse c (ladder M J w (s d) d) := by
    apply (sparse_ladder h hw (hs d) _).mono
    have he' : s d * (d + 1) = c - w := div_mul_cancel₀ _ (by positivity)
    linarith [hs d]
  obtain ⟨n, hn, hn', hav⟩ := avoid_all sparse hc (hw.trans hb).le
  exact ⟨n, hn, hn', fun d => ⟨s d, hs d, hav d⟩⟩

end VorticityPreparation.Quads

end

end OAI.MathematicalPhysics.NavierStokes
