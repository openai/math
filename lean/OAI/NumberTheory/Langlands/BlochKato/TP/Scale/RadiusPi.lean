module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-!
# Cap-radius gauges for products and sparse mixing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

variable {E : Point} {M : ℕ} {C : ℝ} {I : Type}

open Point

theorem force_family [Finite I] {c : I → ℝ} {P : I → E.M → Prop}
    (h : ∀ i, E.Force (c i) (P i)) :
    E.Force (∑ᶠ i, c i) (fun m => ∀ i, P i m) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact Force.pi h

lemma Radius.pi [Finite I] {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module E.R (V i)]
    {v : I → ℝ} {P : ∀ i, ℝ → Set (V i)}
    (hM : 0 < M) (hc : 1 ≤ C) (h : ∀ i, Radius E M (v i) C (P i)) :
    Radius E M (∑ᶠ i, v i) C (fun r => {x : ∀ i, V i | ∀ i, x i ∈ P i r}) where
  nonneg := by
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun i _ => (h i).nonneg
  one_le := hc
  zero i := (h i).zero
  stable hr m _ hx i := (h i).stable hr m (hx i)
  mono hr e _ hx i := (h i).mono hr e (hx i)
  add hr _ _ hx hy i := (h i).add hr (hx i) (hy i)
  zsmul hr n hn _ hx i := (h i).zsmul hr n hn (hx i)
  detect hr _ hn e x hx := funext fun i => (h i).detect hr hn e (x i) (hx i)
  cover {p} hp hd {H} hH := by
    let := Fintype.ofFinite I
    let t := fun a => C*a*(1 + Real.log M)/H
    have ht : t (∑ᶠ i, v i) = ∑ i, t (v i) := by
      simp only [t, finsum_eq_sum_of_fintype, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    change _ ≤ ENNReal.ofReal (t _)
    rw [ht]
    refine Force.h_le fun x _ => ?_
    let r := (H * (p:ℝ)) ^ C
    have hi (i : I) : E.Force (t (v i)) (fun m => ∃ y, m • x i - p • y ∈ P i r) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM)
      have := (h i).nonneg
      exact Force.of_h (by positivity) ((h i).cover hp hd hH) (Set.mem_univ (x i))
    exact (Force.pi hi).imp fun _ g => ⟨fun i => (g i).choose, fun i => (g i).choose_spec⟩

variable {V : Type} [AddCommGroup V] [Module E.R V] {v : ℝ} {P : ℝ → Set V}

lemma Radius.sum (h : Radius E M v C P) {r : ℝ} (hr : 1 ≤ r) {s : Finset I} {k : ℕ}
    (hs : s.card ≤ 2 ^ k) {x : I → V} (hx : ∀ i ∈ s, x i ∈ P r) :
    (∑ i ∈ s, x i) ∈ P (C^k * r) := by
  classical
  induction k generalizing s with
  | zero =>
      rw [pow_zero, one_mul]
      rw [pow_zero] at hs
      rcases lt_or_eq_of_le hs with hs | hs
      · rw [Finset.card_eq_zero.mp (by omega : s.card = 0), Finset.sum_empty]
        exact h.mono le_rfl hr h.zero
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
        rw [Finset.sum_singleton]
        exact hx i (by simp)
  | succ k ih =>
      obtain ⟨t, ht, e⟩ := Finset.exists_subset_card_eq (min_le_right (2^k) s.card)
      rw [← Finset.sum_sdiff ht, pow_succ', mul_assoc]
      refine h.add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_le) hr) ?_ ?_
      · apply ih
        · rw [Finset.card_sdiff_of_subset ht]
          rw [pow_succ] at hs
          omega
        · exact fun i hi => hx i (Finset.mem_sdiff.mp hi).1
      · exact ih (by rw [e]; exact min_le_left ..) fun i hi => hx i (ht hi)

/-- Sparse linear combination framed in a common ambient module. -/
lemma Radius.sparse [Finite I] (h : Radius E M v C P) {r : ℝ} (hr : 1 ≤ r)
    {W : Type} [AddCommGroup W] [Module E.R W] (f : V →ₗ[E.R] W)
    {x : I → W} {a : I → ℤ} {k : ℕ}
    (ha : (∑ᶠ i, |(a i : ℝ)|) ≤ 2^k)
    (hx : ∀ i, a i ≠ 0 → ∃ y ∈ P r, f y = x i) :
    ∃ y ∈ P (C^k * (C * 2^k) * r), f y = ∑ᶠ i, a i • x i := by
  classical
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype] at ha ⊢
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  have lb (i : I) (hi : i ∈ s) : (1:ℝ) ≤ |(a i : ℝ)| := by
    have := abs_pos.mpr (Finset.mem_filter.mp hi).2
    exact_mod_cast (show (1:ℤ) ≤ |a i| by omega)
  have hs : s.card ≤ 2 ^ k := by
    have e : (s.card:ℝ) ≤ 2 ^ k := calc
      _ = ∑ _ ∈ s, (1:ℝ) := by simp
      _ ≤ _ := le_trans (Finset.sum_le_sum lb) (le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)) ha)
    exact_mod_cast e
  choose! y hy hy' using hx
  refine ⟨∑ i ∈ s, a i • y i, ?_, ?_⟩
  · rw [mul_assoc]
    have hc := h.one_le
    have le {b} (hb : (1:ℝ) ≤ b) : 1 ≤ C*b*r :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hb) hr
    refine h.sum (le (one_le_pow₀ (by norm_num))) hs ?_
    intro i hi
    have ne := (Finset.mem_filter.mp hi).2
    have bd : |(a i : ℝ)| ≤ 2^k :=
      le_trans (Finset.single_le_sum (f := fun i => |(a i : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) ha
    exact h.mono (le (lb i hi)) (by gcongr) (h.zsmul hr _ ne (hy i ne))
  · rw [map_sum]
    refine (Finset.sum_congr rfl (g := fun i => a i • x i) ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) ?_)
    · intro i hi
      rw [map_zsmul, hy' i (Finset.mem_filter.mp hi).2]
    · intro i _ hi
      simp [s] at hi
      simp [hi]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
