module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripFlag

/-!
# Lattice valuing a continuous flag at nearly linear rates

We discretize a monotone flag of generic cuts, uniformly measured by rank,
pricing via a lattice in specialization. Offer at most the nominal value;
win up to a uniform error; bound the total cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac
open Place

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] {A : R.Bundle}

/-- A lattice for a linearly valued input flag with fee rate r.
Offers at most nominal value, wins up to uniform error ε;
also clipped by any fee threshold. -/
structure Uniform (X : ℝ → A.Cut) (w r ε : ℝ) (x : v.Lat A) : Prop where
  offered : s.Offered x (fun u Y => ∃ t ∈ Set.Icc 0 w, u = -(r*t) ∧ Y = X t)
  wins (t : ℝ) : 0 ≤ t → s.Wins x (-(r * (t+ε))) (X t)
  clip (t : ℝ) : 0 ≤ t → x ≤ s.strip (-(r*t)) 0 A (X t)
  upper : x ≤ 0
  lower : v.scalarLat A (-(r*w)) ≤ x
  cost : -(r * (w^2/2 + w*ε)) ≤ Ranked.rk x


theorem rank_gain_strip {x : v.Lat A} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi : x ≤ v.scalarLat A b) (Y : A.Cut) :
    Ranked.rk x + (c-b) * R.rank Y.obj ≤ Ranked.rk (x ⊔ s.strip a c A Y) := by
  have hinter : x ⊓ s.strip a c A Y ≤ s.strip a b A Y := by
    rw [← s.strip_inf_scalar hab hbc]
    exact le_inf inf_le_right (inf_le_left.trans hi)
  have h := rk_mono hinter
  have e := rk_sup_add_rk_inf x (s.strip a c A Y)
  rw [rank_strip, min_eq_left hab, width, max_eq_left (sub_nonneg.mpr hab)] at h
  rw [rank_strip, min_eq_left (hab.trans hbc), width,
    max_eq_left (sub_nonneg.mpr (hab.trans hbc))] at e
  linarith

private structure Segment (X : ℝ → A.Cut) (w r ε t : ℝ) (x : v.Lat A) : Prop where
  offered : s.Offered x (fun u Y => ∃ k ∈ Set.Icc 0 w, u = -(r*k) ∧ Y = X k)
  wins (k : ℝ) : t ≤ k → s.Wins x (-(r * (k+ε))) (X k)
  start : s.Wins x (-(r*t)) (X t)
  upper : x ≤ v.scalarLat A (-(r*t))
  lower : v.scalarLat A (-(r*w)) ≤ x
  cost : -(r * (w^2/2 + t^2/2 + (w-t)*ε)) ≤ Ranked.rk x


variable {X : ℝ → A.Cut} {w r ε : ℝ}
  (hw : 0 ≤ w) (hr : 0 ≤ r) (he : 0 < ε)
  (mono : Monotone X) (top : X w = ⊤)
  (rank : ∀ t ∈ Set.Icc 0 w, R.rank (X t).obj = t)

include hw hr he mono top rank

omit mono in
private theorem last_segment :
    Segment s X w r ε w (v.scalarLat A (-(r*w))) where
  offered := by
    intro P _ _ h step
    rw [← s.strip_top (-(r*w)-h), ← top]
    exact step _ _ ⟨w, ⟨hw, le_rfl⟩, rfl, rfl⟩
  wins k hk := (wins_top.mpr le_rfl).mono le_rfl
    (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hr)) le_top
  start := by rw [top]; exact wins_top.mpr le_rfl
  upper := le_rfl
  lower := le_rfl
  cost := by
    have h : A.rank = w := by
      have := rank w ⟨hw, le_rfl⟩
      rw [top] at this
      exact (Sb.rk_top A.gen).symm.trans this
    rw [Lat.scalarLat_eq, rk_shift, Lat.rank_zero, Lat.mass, h]
    exact le_of_eq (by ring)


omit hw top in
private theorem add_segment {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ w)
    (gap : u ≤ t+ε) {x : v.Lat A} (seg : Segment s X w r ε u x) :
    Segment s X w r ε t (x ⊔ s.strip (-(r*w)) (-(r*t)) A (X t)) := by
  have tu := neg_le_neg (mul_le_mul_of_nonneg_left htu hr)
  have uw := neg_le_neg (mul_le_mul_of_nonneg_left hu hr)
  have tw := uw.trans tu
  refine ⟨?_, ?_, ⟨_, le_sup_right⟩,
    sup_le (seg.upper.trans (Lat.scalar_mono tu)) (s.strip_upper _ _ _ _),
    seg.lower.trans le_sup_left, ?_⟩
  · intro P down sup h step
    have px := seg.offered P down sup h step
    apply sup _ _ px
    have ph := step _ _ ⟨t, ⟨ht, htu.trans hu⟩, rfl, rfl⟩
    rcases le_total (-(r*w)) (-(r*t)-h) with hh | hh
    · exact down _ _ (s.strip_mono_left hh) ph
    · rw [← s.strip_sup_scalar hh tw]
      exact sup _ _ ph (down _ _ seg.lower px)
  · intro k hk
    rcases le_total k u with h | h
    · exact seg.start.mono le_sup_left
        (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hr)) (mono h)
    · exact (seg.wins _ h).mono le_sup_left le_rfl le_rfl
  · apply le_trans _ (s.rank_gain_strip uw tu seg.upper _)
    rw [rank t ⟨ht, htu.trans hu⟩]
    linarith [seg.cost, mul_nonneg (mul_nonneg hr (sub_nonneg.mpr htu))
      (show 0 ≤ 2*ε-(u-t) by linarith)]

theorem exists_uniform : ∃ x : v.Lat A, s.Uniform X w r ε x := by
  have aux (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (htw : t ≤ w) (hn : w ≤ t + n*ε) :
      ∃ x, Segment s X w r ε t x := by
    induction n generalizing t with
    | zero =>
      have : t = w := le_antisymm htw (by simpa using hn)
      rw [this]
      exact ⟨_, last_segment s hw hr he top rank⟩
    | succ n ih =>
      have gap : t ≤ min (t+ε) w := le_min (by linarith) htw
      obtain ⟨x, seg⟩ := ih _ (ht.trans gap) (min_le_right _ _) (by
        rw [Nat.cast_succ] at hn
        rw [← min_add_add_right]
        exact le_min (by linarith) (le_add_of_nonneg_right (by positivity)))
      exact ⟨_, add_segment s hr he mono rank ht gap (min_le_right _ _) (min_le_left _ _) seg⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (w/ε)
  obtain ⟨x, seg⟩ := aux n 0 le_rfl hw (by simpa using ((div_lt_iff₀ he).mp hn).le)
  refine ⟨x, seg.offered, seg.wins, ?_, by simpa [scalarLat_zero] using seg.upper,
    seg.lower, by simpa using seg.cost⟩
  intro t ht
  have rt := mul_nonneg hr ht
  apply seg.offered.le_of_strip (r*t)
  rintro _ _ ⟨k, ⟨hk, _⟩, rfl, rfl⟩
  rcases le_total k t with h | h
  · exact (s.monotone_strip _ _ _ (mono h)).trans ((s.strip_mono_right
      (neg_nonpos.mpr (mul_nonneg hr hk))).trans (s.strip_mono_left (by
        linarith [mul_nonneg hr hk])))
  · apply (s.strip_upper _ _ _ _).trans
    apply le_trans _ (s.strip_lower _ _ _ _)
    rw [min_eq_left (neg_nonpos.mpr rt)]
    exact Lat.scalar_mono (neg_le_neg (mul_le_mul_of_nonneg_left h hr))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

