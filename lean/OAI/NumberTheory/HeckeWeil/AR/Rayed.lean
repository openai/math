module

public import OAI.NumberTheory.HeckeWeil.AR.TitsMetric

/-!
# Criteria for approximate rays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

lemma isRay_of_radial {x : ℝ → X}
    (h : ∀ t, 0 < t → ∀ s, 0 ≤ s → s ≤ t → chord (x 0) (x t) (fraction s t) = x s) :
    IsRay x := by
  intro s t hs ht
  obtain ⟨u, h1, hs', ht'⟩ : ∃ u : ℝ, 1 ≤ u ∧ s ≤ u ∧ t ≤ u :=
    ⟨1 + s + t, by linarith, by linarith, by linarith⟩
  have hu := zero_lt_one.trans_le h1
  rw [← h _ hu _ hs hs', ← h _ hu _ ht ht', ← h _ hu _ zero_le_one h1, dist_chord_time,
    dist_comm (x 0) (chord ..), dist_chord_left, Subtype.dist_eq, Real.dist_eq,
    fraction_eq hs hs', fraction_eq ht ht', fraction_eq zero_le_one h1, ← sub_div,
    abs_div, abs_of_pos hu]
  ring

namespace Rayed

/-- If a path is asymptotically compatible with radial contractions (with `o(s)`
error at contracted time s), drawing back to any fixed time gives a Cauchy net,
yielding a ray with sublinear tracking error. -/
lemma of_radial {x : ℝ → X}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ t, s ≤ t →
      dist (x s) (chord 0 (x t) (fraction s t)) ≤ ε * s) :
    Rayed x := by
  have hz (r : ℝ) :
      ∃ p, Tendsto (fun t => chord 0 (x t) (fraction r t)) atTop (𝓝 p) := by
    rcases le_or_gt r 0 with hr | hr
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [fraction_nonpos hr ht, chord_zero]
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop r).and (h (ε / r / 2) (by positivity))).exists
    have hs0 := hr.trans_le hs
    refine ⟨s, fun t ht => ?_⟩
    rw [fraction_trans hs0 hs ht, ← chord_chord_tip, dist_comm]
    apply (dist_chord_tip ..).trans_lt
    apply (mul_le_mul_of_nonneg_left (hs' _ ht) (fraction r s).2.1).trans_lt
    rw [fraction_eq hr.le hs]
    exact lt_of_eq_of_lt (by field_simp) (half_lt_self hε)
  choose p hp using hz
  have h0 {r} (hr : r ≤ 0) : p r = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hp r) tendsto_const_nhds (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [fraction_nonpos hr ht, chord_zero])
  have hr : IsRay p := by
    refine isRay_of_radial (fun s hs r _ hrs => ?_)
    rw [h0 le_rfl]
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_chord tendsto_const_nhds (hp s) tendsto_const_nhds) (hp r)
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [chord_chord_tip, ← fraction_trans hs hrs ht]
  refine ⟨⟨p, hr, @h0⟩, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), h (ε / 2) (by positivity)] with s hs hs'
  have he : dist (x s) (p s) ≤ ε / 2 * s :=
    le_of_tendsto (tendsto_const_nhds.dist (hp s))
      ((eventually_ge_atTop s).mono fun _ ht => hs' _ ht)
  change dist (dist (x s) (p s) / s) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ hs).mpr he) (half_lt_self hε)

/-- In particular, enough to control this error (squared) by the defect in
squared distance contraction of two rays. -/
lemma of_pair {x : ℝ → X} (a b : Tits X) (c : ℝ)
    (h : ∀ s t, 0 < s → s ≤ t →
      dist (x s) (chord 0 (x t) (fraction s t)) ^ 2 ≤
        c * (((fraction s t : ℝ) * dist (a t) (b t)) ^ 2 - dist (a s) (b s) ^ 2)) :
    Rayed x := by
  let f (s : ℝ) := c * (dist (a s) (b s) / s) ^ 2
  have hf : CauchySeq f := ((a.tends b).pow 2 |>.const_mul c).cauchySeq
  refine of_radial fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε ^ 2) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop N] with s hs hs'
  intro t ht
  have hd : f t - f s ≤ ε ^ 2 :=
    (le_abs_self _).trans (hN t (hs'.trans ht) s hs').le
  refine le_of_sq_le_sq ((h s t hs ht).trans ?_) (by positivity)
  rw [fraction_eq hs.le ht, mul_pow ε]
  refine Eq.le ?_ |>.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg s))
  have ht0 := hs.trans_le ht
  unfold f
  field_simp

end Rayed

lemma IsRay.rayed {x : ℝ → X} (hx : IsRay x) : Rayed x := by
  refine Rayed.of_radial fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (size (x 0) / ε)] with s hs hs'
  intro t ht
  rw [← hx.chord_fraction hs ht]
  exact (dist_chord_base_le ..).trans ((div_le_iff₀' hε).mp hs')

variable {Y Z : Type*} [Cat Y] [Cat Z] {x : ℝ → X} {y : ℝ → Y}

lemma Heads.map₂ {f : X → Y → Z}
    (hf : ∀ x x' y y', Dist.dist (f x y) (f x' y') ≤ Dist.dist x x' + Dist.dist y y')
    {a b e} (hx : Heads x a) (hy : Heads y b)
    (h : Heads (fun t => f (a t) (b t)) e) :
    Heads (fun t => f (x t) (y t)) e := by
  unfold Heads at hx hy
  have hc := hx.add hy
  rw [zero_add] at hc
  refine h.of_bound hc ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hf ..) ht

lemma Rayed.map₂ {f : X → Y → Z}
    (hf : ∀ x x' y y', dist (f x y) (f x' y') ≤ dist x x' + dist y y')
    (hr : ∀ (a : Tits X) (b : Tits Y), Rayed (fun t => f (a t) (b t)))
    (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => f (x t) (y t)) :=
  (Heads.map₂ hf hx.heading hy.heading (hr _ _).heading).rayed

lemma Rayed.map₂_affine {f : X → Y → Z}
    (hf : ∀ x x' y y', dist (f x y) (f x' y') ≤ dist x x' + dist y y')
    (hg : ∀ x x' y y' t, f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t)
    (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => f (x t) (y t)) := by
  refine hx.map₂ hf (fun a b => ?_) hy
  refine IsRay.rayed (isRay_of_radial fun t _ s hs hst => ?_)
  rw [← hg, a.isRay.chord_fraction hs hst, b.isRay.chord_fraction hs hst]

lemma Rayed.map {f : X → Y} (hx : Rayed x) (hf : Isometry f) :
    Rayed (fun t => f (x t)) :=
  map₂_affine (f := fun x _ => f x)
    (fun _ _ _ _ => (hf.dist_eq ..).le.trans (le_add_of_nonneg_right dist_nonneg))
    (fun x x' _ _ t => hf.map_chord x x' t) hx hx

end OAI.NumberTheory.HeckeWeil.AR
