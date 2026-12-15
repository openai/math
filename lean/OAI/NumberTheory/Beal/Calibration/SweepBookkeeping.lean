module

public import OAI.NumberTheory.Beal.Calibration.SweepSetup

public section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}

private def leafTerm (s : SweepData K q A J) (a : A) : ℝ :=
  s.base * s.vol a

private def bandTerm (s : SweepData K q A J) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (s.top - (s.reb j).f a)

private def markerTerm (s : SweepData K q A J) (a : A) : ℝ :=
  2 * ∑ j ∈ s.labels a, (s.P.angle.leaf (s.band j)).len * (s.top - s.base)

private def padTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)

private def rewardTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)

private theorem pred_split :
    s.pred = (𝔼 a, s.h a * s.vol a) + 𝔼 a, s.bandTerm a := by
  rw [pred, ← Finset.expect_add_distrib]
  simp only [vol, bandTerm, band, labels, Finset.sum_filter]

private theorem leafCost_eq (hs : s.Valid g) :
    s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a := by
  unfold leafCost leafTerm vol
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Embeddings.card]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have he : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  simp only [← Finset.mul_sum, Leaf.width, ← Finset.sum_div]
  field_simp

omit [Fintype A] in
private theorem band_bound
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    (H : ℝ) (a : A) :
    s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
      s.bandTerm a + Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) := by
  unfold markerTerm padTerm rewardTerm bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (s.labels a).card_le_univ)
    (mul_nonneg (mul_nonneg (by norm_num) s.P.angle.pos.le) (sub_nonneg.mpr ht))))
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw := mul_le_mul_of_nonneg_right (hL (s.band j)) (sub_nonneg.mpr ht)
  have hf := mul_le_mul_of_nonneg_left
    (show (s.reb j).f a ≤ s.level a j from le_max_right ..) (s.band j).len_pos.le
  linear_combination 2 * hw + 2 * hf

private theorem vol_bound (hs : s.Valid g) (a : A) :
    s.vol a ≤ finrank ℚ K * g.r 600000 := by
  unfold vol
  refine (Finset.sum_le_sum fun σ _ => (hs.len σ a).2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, le_refl]

omit [Fintype A] [DecidableEq A] [Fintype J] in
private theorem depth_id (s : SweepData K q A J) (a : A) :
    s.depth a = s.h a + max (s.base - s.h a) 0 := by
  unfold depth
  rw [add_max, add_sub_cancel, add_zero]

private theorem leaf_bound (hs : s.Valid g) (a : A) (c : ℝ) :
    s.leafTerm a + (s.depth a - s.base) * (s.vol a + c) ≤
      (s.h a * s.vol a + max (s.base - s.h a) 0 * (finrank ℚ K * g.r 600000)) +
        (s.depth a - s.base) * c := by
  have h := mul_le_mul_of_nonneg_left (vol_bound hs a) (le_max_right (s.base - s.h a) 0)
  rw [leafTerm, depth_id]
  linear_combination h

variable [Nonempty A]

private theorem depth_mean (hs : s.Valid g) :
    (𝔼 a, (s.depth a - s.base)) ≤ g.r 6000 + g.r (-9_000_000) := by
  simp only [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  linear_combination hs.mean + hs.tail

private theorem cost_norm (hs : s.Valid g) (H c e : ℝ) :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A) =
      ((𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c))) +
        (𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a))) +
      e / s.P.angle.ω := by
  rw [leafCost_eq hs]
  unfold markerCost markerTerm entropy padding padTerm reward rewardTerm
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have hω := s.P.angle.omega_pos
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q w n l m c p r : ℝ, 0 < q → 0 < w → 0 < n →
      (q*w*l + 2*q*w*m + (q*(w*c) + q*n*e) + q*w*p - q*w*r)/(q*w*n) =
        (l+c)/n + (2*m+p-r)/n + e/w from
    this _ _ _ _ _ _ _ _ hq hω (by positivity)
  intros
  field_simp
  ring

/-- Bill the dither inequality. -/
theorem dither_testPrice (hs : s.Valid g)
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost : ℝ} (hc : 0 ≤ c)
    (hd : cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e + s.padding H) :
    cost / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
        e / s.P.angle.ω) := by
  have hω := s.P.angle.omega_pos
  refine (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd) (by positivity)).trans ?_
  rw [cost_norm hs, pred_split]
  refine le_trans (add_le_add (add_le_add
    (Finset.expect_le_expect (fun a _ => leaf_bound hs a c))
    (Finset.expect_le_expect (fun a _ => band_bound ht hL H a))) le_rfl) ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  grw [hs.tail, depth_mean hs]
  exact le_of_eq (by abel)

end SweepData
end OAI.NumberTheory.Beal.Calibration
