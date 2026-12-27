module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Posterior

/-!
# Thermal packing: growth and extraction

We work on any optimal trial extension. At each scale, expand cost
growth under an actual move followed by stabilization by grading. In
the limit this gives a predictor at low loss. Cross-scale comparison
keeps the (shrunk) predictors close throughout. At the smallest scale
we have the strongest tax bound; at scale one this forces a low
**residual** (single-predictor squared error). Finish by posterior
purification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

namespace Trial

variable {s : Setup} {p : s.Path} (e : Trial p) {c : ℝ}

/-! ### Cost expansion limits -/

lemma gain_sum_lim :
    Tendsto (fun n =>
      ∑ l, s.v l * (((s.G l).sq s.probe.vol / 2 - s.δ) * ((p.B n).μ l ⊤ / (p.B n).d)))
      cold (𝓝 (e.meanSq s.G / 2 - s.δ)) := by
  have he (l) : Tendsto (fun n => (p.B n).μ l ⊤ / (p.B n).d) cold
      (𝓝 (e.q.ν l ⊤)) := by
    rw [← map_top e.old, e.ν_old]
    exact p.ν_lim l ⊤
  have hu : (∑ l, s.v l * e.q.ν l ⊤) * s.δ = s.δ := by rw [e.q.ν_mix, e.q.ν_unit, one_mul]
  have h : e.meanSq s.G / 2 - s.δ =
      ∑ l, s.v l * (((s.G l).sq s.probe.vol / 2 - s.δ) * e.q.ν l ⊤) := by
    conv_lhs => rhs; rw [←hu]
    rw [meanSq, Finset.sum_div, Finset.sum_mul, ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [sq_lift]; ring
  rw [h]
  exact tendsto_finsetSum _ fun l _ => ((he l).const_mul _).const_mul _

lemma gain_lim (c) :
    Tendsto (fun n => (p.B n).gain (p.u c n)) cold
      (𝓝 (e.meanSq s.G / 2 - s.δ - s.A * p.tax ⊤ / c)) := by
  refine (e.gain_sum_lim.sub (((p.tax_lim ⊤).const_mul s.A).div_const c)).congr fun n => ?_
  rw [Board.gain, Path.rate, map_top, Path.u]
  ring

lemma band_mix (b : Band e.q.Shadow) (y : ℝ) :
    ∑ l, s.v l * (y * b.diff (e.q.ν l)) = b.diff (e.q.ν none) * y := by
  unfold Band.diff
  rw [←e.q.ν_mix _, ←e.q.ν_mix b.lo, ←Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def changeAt (c n) (b : Band e.q.Shadow) (y : ℝ) :=
  (e.arm c n s.G).effect (b.map (e.q.eval n)) (-(p.u c n*y)) / ((p.B n).d*(p.u c n)^2)

lemma effect_lim (hc : 0 < c) (b : Band e.q.Shadow) (y : ℝ) :
    Tendsto (fun n => e.changeAt c n b y) cold
      (𝓝 (b.diff (e.q.ν none) * (y^2/2) - y*b.diff (e.pot c s.G))) := by
  rw [← e.band_mix]
  have ha (l) := (p.coeff₂_lim (s.a l) c (-y)).mul
    ((e.arm_μ_lim l hc s.G b.hi).sub (e.arm_μ_lim l hc s.G b.lo))
  simp only [neg_sq] at ha
  refine ((tendsto_finsetSum _ fun l _ => (ha l).const_mul (s.v l)).sub
    (((e.pot_lim hc s.G _).sub (e.pot_lim hc s.G _)).const_mul y)).congr ?_
  intro n
  rw [changeAt, Board.effect_expand _ _ _ _ _ (p.up hc n).ne', ←e.qd]
  simp only [← sub_div]
  rfl

lemma effect_sum_lim (hc : 0 < c) (S : SimpleScore e.q.Shadow) :
    Tendsto (fun n => ∑ i : S.jumps, e.changeAt c n (S.jumpSeries.band i) i) cold
      (𝓝 (e.Q S / 2 - e.B c s.G S)) := by
  have h := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    e.effect_lim hc (S.jumpSeries.band i) i)
  have h1 : e.Q S / 2 = ∑ i : S.jumps, (S.jumpSeries.band i).diff (e.q.ν none) * ((i : ℝ)^2/2) := by
    simp only [jumpSeries_band, jumpBand_diff, Q, SimpleScore.sq]
    rw [law_eval _ _ S.jumps_grid, ←Finset.sum_attach, Finset.sum_div]
    simp [mul_div_assoc]
  have h2 : e.B c s.G S = ∑ i : S.jumps, (i : ℝ) * (S.jumpSeries.band i).diff (e.pot c s.G) := by
    rw [B, ←sum_weighted_jump _ _ S.jumps_grid, ←Finset.sum_attach]
    simp [jumpBand_diff]
  rw [h1, h2, ←Finset.sum_sub_distrib]
  exact h

/-! ### Growth produces low loss -/

lemma growth (hc : s.Scale c) :
    ∃ S, Box (2*s.M) S ∧
      (e.meanSq s.G / 2 - s.δ - s.A * p.tax ⊤ / c) + (e.Q S / 2 - e.B c s.G S) ≤
      s.r*s.θ*(1/2+2*s.δ) := by
  obtain ⟨S, hS, hS', hs⟩ := e.stair hc
  refine ⟨S, ⟨hS, hS'⟩, le_of_tendsto' ((e.gain_lim c).add (e.effect_sum_lim hc.pos S)) ?_⟩
  intro n
  obtain ⟨H, hm, hv, h⟩ := hs n
  exact (p.B n).growth_bound (fun i : S.jumps => -(p.u c n*i)) (e.R n) (p.best n)
    (p.tp n) hc hm hv (S.jumpSeries.map (e.q.eval n))
    (fun i => neg_nonpos.mpr (mul_nonneg (p.up hc.pos n).le (jump_nonneg hS i.property)))
    (fun i => h i i.property)

/-- A low-loss predictor at this scale. -/
def Good (c T S) :=
  Box (2*s.M) S ∧ e.E c T S ≤ 8*s.δ

lemma exists_good (hc : s.Scale c) : ∃ S, e.Good c s.G S := by
  obtain ⟨S, hb, h⟩ := e.growth hc
  have ht : s.A * p.tax ⊤ / c ≤ s.δ :=
    (div_le_iff₀ hc.pos).mpr ((mul_le_mul s.A_le p.tax_top
      (p.tax_nonneg _) s.M_pos.le).trans hc.step)
  refine ⟨S, hb, ?_⟩
  rw [meanSq_eq] at h
  rw [E]
  have := s.δ_pos
  have := s.rθ_pos
  linear_combination h + ht + (s.r*s.θ/2)*e.spread_G.1 +
    (5*s.δ/2)*s.rθ_lt.le + (7/2)*s.δ_pos.le

variable {T : s.Targets} {S S' : SimpleScore e.q.Shadow} {d : ℝ}

/-! ### Traverse scales -/

lemma good_shrink (h : s.Bounded T) (hg : e.Good c T S)
    (hd : s.Scale d) (step : c = d ∨ c = d*s.r) :
    e.Good d (s.W T) (e.shrink T S) := by
  refine ⟨e.shrink_box h hg.1, (e.E_shrink hd step h hg.1.1).trans ?_⟩
  have := s.r_pos
  have := s.θ_pos
  linear_combination s.r*hg.2 + (8*s.δ)*s.rθ + (7*s.θ)*s.δ_pos.le

lemma good_close (h : s.Bounded T) (hc : 0 < c)
    (hg : e.Good c T S) (hg' : e.Good c T S') :
    S.gap S' (e.q.ν none) ≤ 8*Real.sqrt s.δ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt s.δ_pos.le]
  linear_combination gap_sq_le S S' (e.q.ν_vol none) e.q.ν_unit.le +
    e.dsq_le hc h hg.1.1 hg'.1.1 + 4*hg.2 + 4*hg'.2

lemma traverse {j} (hj : j ≤ s.J) :
    ∃ S S', e.Good (s.r^j) (s.W s.G) S ∧ e.Good 1 (s.W s.G) S' ∧
      S.gap S' (e.q.ν none) ≤ j * (8*Real.sqrt s.δ) := by
  induction j with
  | zero =>
    rw [pow_zero]
    obtain ⟨X, hX⟩ := e.exists_good scale_one
    have h := e.good_shrink s.boundedG hX scale_one (.inl rfl)
    exact ⟨_, _, h, h, by simp⟩
  | succ j ih =>
    have hj' : j ≤ s.J := by omega
    obtain ⟨S, S', hS, hS', hg⟩ := ih hj'
    obtain ⟨X, hX⟩ := e.exists_good (scale_pow hj)
    refine ⟨_, _, e.good_shrink s.boundedG hX (scale_pow hj) (.inl rfl), hS', ?_⟩
    have ha := e.good_shrink s.boundedG hX (scale_pow hj') (.inr (pow_succ ..))
    rw [Nat.cast_succ, add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (gap_triangle _ _ _ (e.q.ν_vol none)).trans
      (add_le_add (e.good_close (boundedW s.boundedG) (scale_pow hj').pos ha hS) hg)

/-! ### Residual estimate -/

lemma small_tax (hg : e.Good (s.r^s.J) (s.W s.G) S) :
    S.lovasz e.q.tax ≤ 9*s.r^s.J := by
  have ht := pow_pos s.r_pos s.J
  apply (div_le_iff₀ ht).mp
  refine (e.tax_le ht (boundedW s.boundedG) hg.1.1).trans ?_
  have := s.rθ_pos
  linear_combination hg.2 + 8*s.δ_lt.le + (s.r*s.θ/2)*e.spread_WG + s.rθ_lt.le

lemma C_diff (h : s.Bounded T) (hc : 0 < c) (S S') :
    e.C c T S' - e.C c T S ≤ s.M * S.gap S' (e.q.ν none) := by
  rw [C, C, ← Finset.sum_sub_distrib, ←e.q.gap_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    (abs_sub_le_iff.mp (e.credit_lip _ hc (h _).1 (h _).2 _ _)).2

lemma Q_diff (hS : Box (2*s.M) S) (hS' : Box (2*s.M) S') :
    e.Q S - e.Q S' ≤ 4*s.M * S.gap S' (e.q.ν none) := by
  have hl : (const (-(2*s.M)) : SimpleScore e.q.Shadow) ≤ 0 :=
    const_mono (by linarith only [s.M_pos])
  rw [show 4*s.M = 2*(2*s.M) by ring]
  exact (le_abs_self _).trans
    (sq_lip (e.q.ν_vol _) (hl.trans hS.1) hS.2 (hl.trans hS'.1) hS'.2)

lemma C_P (T) (hS : 0 ≤ S) :
    e.C 1 T S - e.P T S ≤ s.N * (2 * S.lovasz e.q.tax) := by
  rw [C, P, ←Finset.sum_sub_distrib, N, ←Finset.card_univ, ←nsmul_eq_mul, ←Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have hd := e.discrepancy (some i) one_pos hS (T (some i))
  rw [v, div_one] at hd
  have := show 0 ≤ 2*s.r-1 by linarith only [s.r_half]
  linear_combination 2*hd + (2*s.r-1)*e.dot_le (some i) one_pos hS (T (some i))

lemma residual_bound (h : s.Bounded T) (hS : Box (2*s.M) S)
    (hg : e.Good 1 T S') :
    e.residual (s.W T) S ≤ 16*s.δ + 6*s.M*S.gap S' (e.q.ν none) +
      4*s.N*S.lovasz e.q.tax := by
  rw [residual_expand]
  have he := hg.2
  rw [E] at he
  linear_combination 2*he + e.Q_diff hS hg.1 +
    2*e.B_le_C one_pos h hg.1.1 + 2*e.C_diff (boundedW h) one_pos S S' +
    2*e.C_P (s.W T) hS.1

lemma residual_G (S) :
    e.residual s.G S ≤ 4*e.residual (s.W (s.W s.G)) S + 12*s.θ^2 := by
  linear_combination e.residual_back s.G S + 2*e.residual_back (s.W s.G) S +
    (2*s.θ^2)*e.spread_G.2 + (4*s.θ^2)*e.spread_WG

private lemma error_math (s : Setup) :
    4*(16*s.δ + 6*s.M*(s.J*(8*Real.sqrt s.δ)) + 4*s.N*(9*s.r^s.J)) + 12*s.θ^2 ≤
    192*s.error := by
  have := s.r_pos
  have := s.N_pos
  have := s.M_pos
  have hM : 1 ≤ s.M^2 := one_le_pow₀ s.M_one
  have hδ : s.δ ≤ Real.sqrt s.δ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt s.δ_pos.le, sq]
    exact mul_le_of_le_one_left s.δ_pos.le s.δ_lt.le
  unfold error
  have hn : 0 ≤ s.N*s.r^s.J := by positivity
  linear_combination 192*hδ + (192*Real.sqrt s.δ)*s.M_one +
    (192*s.N*s.r^s.J)*hM + 128*s.δ_pos.le +
    48*hn + 180*sq_nonneg s.θ

/-- Common predictor. -/
lemma predict :
    ∃ S, Box (2*s.M) S ∧ e.residual s.G S ≤ 192*s.error := by
  obtain ⟨S, S', hS, hS', hgap⟩ := e.traverse le_rfl
  refine ⟨_, hS.1, (e.residual_G S).trans (le_trans ?_ (error_math s))⟩
  have := s.M_pos
  have := s.N_pos
  linear_combination 4*e.residual_bound (boundedW s.boundedG) hS.1 hS' +
    (24*s.M)*hgap + (16*s.N)*e.small_tax hS

end Trial

theorem packing_impl (s : Setup) (h : s.Ready) : s.Collision := by
  apply via_prediction h
  intro p e
  obtain ⟨S, hS, h⟩ := e.predict
  exact ⟨S, hS.1, hS.2, h.trans
    (mul_le_mul_of_nonneg_right (by norm_num) s.error_pos.le)⟩

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
