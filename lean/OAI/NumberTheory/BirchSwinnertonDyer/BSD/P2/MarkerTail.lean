module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-! # Gaussian clipping estimates

On Gauss (centered) f of variance v, the d₂-error of clipping
to ±K, K>0, is at most Cₙ √v (√v/K)ⁿ. Rounding adds
≤mesh (positive); centering the result retains this bound.
Application: normalized readings and ink. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.P2.Score

variable {A : Arith.{u}}

open scoped Score SimpleScore

open MeasureTheory ProbabilityTheory Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {f g : Score L}

/-- The clipping error moment constant. -/
def clipC (n : ℕ) : ℝ :=
  √(∫ x : ℝ, |x| ^ (2*n+2) ∂gaussianReal 0 1)

theorem clipC_nonneg (n) : 0 ≤ clipC n := Real.sqrt_nonneg _

theorem pair_clip (f : Score L) (K : ℝ) :
    f.pair (f ⊓ const K ⊔ const (-K)) =
      f.law.map (fun x => (x, max (min x K) (-K))) := by
  refine ext_real_rect fun a b => ?_
  rw [pair_rect, level_sup, level_inf, level_const, level_const, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def]
  by_cases hl : b ≤ -K
  · rw [_root_.ite_eq_left hl, sup_top_eq, inf_top_eq,
      show _ ⁻¹' _ = Ici a by ext; simp [hl], law_Ici]
  rw [_root_.ite_eq_right hl, sup_bot_eq]
  split_ifs with hu
  · rw [inf_top_eq, show _ ⁻¹' _ = Ici (max a b) by ext; simp [hu, hl], law_Ici]
    rcases le_total a b with h | h
    · rw [max_eq_right h, inf_eq_right.mpr (f.antitone h)]
    · rw [max_eq_left h, inf_eq_left.mpr (f.antitone h)]
  · rw [show _ ⁻¹' _ = ∅ by ext; simp [hu, hl]]
    simp

private theorem clip_sq_le (x : ℝ) {K : ℝ} (hK : 0 < K) (n : ℕ) :
    (x - max (min x K) (-K))^2 ≤ |x| ^ (2*n+2) / K ^ (2*n) := by
  rcases le_or_gt |x| K with h | h
  · rw [min_eq_left (abs_le.mp h).2, max_eq_left (abs_le.mp h).1, sub_self]
    norm_num
    positivity
  rw [le_div_iff₀ (by positivity), pow_add, mul_comm, ← sq_abs (x - _)]
  gcongr 2
  rw [abs_le]
  constructor <;> grind

variable {v K ε : ℝ}

theorem Gauss.d₂_clip (h : f.Gauss v) (hK : 0 < K) (n : ℕ) :
    f.d₂ (f ⊓ const K ⊔ const (-K)) ≤ clipC n * √v * (√v / K) ^ n := by
  have hC := clipC_nonneg n
  apply le_of_sq_le_sq _ (by positivity)
  rw [d₂_sq, pair_clip, integral_map (by fun_prop) (by fun_prop), h.law]
  calc
    _ ≤ ∫ x : ℝ, |x| ^ (2*n+2) / K ^ (2*n) ∂gaussianReal 0 v.toNNReal := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) _
        (Filter.Eventually.of_forall fun x => clip_sq_le x hK n)
      exact Integrable.div_const ((memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _))
        |>.integrable_norm_pow (by omega)) _
    _ = _ := by
      have e : gaussianReal 0 v.toNNReal =
          (gaussianReal 0 1).map (fun x => √v * x) := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1
        ext
        simp [Real.coe_toNNReal _ h.nonneg, Real.sq_sqrt h.nonneg]
      rw [integral_div, e, integral_map (by fun_prop) (by fun_prop)]
      simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]
      rw [clipC, Real.sq_sqrt (integral_nonneg fun x => by positivity)]
      ring

theorem unit_d₁_le_d₂ (hm : size (⊤ : L) = 1) (hf : f.L2) (hg : g.L2) :
    f.d₁ g ≤ f.d₂ g := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  simpa [hm] using d₁_sq_le hf hg

theorem unit_d₂_le_of_shift (hm : size (⊤ : L) = 1) (hf : f.L2) (hg : g.L2)
    (hε : 0 ≤ ε) (h : f ≤ g.shift ε) (k : g ≤ f.shift ε) :
    f.d₂ g ≤ ε := by
  by_contra! H
  exact (d₂_sq_le hf hg h k).not_gt
    ((mul_le_mul_of_nonneg_left (unit_d₁_le_d₂ hm hf hg) hε).trans_lt (by
      rw [sq]; gcongr; exact hε.trans_lt H))

theorem unit_round_clip (hm : size (⊤ : L) = 1) (f : Score L) (a b : ℝ) (hε : 0 < ε) :
    (f ⊓ const b ⊔ const a).d₂ (f.round a b ε).toScore ≤ ε := by
  apply unit_d₂_le_of_shift hm _ (f.round ..).bounded_toScore.l2 hε.le
    (f.clip_le_round_shift hε)
  · exact (f.round_le_clip).trans (by
      simpa using shift_mono (le_refl (f ⊓ const b ⊔ const a)) hε.le)
  · apply Bounded.l2
    exact ⟨a, max a b, le_sup_right, sup_le
      (inf_le_right.trans (const_mono (le_max_right ..))) (const_mono (le_max_left ..))⟩

theorem d₂_sq_shift_left (hf : f.L2) (hg : g.L2) (a : ℝ) :
    (f.shift a).d₂ g ^ 2 =
      f.d₂ g ^ 2 + 2 * a * (f.trace - g.trace) + a^2 * size (⊤ : L) := by
  have hi : MemLp (fun z => z.1-z.2) 2 (f.pair g) := (hf.fst g).sub (hg.snd f)
  have hc : a^2 * size (⊤ : L) = ∫ _z, a^2 ∂(f.pair g) := by simp [mul_comm]
  rw [d₂_sq, pair_shift, integral_map (by fun_prop) (by fun_prop),
    d₂_sq, trace_fst f g, trace_snd f g, ← integral_sub (hf.l1.fst g) (hg.l1.snd f),
    ← integral_const_mul, hc]
  have hd : Integrable (fun z => 2*a*(z.1-z.2)) (f.pair g) :=
    (hi.integrable (by norm_num)).const_mul _
  rw [← integral_add hi.integrable_sq hd,
    ← integral_add (f := fun z : ℝ × ℝ => (z.1-z.2)^2 + 2*a*(z.1-z.2))
      (hi.integrable_sq.add hd) (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem d₂_shift_both (hf : f.L2) (hg : g.L2) (a : ℝ) :
    (f.shift a).d₂ (g.shift a) = f.d₂ g := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
  rw [d₂_sq_shift_left hf (hg.shift a), d₂_comm f (g.shift a),
    d₂_sq_shift_left hg hf, trace_shift hg.l1, d₂_comm g f]
  ring

theorem Gauss.d₂_round (h : f.Gauss v) (hK : 0 < K) (hε : 0 < ε) (n : ℕ) :
    f.d₂ (f.round (-K) K ε).toScore ≤ clipC n * √v * (√v / K) ^ n + ε := by
  apply (d₂_triangle h.l2 ((h.l2.inf (L2.const _)).sup (L2.const _))
    (f.round ..).bounded_toScore.l2).trans
  exact add_le_add (h.d₂_clip hK n) (unit_round_clip h.mass f _ _ hε)

theorem Gauss.d₂_centerRound (h : f.Gauss v) (hK : 0 < K) (hε : 0 < ε) (n : ℕ) :
    f.d₂ (f.centerRound K ε).toScore ≤ clipC n * √v * (√v / K) ^ n + ε := by
  refine le_trans ?_ (h.d₂_round hK hε n)
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  rw [centerRound, SimpleScore.toScore_shift, d₂_comm,
    d₂_sq_shift_left (f.round ..).bounded_toScore.l2 h.l2,
    d₂_comm _ f, SimpleScore.trace_toScore, h.trace, h.mass]
  nlinarith

theorem clip_bound_mono (n : ℕ) (hK : 0 < K) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    clipC n * r * (r/K)^n ≤ clipC n * s * (s/K)^n := by
  have hs := hr.trans hrs
  have := clipC_nonneg n
  gcongr

theorem unit_center_contraction (hm : size (⊤ : L) = 1) (hf : f.L2) (hg : g.L2) :
    (f.shift (-f.trace)).d₂ (g.shift (-g.trace)) ≤ f.d₂ g := by
  have shift_shift (x : Score L) (a b : ℝ) : (x.shift a).shift b = x.shift (a+b) := by
    ext; simp [sub_sub, add_comm]
  rw [← d₂_shift_both (hf.shift _) (hg.shift _) g.trace,
    shift_shift, shift_shift, neg_add_cancel, shift_zero]
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  rw [d₂_sq_shift_left hf hg, hm]
  nlinarith [sq_nonneg (f.trace - g.trace)]

theorem unit_round_d₂ (hm : size (⊤ : L) = 1) (hf : f.L2) (hg : g.L2)
    (a b : ℝ) (hε : 0 < ε) :
    (f.round a b ε).toScore.d₂ (g.round a b ε).toScore ≤ f.d₂ g + 2*ε := by
  let Cf := f ⊓ const b ⊔ const a
  let Cg := g ⊓ const b ⊔ const a
  have hc : Cf.d₂ Cg ≤ f.d₂ g :=
    (d₂_sup (hf.inf (L2.const _)) (hg.inf (L2.const _)) (L2.const _)).trans
      (d₂_inf hf hg (L2.const _))
  have uf : Cf.L2 := (hf.inf (L2.const _)).sup (L2.const _)
  have ug : Cg.L2 := (hg.inf (L2.const _)).sup (L2.const _)
  apply (d₂_triangle (f.round ..).bounded_toScore.l2 uf (g.round ..).bounded_toScore.l2).trans
  rw [d₂_comm _ Cf, show f.d₂ g + 2*ε = ε + (f.d₂ g + ε) by ring]
  refine add_le_add (unit_round_clip hm f a b hε) ?_
  exact (d₂_triangle uf ug (g.round ..).bounded_toScore.l2).trans
    (add_le_add hc (unit_round_clip hm g a b hε))

theorem unit_centerRound_d₂ (hm : size (⊤ : L) = 1) (hf : f.L2) (hg : g.L2)
    (K : ℝ) (hε : 0 < ε) :
    (f.centerRound K ε).toScore.d₂ (g.centerRound K ε).toScore ≤ f.d₂ g + 2*ε := by
  rw [centerRound, centerRound, SimpleScore.toScore_shift, SimpleScore.toScore_shift,
    ← SimpleScore.trace_toScore, ← SimpleScore.trace_toScore (g.round ..)]
  exact (unit_center_contraction hm (f.round ..).bounded_toScore.l2
    (g.round ..).bounded_toScore.l2).trans (unit_round_d₂ hm hf hg _ _ hε)

end BSD.P2.Score

namespace BSD.P2.H.BitDeck

open Score Obs

variable {A : Arith.{u}} (D : BitDeck A)
variable {α β γ : Type} [BitSpace α] {c K ε : ℝ}

theorem d₂_ink [BitSpace β] {f : α → β} (hf : Slice f)
    (hc : 0 ≤ c) (hK : 0 < K) (hε : 0 < ε)
    {r : ℝ} (hr : 0 ≤ r) (h : c^2 * Real.log (Nat.card β) ≤ r^2) (n : ℕ) :
    ((D.peek f).scale c).d₂ (D.ink c K ε f).toScore ≤ clipC n * r * (r/K)^n + ε :=
  (((D.gauss_peek hf).scale hc).d₂_centerRound hK hε n).trans
    (add_le_add_left (clip_bound_mono n hK (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr))) _)

theorem ink_d₂ (hc : 0 ≤ c) (K : ℝ) (hε : 0 < ε) (f : α → β) (g : α → γ) :
    (D.ink c K ε f).toScore.d₂ (D.ink c K ε g).toScore ≤
      c * (D.peek f).d₂ (D.peek g) + 2*ε := by
  rw [← d₂_scale (D.peek_l2 _) (D.peek_l2 _) hc]
  exact unit_centerRound_d₂ (by simp) ((D.peek_l2 _).scale _) ((D.peek_l2 _).scale _) _ hε

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
