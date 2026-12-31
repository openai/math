module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Vista
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Project
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.Tactic.Linarith

/-!
# Boost formula for projection of bills

For a quotient, subtraction of bills above the kernel amounts to
charging in quotient windows against the **image** of the posted score.
It need not be the post of the projected score (local specialization
intersection defects). To remedy this, we join the reference with
an increasing multiple of a score whose strictly-positive cut is the
kernel. The level cuts at positive levels converge to the full preimages,
whose specializations push exactly. Then we can pass to the limit on
a fixed window: at all higher levels the specializations map to zero.
-/

@[expose] public noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {L M : Type}
    [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M]

omit [Ranked L] in
private lemma bounds {a b : ℝ} (h : a ≤ b) :
    Score.constant a ≤ (Score.constant b : Score L) := by
  intro t
  by_cases h' : t ≤ a
  · simp [h', h'.trans h]
  simp [h']

namespace RankProjection

variable (q : RankProjection L M)

theorem rank_comap (v) :
    rk (q.comap v) = rk v + (rk (⊤ : L) - rk (⊤ : M)) := by
  rw [q.rc, ← q.gc.u_top, q.rc ⊤, add_sub_cancel_left]

theorem gap_gc (u v) : gap (q.map u) v = gap u (q.comap v) := by
  have e := q.gap_map u (q.comap v)
  rwa [q.mc, sup_eq_left.mpr (q.gc.monotone_u bot_le)] at e

theorem rk_offset (u v) :
    rk (u ⊓ q.comap v) - rk (u ⊓ q.comap ⊥) = rk (q.map u ⊓ v) := by
  have h := q.gap_gc u v
  rw [gap, q.rk_map, gap, gap] at h
  linarith

end RankProjection

namespace Vista

variable {s : ℝ → ℝ}

structure Projection (R : Vista L s) (S : Vista M s) (q : RankProjection L M) where
  win (t : ℝ) : RankProjection (R.W t) (S.W t)
  win_inc {t H} (ht : 0 ≤ t) (h : t ≤ H) (z) :
    (win H).map (R.inc t H z) = S.inc t H ((win t).map z)
  win_sp_le {t} (ht : 0 ≤ t) {u v} :
    q.map u ≤ v → (win t).map (R.sp t u) ≤ S.sp t v

namespace Projection

variable {R : Vista L s} {S : Vista M s} {q : RankProjection L M}
    (p : Projection R S q) {t H K : ℝ}

theorem sp_comap (ht : 0 ≤ t) (v) :
    R.sp t (q.comap v) = (p.win t).comap (S.sp t v) := by
  refine eq_of_le_of_rk_ge (((p.win t).gc ..).mp (p.win_sp_le ht (q.mc v).le)) ?_
  rw [(p.win t).rank_comap, R.mass ht, S.mass ht, S.rk_sp ht, R.rk_sp ht,
    q.rank_comap, mul_add, mul_sub]

variable [CutOK M]

/-- Stability after projection. -/
theorem win_extend (hH : 0 ≤ H) (h : H ≤ K) (z : Score L)
    (hz : ∀ t, H < t → z.ge t ≤ q.comap ⊥) :
    (p.win K).map (R.post K z) =
      S.inc H K ((p.win H).map (R.post H z)) := by
  rw [R.extend hH h, (p.win K).sup, p.win_inc hH h]
  apply sup_eq_left.mpr
  rw [(p.win K).gc]
  refine iSup₂_le fun t ht => ((p.win K).gc ..).mp ?_
  have ht0 := hH.trans ht.1.le
  rw [p.win_inc ht0 ht.2]
  refine le_trans ((S.gc _ _).monotone_l (p.win_sp_le ht0
    ((q.gc ..).mpr (hz t ht.1)))) ?_
  rw [S.sp_bot ht0, (S.gc _ _).l_bot]; exact bot_le

variable [CutOK L]

/-- Bill increment computed at a fixed duration. -/
theorem bill_diff (hH : 0 ≤ H) {z : Score L}
    (hb : ∃ K, z ≤ Score.constant K)
    (hz : ∀ t, H < t → z.ge t ≤ q.comap ⊥) (v) :
    R.bill z (q.comap v) - R.bill z (q.comap ⊥) =
      rk ((p.win H).map (R.post H z) ⊓ S.sp H v) := by
  obtain ⟨K, hb⟩ := hb
  have hb' : z ≤ Score.constant (max H K) :=
    hb.trans (bounds (le_max_right ..))
  have h := hH.trans (le_max_left H K)
  rw [R.bill_eq h hb', R.bill_eq h hb', p.sp_comap h, p.sp_comap h,
    S.sp_bot h, (p.win _).rk_offset, p.win_extend hH (le_max_left ..) z hz,
    S.rk_inc_inf hH (le_max_left ..)]

open scoped RankMetric

private theorem sp_iSup (R : Vista L s) (ht : 0 ≤ t) {u : ℝ → L} (hu : Monotone u) :
    R.sp t (⨆ n, u n) = ⨆ n, R.sp t (u n) := by
  symm
  refine eq_of_le_of_rk_ge (iSup_le fun n => R.sp_mono ht (le_iSup u n)) ?_
  rw [R.rk_sp ht]
  let := Ranked.metricSpace L
  let := Ranked.metricSpace (R.W t)
  have h₁ := ((continuous_rk.tendsto _).comp (tendsto_atTop_iSup hu)).const_mul (s t)
  have h₂ := (continuous_rk.tendsto _).comp (tendsto_atTop_iSup ((R.sp_mono ht).comp hu))
  exact (tendsto_nhds_unique h₁ (h₂.congr fun n => R.rk_sp ht (u n))).le

omit [CutOK M] in
/-- Fixed-window convergence for increasing levels tending to full preimages. -/
theorem pass {z : ℝ → Score L} (x : Score M) (H : ℝ)
    (hm : ∀ t, 0 < t → Monotone (fun n => (z n).ge t))
    (hs : ∀ t, 0 < t → (⨆ n, (z n).ge t) = q.comap (x.ge t))
    (u : S.W H) :
    Tendsto (fun n => rk ((p.win H).map (R.post H (z n)) ⊓ u)) atTop
      (𝓝 (rk (S.post H x ⊓ u))) := by
  have m : Monotone (fun n => (p.win H).map (R.post H (z n))) :=
    fun _ _ h => (p.win H).gc.monotone_l <|
      iSup₂_mono fun t ht => (R.gc _ _).monotone_l (R.sp_mono ht.1.le (hm t ht.1 h))
  have e : (⨆ n, (p.win H).map (R.post H (z n))) = S.post H x := by
    rw [← (p.win H).gc.l_iSup]
    unfold post
    rw [iSup_comm, (p.win H).gc.l_iSup]
    refine iSup_congr fun t => ?_
    rw [iSup_comm, (p.win H).gc.l_iSup]
    refine iSup_congr fun ht => ?_
    rw [← (R.gc _ _).l_iSup, ← sp_iSup R ht.1.le (hm t ht.1), hs t ht.1,
      p.win_inc ht.1.le ht.2, p.sp_comap ht.1.le, (p.win t).mc]
  rw [← e]
  let := Ranked.metricSpace (S.W H)
  exact (continuous_rk.tendsto _).comp ((tendsto_atTop_iSup m).inf_nhds tendsto_const_nhds)

include p in
/-- The projection boost formula in raw window rank units. -/
theorem bills : q.Bills R.bill S.bill := by
  rintro x y ⟨_, a, _, hx⟩ ⟨_, b, _, hy⟩ _ hker v
  let H := max a 0
  have hH : 0 ≤ H := le_max_right ..
  have hx' : x ≤ Score.constant H := hx.trans (bounds (le_max_left ..))
  have hx'' := q.score_mono hx'
  rw [q.score_const] at hx''
  rw [S.bill_eq hH hx'']
  let z (n : ℝ) := x ⊔ y.scale (max n 1)
  have pos (n : ℝ) : 0 < max n 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have zg n t : (z n).ge t = x.ge t ⊔ y.ge (t / max n 1) := by
    rw [← y.ge_scale (pos n)]; rfl
  have hm t (ht : 0 < t) : Monotone (fun n => (z n).ge t) := by
    intro n m h
    simp only [zg]
    exact sup_le_sup le_rfl (y.ge_antitone
      (div_le_div_of_nonneg_left ht.le (pos n) (max_le_max h le_rfl)))
  have hs t (ht : 0 < t) :
      (⨆ n, (z n).ge t) = q.comap ((q.score x).ge t) := by
    rw [q.score_ge, q.cm, ← hker]
    simp only [zg]
    apply le_antisymm
    · exact iSup_le fun n => sup_le_sup le_rfl (y.ge_le_gt (div_pos ht (pos n)))
    · refine sup_le (le_iSup_of_le 0 le_sup_left) (iSup₂_le fun d hd => ?_)
      refine le_iSup_of_le (t/d) (le_sup_of_le_right (y.ge_antitone ?_))
      rw [div_le_iff₀ (pos _), ← div_le_iff₀' hd]
      exact le_max_left ..
  refine (p.pass _ H hm hs _).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
  have hb : ∃ K, z n ≤ Score.constant K := by
    refine ⟨max a (b * max n 1), sup_le (hx.trans (bounds (le_max_left ..)))
      (le_trans ?_ (bounds (le_max_right ..)))⟩
    intro t
    rw [y.ge_scale (pos n)]
    refine (hy _).trans ?_
    simp only [Score.ge_constant, div_le_iff₀ (pos n), le_refl]
  have hz t (ht : H < t) : (z n).ge t ≤ q.comap ⊥ := by
    have e : (q.score x).ge t = ⊥ :=
      bot_unique ((hx'' t).trans (by simp [ht.not_ge]))
    rw [← e, ← hs t (hH.trans_lt ht)]
    exact le_iSup (fun m => (z m).ge t) n
  rw [← p.bill_diff hH hb hz, show z n = x ⊔ y.scale n by simp [z, max_eq_left hn]]

end Projection
end Vista
end OAI.NumberTheory.Langlands.ArithmeticIntersections
