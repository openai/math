module
public import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Clean
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

/-!
# Exhaustion for clean optimizers

A monotone valuation has nonnegative slopes but these need not be bounded
above. Selecting an interval between optimizers at a large strike n bounds
the slopes relevant to the quartet argument, and yields cleanliness with
bounded slopes as the only required input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped Topology

variable {L : Type*} [RankLat L] {b d : Deg L ℝ} {s t : ℝ} {x y : L}

/-- The upper slope bound is needed only for increments from bottom and
to top. -/
def Tame (b : Deg L ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, b.Reg x →
    b.deg x ≤ C * len x ∧ b.deg ⊤ - b.deg x ≤ C * (len (⊤ : L) - len x)

private def cleanScore (d : Deg L ℝ) (t : ℝ) (x y : L) : Prop :=
  d.score t (x ⊓ d.hi t) ≤ d.score t (y ⊓ d.hi t) ∧
  d.score t (y ⊔ d.hi t) ≤ d.score t (x ⊔ d.hi t)

private lemma clean_score (h : d.Full) (hc : Clean d)
    (hx : d.Reg x) (hy : d.Reg y) (hxy : x ≤ y) : cleanScore d t x y :=
  ⟨(hc t).below (h.inf hx (h.hi_reg t)) (h.inf hy (h.hi_reg t)) (inf_le_inf hxy le_rfl)
     inf_le_right,
   (hc t).above (h.sup hx (h.hi_reg t)) (h.sup hy (h.hi_reg t)) (sup_le_sup hxy le_rfl)
     le_sup_right⟩

private lemma tendsto_score (hc : ContinuousOn d.deg {x | d.Reg x})
    {u : ℕ → L} {v : ℕ → ℝ} (ht : Tendsto v atTop (𝓝 t))
    (hx : d.Reg x) (hu : ∀ i, d.Reg (u i)) (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => d.score (v i) (u i)) atTop (𝓝 (d.score t x)) :=
  ((hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall hu⟩)).sub
    (ht.mul h.len)

private lemma clean_score_limit (h : d.Full) (hc : ContinuousOn d.deg {x | d.Reg x})
    {p q z : ℕ → L} {v : ℕ → ℝ} (ht : Tendsto v atTop (𝓝 t))
    (hx : d.Reg x) (hy : d.Reg y)
    (hp : ∀ i, d.Reg (p i)) (hq : ∀ i, d.Reg (q i)) (hz : ∀ i, d.Reg (z i))
    (tp : Tendsto p atTop (𝓝 x)) (tq : Tendsto q atTop (𝓝 y))
    (tz : Tendsto z atTop (𝓝 (d.hi t)))
    (hs : ∀ i, d.score (v i) (p i ⊓ z i) ≤ d.score (v i) (q i ⊓ z i) ∧
      d.score (v i) (q i ⊔ z i) ≤ d.score (v i) (p i ⊔ z i)) :
    cleanScore d t x y :=
  ⟨le_of_tendsto_of_tendsto'
      (tendsto_score hc ht (h.inf hx (h.hi_reg t)) (fun i => h.inf (hp i) (hz i))
        (tp.inf_nhds tz))
      (tendsto_score hc ht (h.inf hy (h.hi_reg t)) (fun i => h.inf (hq i) (hz i))
        (tq.inf_nhds tz)) (fun i => (hs i).1),
   le_of_tendsto_of_tendsto'
      (tendsto_score hc ht (h.sup hy (h.hi_reg t)) (fun i => h.sup (hq i) (hz i))
        (tq.sup_nhds tz))
      (tendsto_score hc ht (h.sup hx (h.hi_reg t)) (fun i => h.sup (hp i) (hz i))
        (tp.sup_nhds tz)) (fun i => (hs i).2)⟩

private lemma clean_of_diff (h : d.Full) (hc : ContinuousOn d.deg {x | d.Reg x})
    (hd : ∀ {t}, DifferentiableAt ℝ d.H t →
      ∀ {x y}, d.Reg x → d.Reg y → x ≤ y → cleanScore d t x y) : Clean d := by
  intro t
  obtain ⟨u, -, hu, tu⟩ := (dense_diff h.feasible.convexOn_H).exists_seq_strictMono_tendsto t
  have t' := (h.hi_left t).comp (tendsto_nhdsWithin_iff.mpr ⟨tu, .of_forall fun i => (hu i).1⟩)
  have hs {x y} (hx : d.Reg x) (hy : d.Reg y) (hxy : x ≤ y) : cleanScore d t x y :=
    clean_score_limit h hc tu hx hy (fun _ => hx) (fun _ => hy) (fun _ => h.hi_reg _)
      tendsto_const_nhds tendsto_const_nhds t' (fun i => hd (hu i).2 hx hy hxy)
  constructor
  · intro x y hx hy hxy hle
    simpa only [inf_eq_left.mpr hle, inf_eq_left.mpr (hxy.trans hle)] using (hs hx hy hxy).1
  · intro x y hx hy hxy hle
    simpa only [sup_eq_left.mpr hle, sup_eq_left.mpr (hle.trans hxy)] using (hs hx hy hxy).2

/-- Given cleanliness on a sequence of intervals exhausting the lattice,
pass to the limit at differentiable strikes and then all strikes. -/
lemma clean_of_exhaust (h : d.Full) (hc : ContinuousOn d.deg {x | d.Reg x})
    {l u : ℕ → L} [hlu : ∀ i, Fact (l i ≤ u i)]
    (hl : ∀ i, d.Reg (l i)) (hu : ∀ i, d.Reg (u i))
    (tl : Tendsto l atTop (𝓝 ⊥)) (tu : Tendsto u atTop (𝓝 ⊤))
    (hs : ∀ i, Clean (d.interval (l i) (u i))) : Clean d := by
  apply clean_of_diff h hc
  intro t hd x y hx hy hxy
  have g i := h.full_interval (hl i) (hu i)
  let c i (w : L) : Icc (l i) (u i) :=
    ⟨(w ⊓ u i) ⊔ l i, le_sup_right, sup_le inf_le_right (hlu i).out⟩
  have tc (w : L) : Tendsto (fun i => (c i w).val) atTop (𝓝 w) := by
    simpa only [inf_top_eq, sup_bot_eq] using
      ((tendsto_const_nhds (x := w)).inf_nhds tu).sup_nhds tl
  have rc (i) {w} (hw : d.Reg w) : (d.interval (l i) (u i)).Reg (c i w) :=
    h.sup (h.inf hw (hu i)) (hl i)
  let z i := (d.interval (l i) (u i)).hi t
  have rz i : d.Reg (z i) := (g i).hi_reg t
  have tz : Tendsto (fun i => (z i).val) atTop (𝓝 (d.hi t)) := by
    have th := tendsto_score hc (tendsto_const_nhds (x := t)) (h.hi_reg t)
      (fun i => rc i (h.hi_reg t)) (tc _)
    rw [(h.hi_opt t).2] at th
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, st⟩ := h.sortable.stable hd hε
    filter_upwards [th.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with i hi
    have hi' := ((g i).opt_iff.mp ((g i).hi_opt t)).2 _ (rc i (h.hi_reg t))
    rw [score_interval, score_interval, sub_le_sub_iff_right] at hi'
    rw [dist_eq_d1]
    exact st (rz i) (h.hi_reg t) (sub_le_comm.mp (hi.le.trans hi'))
      (by rw [(h.hi_opt t).2, sub_self]; exact hδ.le)
  refine clean_score_limit h hc tendsto_const_nhds hx hy
    (fun i => rc i hx) (fun i => rc i hy) rz (tc x) (tc y) tz ?_
  intro i
  have hi := clean_score (t := t) (g i) (hs i) (rc i hx) (rc i hy)
    (show (c i x).val ≤ _ from sup_le_sup (inf_le_inf hxy le_rfl) le_rfl)
  simp only [cleanScore, score_interval, sub_le_sub_iff_right] at hi
  exact hi

/-- `x` maximizes at a large strike t, then `y` minimizes above `x` at
the same strike. The resulting interval has the bound t, and `y`
is close to top. -/
lemma Regular.exists_end (h : Regular b) (ht : 0 < t) (hx : b.Opt t x) :
    ∃ y, x ≤ y ∧ b.Reg y ∧ dist y ⊤ ≤ b.deg ⊤ / t ∧
      ∀ [Fact (x ≤ y)], Tame (b.interval x y) := by
  have : Fact (x ≤ ⊤) := ⟨le_top⟩
  have g := (h.full_twist false).full_interval hx.1 h.full.top
  let y := ((twist b false).interval x ⊤).hi (-t)
  have hy : b.Reg y := g.hi_reg _
  have hmin {z} (hz : b.Reg z) (hxz : x ≤ z) : b.score t y ≤ b.score t z := by
    have hm := (g.opt_iff.mp (g.hi_opt (-t))).2 ⟨z, hxz, le_top⟩ hz
    rwa [score_interval, score_interval, sub_le_sub_iff_right, score_neg, score_neg,
      neg_le_neg_iff] at hm
  refine ⟨y.val, y.property.1, hy, ?_, ?_⟩
  · have hm := hmin h.full.top le_top
    have hn := h.mono h.full.bot hy bot_le
    rw [h.full.deg_bot] at hn
    rw [dist_rank_of_le le_top, le_div_iff₀ ht]
    unfold Deg.score at hm
    linarith only [hm, hn]
  · intro inst
    refine ⟨t, ht.le, fun z hz => ⟨?_, ?_⟩⟩
    · rw [← sub_nonpos]
      change (b.interval x y).score t z ≤ 0
      rw [score_interval, sub_nonpos]
      exact (h.full.opt_iff.mp hx).2 _ hz
    · rw [mul_sub, ← sub_nonpos, sub_sub_sub_comm, sub_nonpos]
      change (b.interval x y).score t ⊤ ≤ (b.interval x y).score t z
      rw [score_interval, score_interval, sub_le_sub_iff_right]
      exact hmin hz z.property.1

/-- Reduction to intervals with the tame slope bound. -/
lemma Regular.of_tame (h : Regular b)
    (hs : ∀ {x y} [Fact (x ≤ y)], b.Reg x → b.Reg y →
      Tame (b.interval x y) → Sparkling (b.interval x y)) :
    Sparkling b := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let l (n : ℕ) := b.hi (n+1)
  have hl n : b.Reg (l n) := h.full.hi_reg _
  have tl : Tendsto l atTop (𝓝 ⊥) := h.full.tendsto_hi.comp tn
  choose u hlu hu hd ht using fun n : ℕ => h.exists_end (by positivity) (h.full.hi_opt (n+1))
  have tu : Tendsto u atTop (𝓝 ⊤) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd
      (tendsto_const_nhds.div_atTop tn))
  have (n : ℕ) : Fact (l n ≤ u n) := ⟨hlu n⟩
  have hg n := hs (hl n) (hu n) (ht n)
  refine ⟨h, clean_of_exhaust h.full h.continuous hl hu tl tu (fun n => (hg n).clean),
    clean_of_exhaust (h.full_twist false) (h.cont_twist false) hl hu tl tu ?_⟩
  intro n
  rw [← twist_interval]
  exact (hg n).clean_neg

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
