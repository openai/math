module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Enlarge good approximants until their upward slopes are bounded

This is the Zorn correction in §S7 in raw tablet notation. We use the
special case of a free model: the bill at the full object is 0 and every
good object has bill ≤0.

If a cut has finite relaxed suffix energy, we approximate its relaxed price
by good cuts **with bounded raw suffix energy**. The key estimate is to
start with sufficiently precise (but otherwise uncontrolled) approximants,
and enlarge them until there are no upward slopes above level n. For
the slopes up to n, compare profits by joining tests with the target cut.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Raw MeasureTheory


variable {L : Type} [CompleteLattice L] [Ranked L]

/-- Superlevel sets are closed under nonempty chain suprema. -/
def ChainOK (T : Tablet L) : Prop :=
  ∀ (n c : ℝ) (s : Set L), IsChain (· ≤ ·) s → s.Nonempty →
    (∀ x ∈ s, T.good x ∧ c ≤ T.bill x - n * rk x) →
    T.good (sSup s) ∧ c ≤ T.bill (sSup s) - n * rk (sSup s)

variable {T : Tablet L}

private lemma zorn (h : ChainOK T) (n : ℝ) {u} (g : T.good u) :
    ∃ y, T.good y ∧ u ≤ y ∧
      T.bill u - n * rk u ≤ T.bill y - n * rk y ∧
      ∀ z, T.good z → y ≤ z → T.ask y (-n) z ≤ 0 := by
  obtain ⟨y,yu,m⟩ := zorn_le_nonempty₀
    {x | T.good x ∧ T.bill u - n * rk u ≤ T.bill x - n * rk x}
    (fun s hs c _ mem =>
      ⟨_, h n _ s c ⟨_,mem⟩ (fun _ i => hs i), fun _ i => le_sSup i⟩)
    u ⟨g,le_rfl⟩
  refine ⟨_,m.1.1,yu,m.1.2,fun z gz yz => ?_⟩
  unfold Tablet.ask
  by_contra! lt
  have eq := m.eq_of_le ⟨gz, m.1.2.trans (by linarith)⟩ yz
  rw [eq] at lt
  linarith

variable [CutOK L] {D : Degree L} {x : L}

private lemma uncross (hx : D x ≠ ⊥) {z} (hz : ↑(T.bill z) ≤ D z) {e : ℝ}
    (meet : D (z ⊓ x) ≤ ↑((D x).toReal + e)) (t) :
    T.bill z ≤ (D.slice' (le_top (a := x))).profit t +
      t * (rk z - rk (z ⊓ x)) + (D x).toReal + e := by
  let d := D.slice' (le_top (a := x))
  have join := d.net_le_profit t ⟨_, le_sup_right (a := z), le_top⟩
  rw [Degree.net, Degree.slice'_apply _ hx D.top_ne_bot,
    EReal.sub_le_iff_le_add (by simp) (by simp),
    EReal.sub_le_iff_le_add (.inl hx) (.inl (D.ne_top _))] at join
  change D (z ⊔ x) ≤ ↑(d.profit t) + ↑(t * (rk (z ⊔ x) - rk x)) + D x at join
  rw [show rk (z ⊔ x) - rk x = rk z - rk (z ⊓ x) by
    linarith [rk_sup_add_rk_inf z x]] at join
  have bd := ((add_le_add_left hz (D x)).trans (D.supermod z x)).trans
    (add_le_add join meet)
  conv at bd =>
    lhs
    rw [← EReal.coe_toReal (D.ne_top _) hx]
  conv at bd =>
    rhs; lhs
    rw [← EReal.coe_toReal (D.ne_top _) hx]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at bd
  change T.bill z ≤ d.profit t + _ + _ + _
  linarith

omit [CutOK L] in
private lemma call_le {t c : ℝ} {y} (g : T.good y)
    (h : ∀ z, T.good z → y ≤ z → T.ask y t z ≤ c) :
    T.call y ⊤ t ≤ c := by
  refine csSup_le (Set.Nonempty.image _ ⟨_,g,le_rfl,le_top⟩) ?_
  rintro _ ⟨z,⟨gz,yz,-⟩,rfl⟩
  exact h z gz yz

variable [Degree.EnergyAPI.{0}]
  (small : ∀ x, T.good x → T.bill x ≤ T.bill ⊤)
include small

private lemma budget (x : L) (D : Degree L) {n : ℝ} (p : 0 < n)
    {y} (g : T.good y) (high : ∀ z, T.good z → y ≤ z → T.ask y (-n) z ≤ 0)
    (low : ∀ t, 0 ≤ t → t ≤ n → ∀ z, T.good z → y ≤ z →
      T.ask y (-t) z ≤ (D.slice' (le_top (a := x))).profit t + 3 * n⁻¹) :
    T.energy y ⊤ ≤ (D.slice' (le_top (a := x))).energy + 2 * 3 := by
  let d := D.slice' (le_top (a := x))
  let f := (Set.Icc 0 n).indicator (fun _ => ENNReal.ofReal (3 * n⁻¹))
  have ef : (∫⁻ t in Set.Ici (0:ℝ), f t) = 3 := by
    dsimp [f]
    rw [setLIntegral_indicator measurableSet_Icc, Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
      setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, inv_mul_cancel₀ p.ne', mul_one]
    norm_num
  rw [Tablet.energy, (Degree.EnergyAPI.ef d).energy_eq, ← mul_add, ← ef,
    ← lintegral_add_right _ (show Measurable f from measurable_const.indicator measurableSet_Icc)]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ici fun t ht => ?_) _
  change 0 ≤ t at ht
  have ht' : T.call y ⊤ t ≤ T.ask y t ⊤ := by
    refine call_le g fun z gz _ => ?_
    unfold Tablet.ask
    gcongr
    · exact small z gz
    · exact rk_mono le_top
  by_cases tn : t ≤ n
  · dsimp [f]
    rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 n from ⟨ht,tn⟩)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have loss : 0 ≤ d.loss t := by
      unfold Degree.loss
      linarith [d.total_sub_le_profit (-t)]
    have bd : T.call y ⊤ (-t) ≤ d.profit t + 3 * n⁻¹ := call_le g (low t ht tn)
    linarith
  · have nz : T.call y ⊤ (-t) ≤ 0 := by
      refine call_le g fun z gz yz => le_trans ?_ (high z gz yz)
      unfold Tablet.ask
      gcongr
      · exact sub_nonneg.mpr (rk_mono yz)
      · exact le_of_not_ge tn
    rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le

private lemma approximate (zorn_ok : ChainOK T) (fits : T.Fits D)
    (hx : D x ≠ ⊥) (n : ℝ) (p : 1 ≤ n) :
    ∃ y, T.good y ∧
      n * rdist y x ≤ T.bill ⊤ - (D x).toReal + 2 ∧
      (D x).toReal - n⁻¹ ≤ T.bill y ∧
      T.energy y ⊤ ≤ (D.slice' (le_top (a := x))).energy + 2 * 3 := by
  have pos := lt_of_lt_of_le zero_lt_one p
  have m : D x < ↑((D x).toReal + n⁻¹) := by
    nth_rw 1 [← EReal.coe_toReal (D.ne_top _) hx]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (by positivity))
  let := Ranked.metricSpace L
  obtain ⟨δ,pδ,hδ⟩ := Metric.eventually_nhds_iff.mp (D.upperSemicontinuous x _ m)
  obtain ⟨u,gu,ux,good⟩ := fits.approx hx
    (show 0 < min (min δ n⁻¹) (n⁻¹/n) by positivity)
  replace good : (D x).toReal - n⁻¹ ≤ T.bill u := by
    exact le_trans (sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) _) good.le
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' pos] at ux
  obtain ⟨y,gy,uy,dbl,high⟩ := zorn zorn_ok n gu
  have mono := rk_mono uy
  refine ⟨y, gy, ?_, ?_, budget small x D pos gy high fun t t0 tn z gz yz => ?_⟩
  · have tri := rdist_triangle y u x
    rw [rdist_comm y u, rdist_of_le uy] at tri
    linarith [mul_le_mul_of_nonneg_left tri pos.le, inv_le_one_of_one_le₀ p, small y gy]
  · linarith [mul_le_mul_of_nonneg_left mono pos.le]
  · have mon : rk (u ⊓ x) ≤ rk (z ⊓ x) :=
      rk_mono (inf_le_inf_right _ (uy.trans yz))
    have meet : rdist (z ⊓ x) x ≤ rdist u x := by
      rw [rdist_of_le inf_le_right, rdist_eq]
      exact sub_le_sub (rk_mono le_sup_right) mon
    have unc := uncross hx (fits.le gz) (hδ (meet.trans_lt ux.1.1)).le t
    have hi : t * (rk y - rk (z ⊓ x)) ≤ n * ((rk y - rk u) + rdist u x) := by
      have : rk y - rk (z ⊓ x) ≤ (rk y - rk u) + rdist u x := by
        rw [rdist_eq]
        linarith [rk_mono (le_sup_left (a := u) (b := x))]
      exact mul_le_mul_of_nonneg tn this t0
        (add_nonneg (sub_nonneg.mpr mono) (rdist_nonneg _ _))
    unfold Tablet.ask
    linarith

theorem peaks [MetricSpace L] [RankMetric L]
    (zorn_ok : ChainOK T) (fits : T.Fits D)
    (hx : D x ≠ ⊥) (fin : (D.slice' (le_top (a := x))).energy < ∞) :
    ∃ u : ℕ → L, Tendsto u atTop (𝓝 x) ∧ (∀ n, T.good (u n)) ∧
      (∀ n, (D x).toReal - 1 ≤ T.bill (u n)) ∧
      (∀ r : ℝ, r < (D x).toReal → ∀ᶠ n in atTop, r < T.bill (u n)) ∧
      ∃ C : ℝ≥0, ∀ n, T.energy (u n) ⊤ ≤ C := by
  let t (n : ℕ) : ℝ := n + 1
  have p (n) : 1 ≤ t n := by simp [t]
  have tend : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose u gu di cost en using fun n => approximate small zorn_ok fits hx _ (p n)
  refine ⟨u,?_,gu,fun n => ?_,fun r hr => ?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tend.const_div_atTop (T.bill ⊤ - (D x).toReal + 2))
    rw [RankMetric.dist_eq_rdist]
    exact (le_div_iff₀' (zero_lt_one.trans_le (p n))).mpr (di n)
  · exact (sub_le_sub_left (inv_le_one_of_one_le₀ (p n)) _).trans (cost n)
  · filter_upwards [(tendsto_inv_atTop_zero.comp tend).eventually_lt_const
      (sub_pos.mpr hr)] with n hn
    exact (lt_sub_comm.mp hn).trans_le (cost n)
  · let e := (D.slice' (le_top (a := x))).energy + 2 * 3
    have fe : e < ∞ := ENNReal.add_lt_top.mpr ⟨fin, by finiteness⟩
    exact ⟨e.toNNReal, fun n => (en n).trans (ENNReal.coe_toNNReal fe.ne).ge⟩

end OAI.NumberTheory.Langlands.BlochKato.Spring
