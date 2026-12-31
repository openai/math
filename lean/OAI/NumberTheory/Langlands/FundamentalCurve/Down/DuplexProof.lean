module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Duplex
import OAI.NumberTheory.Langlands.MeterScoreGrid
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Two-sided tight modular mass gives a central label

Consider prices `s < t` and cuts p maximizing b−s*rk, q maximizing −b+t*rk.
Tightness along x makes p∩x also optimal on [⊥,x], similarly q. We show
these subobjects must span x by comparing with the tightness splits at their sum.
Similarly q and a higher-price positive cut have trivial intersection. Taking
one-sided limits gives simultaneous central splitting and opposition of the two HN
profiles. Hence we can use general meter theory and mean identity for profiles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Filter _root_.Topology MeasureTheory
variable {L : Type} [CompleteLattice L] [Ranked L]

private def Spike (b : L → ℝ) (t : ℝ) (p : L) :=
  ∀ x, net b t x ≤ net b t p

namespace Spike
variable {b : L → ℝ} {t s : ℝ} {p q : L}

private theorem meet (h : Spike b t p) (hb : Sorted b) (x) :
    gain b t ⊥ (x ⊓ p) = win b ⊥ x t ∧ gain b t x (x ⊔ p) = win b x ⊤ t := by
  have l := hb.toTariff.le_win bot_le (inf_le_left (a := x) (b := p)) t
  have u := hb.toTariff.le_win (le_sup_left (a := x) (b := p)) le_top t
  have i : win b ⊥ x t + win b x ⊤ t ≤ gain b t ⊥ p := by
    rw [← hb.split]
    apply win_le bot_le
    exact fun y _ _ => gain_le_gain.mpr (h y)
  unfold gain at *
  constructor <;> linarith [hb.toTariff.supmod t x p]

private theorem low (h : Spike b t p) (hb : Sorted b) {x y} (l : x ≤ y) :
    net b t x ≤ net b t (y ⊓ p) := by
  apply (gain_le_gain (a := ⊥)).mp
  rw [(h.meet hb y).1]
  exact hb.toTariff.le_win bot_le l t

private theorem outside (h : Spike b t p) (hb : Sorted b) {x y} (l : x ≤ y)
    (k : y ⊓ p ≤ x) : net b t y ≤ net b t x := by
  have lw : win b ⊥ x t = win b ⊥ y t := by
    have m : x ⊓ p = y ⊓ p :=
      le_antisymm (inf_le_inf_right _ l) (le_inf k inf_le_right)
    rw [← (h.meet hb x).1, ← (h.meet hb y).1, m]
  have hw : win b x ⊤ t = win b y ⊤ t := by
    linarith [hb.split x t, hb.split y t]
  have u : gain b t x (y ⊔ p) ≤ win b x ⊤ t :=
    hb.toTariff.le_win (l.trans le_sup_left) le_top _
  rw [hw, ← (h.meet hb y).2] at u
  unfold gain at u
  linarith

private theorem span (hb : Sorted b) (hc : Sorted (-b)) (st : s < t)
    (h : Spike b s p) (k : Spike (-b) (-t) q) (x) : Meter.Binary p q x := by
  let y := (x ⊓ p) ⊔ (x ⊓ q)
  have l : y ≤ x := sup_le inf_le_left inf_le_left
  apply eq_of_le_of_rk_ge l
  have u := h.outside hb l le_sup_left
  have v := k.outside hc l le_sup_right
  simp only [net, Pi.neg_apply] at u v
  by_contra! ne
  nlinarith

private theorem disjoint (hb : Sorted b) (hc : Sorted (-b)) (st : s < t)
    (h : Spike b t p) (k : Spike (-b) (-s) q) : p ⊓ q = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  have u := h.low hb (y := p ⊓ q) bot_le
  rw [inf_of_le_left inf_le_left] at u
  have v := k.low hc (y := p ⊓ q) bot_le
  rw [inf_of_le_left inf_le_right] at v
  simp only [net, Pi.neg_apply] at u v
  by_contra! ne
  nlinarith

end Spike

variable [CutOK L] [MetricSpace L] [RankMetric L] {b : L → ℝ}

private theorem profile (h : Tariff b) (hc : Continuous b) (ho : b ⊥ = 0) :
    (∃ F : Score L, (∀ t, Spike b t (F.ge t)) ∧ (∀ t, Spike b t (F.gt t))) ∧
    (∀ m : Meter L ℝ, (∀ t, Spike b t (m.score.ge t)) →
      Integrable id m.measure ∧ (∫ t, t ∂m.measure) = b ⊤) := by
  let D : Degree L := {
    toFun := fun x => b x
    bot := by simp [ho]
    top_ne_bot := by simp
    bounded := by
      obtain ⟨c, hle⟩ := h.bdd
      exact ⟨c, fun x => EReal.coe_le_coe_iff.mpr (hle x)⟩
    supermod := by
      intro x y
      rw [← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (h.super x y)
    usc := by
      rw [← metric_eq_ranked]
      exact (continuous_coe_real_ereal.comp hc).upperSemicontinuous
  }
  have ne (t x) : D.net t x = ↑(net b t x) := by simp [Degree.net, net]; rfl
  have sp (t x) : Spike b t x ↔ D.IsOpt t x := by
    unfold Degree.IsOpt
    constructor
    · intro k
      apply le_antisymm (D.net_le_profit ..)
      rw [D.coe_profit]
      apply iSup_le
      intro y
      rw [ne, ne]
      exact EReal.coe_le_coe_iff.mpr (k y)
    · intro k y
      rw [← EReal.coe_le_coe_iff, ← ne, ← ne, k]
      exact D.net_le_profit ..

  constructor
  · exact ⟨D.hn, fun t => (sp ..).mpr (D.opt_hn_ge t),
      fun t => (sp ..).mpr (D.opt_hn_gt t)⟩
  · intro m hm
    have e : D.IsHN m.score := fun t => (sp ..).mp (hm t)
    rw [← m.law_score, e.eq]
    refine ⟨D.hn_l1, D.mean_hn.trans ?_⟩
    change (↑(b ⊤) : EReal).toReal = _
    simp

open scoped RankMetric

private theorem exists_center (h : Mass b) :
    ∃ m : Meter L ℝ, (∀ t, Spike b t (m.score.ge t)) ∧ ∀ x, m.Splits x := by
  obtain ⟨F, f, _⟩ := (profile h.pos.toTariff h.cont h.bot).1
  obtain ⟨G, g, g'⟩ := (profile h.neg.toTariff h.cont.neg (by simp [h.bot])).1
  have span (t x) : Meter.Binary (F.ge t) (G.gt (-t)) x := by
    unfold Meter.Binary
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds.inf_nhds (F.tendsto_ge_left t)).sup_nhds tendsto_const_nhds)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Spike.span h.pos h.neg hs (f s) (g' _) x
  have compl (t) : IsCompl (F.ge t) (G.gt (-t)) := by
    constructor
    · rw [disjoint_iff]
      refine tendsto_nhds_unique_of_eventuallyEq
        (tendsto_const_nhds.inf_nhds (G.tendsto_ge_right _)) tendsto_const_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Spike.disjoint h.pos h.neg (neg_lt.mp hu) (f t) (by simpa using g u)
    · rw [codisjoint_iff]
      simpa [Meter.Binary] using span t ⊤
  obtain ⟨m, em, en⟩ := Meter.exists_score (Biscore.opp_of_cuts compl)
  refine ⟨m, by rw [em]; exact f, fun x => ?_⟩
  rw [Meter.splits_score_iff, em, en]
  exact fun t => span t x

private theorem center_duplex (h : Mass b) : ∃ m : Meter L ℝ, Duplex m id b := by
  obtain ⟨m, f, hs⟩ := exists_center h
  have v := (profile h.pos.toTariff h.cont h.bot).2 m f
  refine ⟨m, hs, measurable_id, v.1, fun x => ?_⟩
  rw [← m.loose_trim x (hs x), Meter.measure_loose]
  let c : RankIic x → ℝ := fun y => b y.val
  have hc : Tariff c := {
    bdd := h.pos.bdd.imp fun _ hx y => hx y.val
    super := fun y z => h.pos.super y.val z.val
  }
  have k := (profile hc (h.cont.comp (RankIcc.isometry_val _).continuous) h.bot).2
  symm
  change (∫ t, t ∂(m.trim x (hs x)).measure) = c ⊤
  suffices ∀ t, Spike c t ((m.trim x (hs x)).score.ge t) from (k _ this).2
  intro t y
  have ne (z) : net c t z = net b t z.val := by
    simp [net, c, RankIcc.rk_eq, CutOK.rk_bot]
  rw [ne, ne, Meter.ge_score, Meter.val_cell_trim, ← Meter.ge_score]
  exact (f t).low h.pos y.upper

public theorem massTheory : MassTheory where
  meter h := center_duplex h

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
