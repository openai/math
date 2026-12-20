module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Pin
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted

/-!
# Degree recovery by pinning

As both penalties tend to +∞, pinning costs at regular targets converge
to minus degree. At nonregular targets, they tend to +∞ for closed degrees.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  [PseudoMetricSpace L] [DistRank L] {D : Deg L ℝ} {x : L}

variable {α : Type*} {l : Filter α} {t s : α → ℝ}

lemma Feasible.eventually_le_pinCost_of_near (h : D.Feasible) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y < -c)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    ∀ᶠ i in l, c ≤ D.pinCost x (t i) (s i) := by
  obtain ⟨δ, hδ, hk⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c ≤ D.pinCost x a a := h.exists_le_pinCost hδ fun y hy hxy =>
    by simpa using neg_le_neg (hk ((DistRank.eq y x).trans_lt hxy) hy).le
  filter_upwards [ht.eventually (eventually_ge_atTop a), hs.eventually (eventually_ge_atTop a)]
    with i ht hs
  exact ha.trans (h.pinCost_mono x ht hs)

lemma Feasible.tendsto_pinCost_of_usc (h : D.Feasible) (hx : D.Reg x)
    (hu : UpperSemicontinuousWithinAt D.deg {y | D.Reg y} x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    exact (h.eventually_le_pinCost_of_near (eventually_nhdsWithin_iff.mp
      (hu (-c) (by simpa using neg_lt_neg hc))) ht hs).mono fun _ => hbc.trans_le
  · exact fun b hb => Eventually.of_forall fun _ => (h.pinCost_le_neg hx _ _).trans_lt hb

lemma RelativeLaw.tendsto_pinCost (h : D.RelativeLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma RelativeLaw.tendsto_pinCost_diag (h : D.RelativeLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Weak.tendsto_pinCost (h : D.Weak) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.feasible.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma Weak.tendsto_pinCost_diag (h : D.Weak) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma ClosedLaw.tendsto_pinCost (h : D.ClosedLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma ClosedLaw.tendsto_pinCost_diag (h : D.ClosedLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Good.tendsto_pinCost (h : D.Good) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma Good.tendsto_pinCost_diag (h : D.Good) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

namespace ClosedLaw
variable (h : D.ClosedLaw) {c : ℝ}
include h

lemma tendsto_pinCost_atTop (hx : ¬ D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l atTop :=
  tendsto_atTop.mpr fun _ =>
    h.eventually_le_pinCost_of_near (h.usc.eventually fun k => (hx k).elim) ht hs

lemma pinCost_diag_le_iff :
    (∀ t, 0 ≤ t → D.pinCost x t t ≤ c) ↔ D.Reg x ∧ -D.deg x ≤ c := by
  refine ⟨fun k => ?_, fun ⟨hx, hc⟩ _ _ => (h.pinCost_le_neg hx _ _).trans hc⟩
  have ke := (eventually_ge_atTop (0 : ℝ)).mono k
  by_cases hx : D.Reg x
  · exact ⟨hx, le_of_tendsto (h.tendsto_pinCost_diag hx) ke⟩
  · obtain ⟨_, hl, hg⟩ := (ke.and
      ((h.tendsto_pinCost_atTop hx tendsto_id tendsto_id).eventually (eventually_gt_atTop c))).exists
    exact (not_le_of_gt hg hl).elim

lemma tendsto_pinCost_iff [l.NeBot]
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 c) ↔
      D.Reg x ∧ -D.deg x = c := by
  constructor
  · intro k
    by_cases hx : D.Reg x
    · exact ⟨hx, tendsto_nhds_unique (h.tendsto_pinCost hx ht hs) k⟩
    · exact (not_tendsto_atTop_of_tendsto_nhds k (h.tendsto_pinCost_atTop hx ht hs)).elim
  · rintro ⟨hx, rfl⟩
    exact h.tendsto_pinCost hx ht hs

lemma tendsto_pinCost_diag_iff :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 c) ↔ D.Reg x ∧ -D.deg x = c :=
  h.tendsto_pinCost_iff tendsto_id tendsto_id

end ClosedLaw
end OAI.NumberTheory.BSD.RADCOM.Deg
