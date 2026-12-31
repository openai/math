module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Lot.Extension
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Recognition of both marginal cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Lot

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {S : House L}

/-- The relaxation realizes the raw calls and energy, and
its slope flag has as upper and strict cuts the largest and
smallest limiting maximizers (raw tests). -/
structure Tracks (A : Lot S) (D : Degree L) : Prop where
  call (t) : D.profit (-t) = A.call.A t
  total : D.total = A.call.total
  energy : D.energy = A.call.energy
  reaches (t : ℝ) {x} (hx : x = D.hn.ge (-t) ∨ x = D.hn.gt (-t)) {ε} (he : 0 < ε) :
    ∃ y, S.good y ∧ rdist y x < ε ∧ A.call.A t - ε < A.ask t y
  hem (t : ℝ) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ z, S.good z → A.call.A t - δ < A.ask t z →
      gap z (D.hn.ge (-t)) < ε ∧ gap (D.hn.gt (-t)) z < ε

namespace Extension

variable {A : Lot S} {D : Degree L} (h : A.Extension D)
include h

omit [CutOK L] in
lemma net (t) {z} (g : S.good z) : ↑(A.ask t z) ≤ D.net (-t) z := by
  rw [ask,Degree.net,neg_mul,EReal.coe_neg,sub_eq_add_neg,neg_neg,EReal.coe_add]
  exact add_le_add (h.le g) le_rfl

omit [CutOK L] in
private lemma attain (t) {x} (k : D.IsOpt (-t) x) {ε} (he : 0 < ε) :
    ∃ y, S.good y ∧ rdist y x < ε ∧ D.profit (-t) - ε < A.ask t y := by
  have p : 0 < |t|+1 := by positivity
  obtain ⟨y,g,d,b⟩ := h.approx k.ne_bot (div_pos he p)
  rw [k.degree_eq,EReal.toReal_coe] at b
  refine ⟨y,g,d.trans_le (div_le_self he.le (le_add_of_nonneg_left (abs_nonneg _))),?_⟩
  have e : t * (rk x - rk y) ≤ |t| * (ε/(|t|+1)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_rk_sub_le_rdist ..).trans d.le) (abs_nonneg _)
  unfold ask
  linarith only [e,b,mul_div_cancel₀ ε p.ne']

lemma call (t) : D.profit (-t) = A.call.A t := by
  symm
  refine le_antisymm (A.call_le fun z g => EReal.coe_le_coe_iff.mp
    ((h.net _ g).trans (D.net_le_profit ..))) ?_
  by_contra! n
  obtain ⟨y,g,_,b⟩ := h.attain _ (D.opt_hn_ge _) (sub_pos.mpr n)
  rw [sub_sub_cancel] at b
  exact b.not_ge (A.test t g)

private lemma hem (t : ℝ) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ z, S.good z → A.call.A t - δ < A.ask t z →
      gap z (D.hn.ge (-t)) < ε ∧ gap (D.hn.gt (-t)) z < ε := by
  let := Ranked.metricSpace L
  obtain ⟨a,da,ha⟩ := ((Metric.tendsto_nhds.mp (D.hn.tendsto_ge_left (-t))
    _ (half_pos he)).and self_mem_nhdsWithin).exists
  obtain ⟨b,db,hb⟩ := ((Metric.tendsto_nhds.mp (D.hn.tendsto_ge_right (-t))
    _ (half_pos he)).and self_mem_nhdsWithin).exists
  rw [dist_comm] at db
  have pa := sub_pos.mpr ha
  have pb := sub_pos.mpr hb
  let δ := min ((-t-a)*(ε/2)) ((b - -t)*(ε/2))
  refine ⟨δ, lt_min (mul_pos pa (half_pos he)) (mul_pos pb (half_pos he)), fun z g k => ?_⟩
  rw [← h.call] at k
  have aux {p x : ℝ} {w} (hp : 0 < p) (low : δ ≤ p*(ε/2))
      (f : D.net (-t) z + ↑(p*x) ≤ D.net (-t) w) : x < ε/2 := by
    have e := ((add_le_add (h.net _ g) le_rfl).trans f).trans (D.net_le_profit ..)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff] at e
    exact (mul_lt_mul_iff_right₀ hp).mp (by linarith only [e,k,low])
  have u := aux pa (min_le_left ..) ((D.opt_hn_ge a).inf_gain (-t) z)
  have v := aux pb (min_le_right ..) ((D.opt_hn_ge b).sup_gain (-t) z)
  rw [show ε = ε/2 + ε/2 by ring]
  exact ⟨(gap_triangle ..).trans_lt (add_lt_add u ((gap_le_rdist ..).trans_lt da)),
    (gap_triangle ..).trans_lt (add_lt_add ((gap_le_rdist ..).trans_lt db) v)⟩

theorem sight {t z} (g : A.Sight t z) : z ≤ D.hn.ge (-t) := by
  apply gap_nonpos.mp
  by_contra! e
  obtain ⟨δ,p,f⟩ := h.hem t e
  obtain ⟨y,k,_,v⟩ := h.attain t (D.opt_hn_ge _) p
  rw [h.call] at v
  exact (f _ (S.sup k g.good) (v.trans_le (g.add y k))).1.not_ge
    (gap_mono_left le_sup_right _)

variable [Degree.EnergyAPI.{0}]

theorem tracks : A.Tracks D := by
  have tot : D.total = A.call.total := h.total
  refine ⟨h.call,tot,?_,?_,h.hem⟩
  · rw [D.ef.energy_eq, Call.energy]
    have f t : D.profit t = A.call.A (-t) := by simpa using h.call (-t)
    simp only [Degree.loss,f,neg_neg,tot]
    rfl
  · intro t x hx ε p
    rw [← h.call]
    rcases hx with rfl|rfl
    · exact h.attain t (D.opt_hn_ge _) p
    · exact h.attain t (D.opt_hn_gt _) p

lemma l2 (f : A.call.Finite) : D.hn.L2 :=
  D.energy_ne_top.mp (by rw [h.tracks.energy]; exact f)

end Extension
end Lot
end OAI.NumberTheory.Langlands.BlochKato.Joint
