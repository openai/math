module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.TrialHN

/-!
# Comparison for pulsing degrees

The endpoint value cannot grow; if there is no loss, all values on
paired levels match.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

section
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

public theorem Score.Bounded.hn_add {D E : Degree L}
    (h : D.hn.Bounded) (g : E.hn.Bounded) : (D + E).hn.Bounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨a',b',ha',hb'⟩ := g
  rw [Degree.hn_le_constant_iff] at hb hb'
  rw [Degree.constant_le_hn_iff] at ha ha'
  refine ⟨a+a', b+b', (Degree.constant_le_hn_iff ..).mpr (fun x => ?_),
    (Degree.hn_le_constant_iff ..).mpr (fun x => ?_)⟩
  · rw [Degree.total_add, add_mul, add_sub_add_comm, EReal.coe_add]
    exact add_le_add (ha x) (ha' x)
  · rw [add_mul, EReal.coe_add]
    exact add_le_add (hb x) (hb' x)

public theorem Score.Bounded.hn_degree {f : Score L} (hf : f.Bounded) :
    f.degree.hn.Bounded := by rwa [Score.hn_degree hf.l2.l1]

public theorem Degree.Neutral.bounded_hn {D : Degree L} (h : D.Neutral) :
    D.hn.Bounded := h.hn_eq_zero ▸ Score.bounded_constant 0

end

open ArithmeticIntersections ScorePair Search

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {R : Receiver L M} {D : Degree L} {e : M → EReal}

public theorem Score.Bounded.tame (hb : D.hn.Bounded) : Tame D := by
  obtain ⟨_,b,_,hb⟩ := hb
  refine ⟨fun x a h => ?_, b, (D.hn_le_constant_iff _).mp hb⟩
  let := Ranked.metricSpace L
  exact Metric.eventually_nhds_iff.mp ((D.usc x a h).mono (fun _ h => h.le))

private theorem mean (f : Score L) (hf : f.Bounded) :
    D ⊤ + f.mean = (D + f.degree).hn.mean := by
  rw [Degree.mean_hn, Degree.coe_total, Degree.add_apply, Score.degree_apply hf.l2.l1,
    Score.pair_ind_top]

namespace ArithmeticIntersections.Receiver

public theorem Pulses.compared (h : R.Pulses D e)
    (hd : D.hn.Bounded) (he : Tame e) (htop : e ⊤ = R.pair.ratio * D ⊤) :
    R.pair.Compared D e := by
  refine ⟨hd.tame, he, htop, ?_⟩
  intro f y hfy
  have hf := hfy.bounded.1
  rw [R.matches_sig hfy]
  refine ⟨_, _, R.tests (hd.hn_add hf.hn_degree), Degree.trial _ (fun x => ?_),
    h _ hf, mean f hf⟩
  rw [Degree.add_apply, Score.degree_apply hf.l2.l1]
  rfl

public theorem Pulses.endpoint_le (h : R.Pulses D e)
    (hd : D.hn.Bounded) (he : Tame e) :
    e ⊤ ≤ R.pair.ratio * D ⊤ := by
  have hf : Score.Bounded (0 : Score L) := Score.bounded_constant _
  have hp := hd.hn_add hf.hn_degree
  have H := majorant he (R.tests hf).bq (R.tests hp).bq (h _ hf) ⊤
  rw [fee_top, fee_top, ← R.matches_sig R.pair.zero, Score.mean_zero,
    EReal.coe_zero, add_zero] at H
  refine H.trans ((EReal.coe_le_coe_iff.mpr (R.mean_le hp)).trans_eq ?_)
  rw [EReal.coe_mul, ← mean _ hf, Score.mean_zero, EReal.coe_zero, add_zero]

end ArithmeticIntersections.Receiver
end OAI.NumberTheory.Langlands
