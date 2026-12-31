module

import Mathlib.Topology.Sequences
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.Degree.PairingLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Closure of pairing by the form metric -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing

open Filter Topology

variable {R S : Arith} {g : AF R.G S.G} {a b : ℝ}
    {X : R.G} {L : Form X} {M : Form (g X)}

def seqClosure (P : Pairing R S g) : Pairing R S g := fun X L M =>
  ∃ (u : ℕ → _) (v : ℕ → _), (∀ i, P X (u i) (v i)) ∧
    Tendsto u atTop (𝓝 L) ∧ Tendsto v atTop (𝓝 M)

variable {P : Pairing R S g}

theorem toSeqClosure (h : P X L M) : P.seqClosure X L M :=
  ⟨_,_,(fun _ => h), tendsto_const_nhds, tendsto_const_nhds⟩

theorem Additive.seqClosure (h : P.Additive) : P.seqClosure.Additive := by
  rintro _ _ _ _ _ _ ⟨u,v,hu,hu',hv⟩ ⟨r,s,hr,hr',hs⟩
  exact ⟨_,_, (fun i => h (hu i) (hr i)),
    Form.uniformContinuous_bip.continuous.continuousAt.tendsto.comp (hu'.prodMk_nhds hr'),
    (Form.isometry_reframe _).continuous.continuousAt.tendsto.comp (
      Form.uniformContinuous_bip.continuous.continuousAt.tendsto.comp (hv.prodMk_nhds hs))⟩

theorem Monoidal.seqClosure {t : g.Monoidal} (h : P.Monoidal t) :
    P.seqClosure.Monoidal t where
  unit := toSeqClosure h.unit
  tensor := by
    rintro _ _ _ _ _ _ ⟨u,v,hu,hu',hv⟩ ⟨r,s,hr,hr',hs⟩
    exact ⟨_,_, (fun i => h.tensor (hu i) (hr i)),
      Form.uniformContinuous_tensor.continuous.continuousAt.tendsto.comp (hu'.prodMk_nhds hr'),
      (Form.isometry_reframe _).continuous.continuousAt.tendsto.comp (
        Form.uniformContinuous_tensor.continuous.continuousAt.tendsto.comp (hv.prodMk_nhds hs))⟩

theorem Degree.seqClosure (h : P.Degree a b) :
    P.seqClosure.Degree a b := by
  rintro X L M ⟨u,v,hp,hu,hv⟩ U hU
  have hs : Tendsto (fun i => (u i).d U) atTop (𝓝 (L.d U)) :=
    ((Form.continuous_d U).tendsto _).comp hu
  have ht := (EReal.tendsto_toReal (L.d_ne_top U) hU).comp hs
  refine tendsto_nhds_unique ((Form.continuous_d (g.sub U)).continuousAt.tendsto.comp hv)
    ((EReal.tendsto_coe.mpr ((ht.const_mul a).add_const (b * R.rank U.obj))).congr' ?_)
  filter_upwards [hs.eventually_ne hU] with i hi
  exact (h (hp i) U hi).symm

theorem Degree.dom_seqClosure [S.FormComplete]
    (hd : P.Degree a b) (ha : P.Additive)
    (h : L ∈ closure {L' | P.dom X L'}) :
    P.seqClosure.dom X L := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ i, ∃ L', P X (u i) L' at hu
  choose v hv using hu
  have hc : CauchySeq v := by
    obtain ⟨e,he,he'⟩ := EMetric.cauchySeq_iff_le_tendsto_0.mp ht.cauchySeq
    let c := max a 1
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    exact EMetric.cauchySeq_iff_le_tendsto_0.mpr
      ⟨_, (fun i j k hi hj =>
        (hd.edist_le ha (hv i) (hv j) hc (le_max_left ..)).trans
          (mul_le_mul' le_rfl (he i j k hi hj))), by
        simpa only [mul_zero] using!
          ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := c))).tendsto _).comp he'⟩
  obtain ⟨M,hv'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨M,u,v,hv,ht,hv'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing
