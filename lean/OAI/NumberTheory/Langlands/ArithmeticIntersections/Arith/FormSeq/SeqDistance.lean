module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq.SeqProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Metric on Cauchy envelopes -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq

open Filter Topology
open scoped Ac ENNReal

variable {R : Arith} {X : R.G} (E : Envelope (proto R))
    (s t : FormSeq X)

theorem tendsto_env (U : Sb X) :
    Tendsto (fun i => (s i).d U) atTop (𝓝 ((E.form s).d U)) := by
  rw [E.d_eq]
  exact s.tendsto U

private theorem tendsto_pole :
    Tendsto (fun i => (s i).pole (t i) (aid _)) atTop
      (𝓝 ((E.form s).pole (E.form t) (aid _))) := by
  let a : EReal := (E.form s).deg
  let b := -((E.form s).bip (E.form t)).d (aid X).graph
  have ha : Tendsto (fun i => ((s i).deg : EReal)) atTop (𝓝 a) := by
    simp only [a, ← Form.d_top]; exact tendsto_env ..
  have hb : Tendsto (fun i => -((s i).bip (t i)).d (aid X).graph) atTop (𝓝 b) := by
    unfold b
    rw [← E.form_plus]
    exact (tendsto_env E (s.plus t) _).neg
  exact (EReal.continuous_toENNReal.tendsto _).comp
    ((EReal.continuousAt_add (p := (a,b)) (.inl (EReal.coe_ne_top _))
    (.inl (EReal.coe_ne_bot _))).tendsto.comp (ha.prodMk_nhds hb))

theorem tendsto_edist :
    Tendsto (fun i => edist (s i) (t i)) atTop (𝓝 (edist (E.form s) (E.form t))) := by
  simp only [Form.edist_eq]
  exact (tendsto_pole E s t).add (tendsto_pole E t s)

theorem isometry_const : Isometry (fun L : Form X => E.form (const L)) :=
  fun {L M} => tendsto_nhds_unique (tendsto_edist E (const L) (const M)) tendsto_const_nhds

theorem tendsto_const_env :
    Tendsto (fun i => E.form (const (s i))) atTop (𝓝 (E.form s)) := by
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := exists_between hε
  obtain ⟨n,H⟩ := EMetric.cauchySeq_iff.mp s.cauchy δ hδ
  filter_upwards [eventually_ge_atTop n] with i hi
  exact lt_of_le_of_lt (le_of_tendsto (tendsto_edist E (const (s i)) s)
    ((eventually_ge_atTop n).mono fun j hj => (H i hi j hj).le)) h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq
