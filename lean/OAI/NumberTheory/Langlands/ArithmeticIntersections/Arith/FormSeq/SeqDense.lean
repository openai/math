module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq.SeqDistance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment.SegmentDistance
import OAI.NumberTheory.Langlands.SegmentSat
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Density and completeness for Cauchy envelopes -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq

open Filter Topology
open scoped Ac ENNReal

variable {R : Arith} {X Y : R.G} (E : Envelope (proto R))

public theorem d_env_const (L : Form X) (U : Sb X) :
    (E.form (const L)).d U = L.d U :=
  (E.d_eq _ _).trans (d_const U L)

private theorem const_neighbor (L : Form X) {q : Sq X Y}
    {s : Form (R := E.R) X} {t : Form (R := E.R) Y}
    (h : s.Segment t q) (hd : edist s (E.form (const L)) < ⊤) :
    ∃ M, (E.form (const L)).Segment (E.form (const M)) q := by
  obtain ⟨_,k⟩ := h.has_neighbor hd
  obtain ⟨M,w⟩ := L.exists_segment q (by rw [← d_env_const E]; exact k.lo)
    (by rw [← d_env_const E]; exact k.hi)
  have eq : ((E.form (const L)).bip (E.form (const M))).d q.rel = (L.bip M).d q.rel := by
    rw [← E.form_plus]
    exact d_env_const E (L.bip M) q.rel
  exact ⟨M, by rw [eq]; exact w.rat,
    by rw [eq,d_env_const]; exact w.left,
    by rw [eq,d_env_const,d_env_const]; exact w.right⟩

public theorem dense_const : DenseRange (fun M : Form Y => E.form (const M)) := by
  intro t
  obtain ⟨X,s,q,h⟩ := E.interval t
  change FormSeq X at s
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (EMetric.tendsto_nhds.mp (tendsto_const_env E s) ε hε).exists
  rw [edist_comm] at hn
  obtain ⟨M,k⟩ := const_neighbor E (s n) h (hn.trans_le le_top)
  exact ⟨_,⟨M,rfl⟩,(h.contract k).trans_lt hn⟩

public theorem complete : E.R.FormComplete where
  complete X := by
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨d,hd,dpos,dt⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < ⊤ by simp)
    have h (n : ℕ) : ∃ L, edist (u n) (E.form (const L)) ≤ d n := by
      obtain ⟨_,⟨L,rfl⟩,h⟩ := EMetric.mem_closure_iff.mp (dense_const E (u n)) _ (dpos n).1
      exact ⟨L,h.le⟩
    choose v hv using h
    have hc : CauchySeq v := by
      obtain ⟨b,hb,tb⟩ := EMetric.cauchySeq_iff_le_tendsto_0.mp hu
      refine EMetric.cauchySeq_iff_le_tendsto_0.mpr
        ⟨fun n => d n + b n + d n, ?_, by simpa using (dt.add tb).add dt⟩
      intro i j k hi hj
      rw [← (isometry_const E).edist_eq]
      refine (edist_triangle4 _ (u i) (u j) _).trans
        (add_le_add (add_le_add ?_ (hb i j k hi hj)) ((hv j).trans (hd.antitone hj)))
      rw [edist_comm]
      exact (hv i).trans (hd.antitone hi)
    let s := FormSeq.mk v hc
    have ht := tendsto_iff_edist_tendsto_0.mp (tendsto_const_env E s)
    refine ⟨E.form s, tendsto_iff_edist_tendsto_0.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun i => d i + edist (E.form (const (v i))) (E.form s)) atTop (𝓝 0)
          from by simpa using! dt.add ht)
        (fun _ => bot_le) (fun i =>
          (edist_triangle _ _ _).trans (add_le_add (hv i) le_rfl)))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq
