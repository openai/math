module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Tangent stabilizer test also works with fewer wires. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]

private lemma tiny {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) :
    ∃ a : Profile G, 0 < a.mass ∧ a.Thin U c 1 := by
  obtain ⟨K,hK,i,j⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  refine ⟨Profile.strip hK.measurableSet hK.closure ⟨c,hc.le⟩, ?_, Profile.thin_one.mpr ?_⟩
  · erw [Profile.mass_strip]
    exact mul_pos (ENNReal.toReal_pos
      ((isOpen_interior.measure_pos _ ⟨_,i⟩).trans_le (measure_mono interior_subset)).ne'
      hK.measure_lt_top.ne) hc
  · erw [Profile.coe_strip]
    refine ⟨Set.support_indicator_subset.trans (j.trans interior_subset),
      fun x => ?_⟩
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact le_rfl
    · rw [Set.indicator_of_notMem hx]; exact hc.le

public theorem tangent_stabilizer [StructureAPI] [EvalGapKit] {m : PrimeMotion B.P G} (hm : m.IsLevel)
    {t : Tape B.P (1/50)} (full : t.Full) {l : t.Label G} (ph : l.Phase m)
    {W : WireClass B.R} (ht : W.HasTape t)
    {v : B.R.Place} (s : Specialization v) [s.Good] {e : v.Eval} {x : m.D.Pt}
    (hx : m.D.restrictSpec e.point = x.toPoint) (z : TimeGroup G) :
    (∀ (X : B.R.N), W.OK (B.R.ofN X) → ∀ p : B.R.wires.pred X, m.D.sub.mem p →
      e.tanDist s (B.R.ofN X) p (m.D.eval z p) = 0) ↔ z • x = x := by
  have h := hm.structured.toWspLaws
  constructor
  · intro test
    have turn (X : B.R.N) (q : W.OK (B.R.ofN X)) (p : B.R.wires.pred X)
        (hp : m.D.sub.mem p) : m.D.wsp (z • x) p = m.D.wsp x p := by
      refine (h.wsp_smul x z hp).trans ?_
      exact (dist_eq_zero.mp
        ((h.wsp_tanDist s hx hp (m.D.eval_mem z p)).trans (test _ q p hp))).symm
    obtain ⟨slot,det,-⟩ := StructureAPI.lie hm full ph
    refine det _ _ fun U hU c hc => ?_
    obtain ⟨a,h₁,h₂⟩ := tiny hU hc
    refine ⟨a,h₁,h₂, Filter.Eventually.frequently ?_⟩
    filter_upwards [slot a, eventually_ge_atTop 0] with w hw hw0
    intro n
    have p : m.D.sub.mem (X := n.inN) (l.kernel w a) := hw.choose_spec
    exact turn n.inN (ht hw0) _ p
  · intro hz X _ p hp
    exact (h.tanStab_iff s hx z).mpr hz X p hp

end OAI.NumberTheory.Langlands.FundamentalCurve
