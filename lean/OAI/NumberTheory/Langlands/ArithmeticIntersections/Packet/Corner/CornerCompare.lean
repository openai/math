module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic

/-!
# Full and corner stabilization give the same relaxed height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Topology ENNReal

namespace Corner

variable {K : WordKit} {X Y Z : Word} {h : K.Height} (c : Choice h)

private theorem cover (e : X.Placement) (s : Set Wire) (hs : s.Finite) :
    ∃ l, ∃ d : (extend X l).Placement, d.pull (emb X l) = e ∧ s ⊆ d.range := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨[],e,rfl,empty_subset _⟩
  | @insert w s _ _ ih =>
    obtain ⟨l,d,rfl,h⟩ := ih
    by_cases hw : w ∈ d.range
    · exact ⟨l,d,rfl,insert_subset hw h⟩
    · have hd : Disjoint d.range w.place.range := by
        rwa [w.range_place, disjoint_singleton_right]
      have hsub : insert w s ⊆ (d.pair w.place hd).range := by
        rw [d.range_pair, w.range_place, union_singleton]
        exact insert_subset_insert h
      exact ⟨w.tag::l,d.pair w.place hd,rfl,hsub⟩

/-- Comparison for arbitrary corner choices with the equipartition property. -/
theorem canPay_iff (T : K.Stabilization) (e : X.Placement) (x : P K X) (v : ℝ≥0∞)
    {allowed : List Tag → Prop} {r} (ha' : ∀ l, allowed (r l)) (hr : Rebase h X r) :
    CanPay c allowed x v ↔ T.gauge h (T.put e x) ≤ v := by
  rw [canPay_iff_soft]
  constructor
  · intro H
    by_contra! hv
    obtain ⟨a,ha,hg⟩ := exists_between hv
    obtain ⟨ε,hε,hne⟩ := EMetric.mem_nhds_iff.mp ((T.gauge h).lsc _ _ a hg)
    obtain ⟨b,hb,t,ht,h0⟩ := expensive ha hε
    obtain ⟨l,_,hl⟩ := H b hb t ht
    obtain ⟨d,rfl⟩ := e.extend (emb X l)
    obtain ⟨y,hy⟩ := iInf_lt_iff.mp hl
    obtain ⟨hd,hp⟩ := h0 _ _ hy
    have near : edist (T.put d y) (T.put (d.pull (emb X l)) x) < ε := by
      rwa [← T.put_cyl, edist_comm, edist_dist, T.dist_put, ← edist_dist]
    have H' : a < T.gauge h (T.put d y) := hne near
    exact H'.not_ge ((T.upper ..).trans hp.le)
  · intro hv b hb t ht
    obtain ⟨a,ha,ε,hε,h0⟩ := cheap hb ht
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    have hf := (hδε.trans_le le_top).ne
    obtain ⟨Y,p,y,hd,hp⟩ := T.recover h (T.put e x)
      δ.toReal (ENNReal.toReal_pos hδ.ne' hf) a (hv.trans_lt ha)
    obtain ⟨l,d,rfl,hsub⟩ := cover e _ p.finite_range
    obtain ⟨f,rfl⟩ := p.exists_pull d hsub
    obtain ⟨z,hz,hzp⟩ := hr l x (K.cyl f y)
    refine ⟨r l, ha' l, (soft_le _ _ _ z).trans_lt (h0 _ _ ?_
      (hzp.trans_lt ((h.cyl_le ..).trans_lt hp)))⟩
    rw [← T.put_cyl, ← T.put_cyl, T.dist_put] at hd
    rw [edist_dist, hz]
    exact ((ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hf).mpr hd).trans hδε

end Corner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
