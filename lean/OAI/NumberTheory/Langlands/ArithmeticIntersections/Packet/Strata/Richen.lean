module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Through
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.LayerDepth

/-!
# Assembling richly layered stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space} {ι : Type} [LinearOrder ι] {T : Stage G ι S}

variable [T2Space G] [SecondCountableTopology G]

theorem Enrichment.richen (E : Enrichment T) :
    ∃ V : Stage G ι S, V.Rich ∧ V.slot = T.slot ∧ V.gauge = T.gauge := by
  let hor (j i : ι) (c : Cell G) (d : ℝ) :=
    if h : i < j then E.pane j i h (.ofCell c) d.toNNReal else T.horizon j i c d
  have eq {i j} (h : i < j) (c d) : hor j i c d = E.pane j i h (.ofCell c) d.toNNReal :=
    dite_eq_left h
  let V : Stage G ι S := {
    slot := T.slot
    mds := T.mds
    slot_smul := T.slot_smul
    gauge := T.gauge
    good _ _ _ := True
    fine _ _ x := ⟨_, Filter.univ_mem, fun _ _ => trivial⟩
    fresh := T.fresh
    fee p c _ := Strata.fee T p c
    horizon := hor
    scale h _ _ hd := by rw [eq h, Pane.scale, Bin.area_ofCell, Real.coe_toNNReal _ hd]
    rect h _ _ _ := by rw [eq h]; exact E.rect h _ _
    depth h _ _ _ ha hb := by
      rw [eq h, eq h, eq h, Real.toNNReal_add ha hb]
      exact Layer.depth _ _ _
    pays j _ _ i c d hi _ hc := by
      simp_rw [fun k => eq (hi k) (c k) (d k)]
      exact E.pays j i (fun k => .ofCell (c k)) _ hi hc
    early h p s t _ _ _ _ _ c _ hd hm := by
      rw [eq h]
      refine E.early_all h (.ofCell c) _ p s t (Real.toNNReal_pos.mpr hd) ?_
      rw [Real.coe_toNNReal _ hd.le]; exact hm
    late h p s t _ _ _ _ _ c _ hd hm := by
      rw [eq h]
      refine E.late_all h (.ofCell c) _ p s t (Real.toNNReal_pos.mpr hd) ?_
      rw [Real.coe_toNNReal _ hd.le]; exact hm
  }
  let B : Enrichment V := {
    pane := E.pane
    compat := E.compat
    rect := E.rect
    pays := E.pays
    early h p s t _ _ _ _ _ b d := E.early_all h b d p s t
    late h p s t _ _ _ _ _ b d := E.late_all h b d p s t
  }
  refine ⟨V, ⟨fun _ _ _ => trivial, B, fun i j h c d => ?_⟩, rfl, rfl⟩
  change E.pane j i h _ d = hor _ _ _ _
  rw [eq h, Real.toNNReal_coe]

/-- Replace windows to make a stage rich without changing slots or
gauges. Hypotheses: layer corroboration, and good cells equivariant. -/
theorem richen [RankQuotients.{0}]
    (hb : ∀ i j, i < j → ∀ c, Backed (fun d => T.horizon j i c d))
    (hg : ∀ g : Sym, ∀ p a c, T.good p a c → T.good (g • p) a c) :
    ∃ V : Stage G ι S, V.Rich ∧ V.slot = T.slot ∧ V.gauge = T.gauge := by
  obtain ⟨Q⟩ := Source.exists_of_backed hb hg
  obtain ⟨E⟩ := Q.enrich
  exact E.richen

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
