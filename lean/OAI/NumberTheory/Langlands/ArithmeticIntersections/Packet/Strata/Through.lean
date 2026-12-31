module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.PatchExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Bin.Subdivide
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic

/-!
# All-strip through-matching with full panes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
open Filter Topology

theorem Pane.gap_sum {S : Space} (P : Pane G S)
    {I : Type} [Fintype I] (b : Bin G) (c : I → Bin G) (h : ∀ i, c i ≤ b)
    (hd : Pairwise fun i j => Disjoint (c i).set (c j).set)
    (hs : ∑ i, (c i).area = b.area) (d) {a} (x y : S.pred a) :
    (P b d).gap x y = ∑ i, (P (c i) d).gap x y := by
  unfold RankPP.Window.gap RawPP.Length.gap
  rw [← P.len_sum b c h hd hs, ← P.len_sum b c h hd hs, ← Finset.sum_sub_distrib]
  simp only [RawPP.Hom.app_inf, P.res_sp]

variable [T2Space G] [SecondCountableTopology G]

theorem Pane.localize {S : Space} (P : Pane G S)
    (b : Bin G) (d) {a} (x y : S.pred a) {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ z ∈ closure b.set, ∃ U ∈ 𝓝 z,
      ∀ c : Bin G, c ≤ b → closure c.set ⊆ U →
        r * (P c d).gap x y ≤ (P c d).scale * ε) :
    (P b d).sp x ≤ (P b d).sp y := by
  have bound ε (hε : 0 < ε) : r * (P b d).gap x y ≤ (P b d).scale * ε := by
    obtain ⟨I, _, c, hc, hd, hs, hb⟩ := b.subdivide _ (h ε hε)
    rw [P.gap_sum b c hc hd hs, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
    simp only [P.scale, ← Finset.sum_mul, hs, le_refl]
  have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t' := t.const_mul (P b d).scale
  rw [← (P b d).gap_eq_zero]
  refine le_antisymm ((mul_le_mul_iff_right₀ hr).mp ?_) ((P b d).gap_nonneg x y)
  have ht := ge_of_tendsto t' (eventually_mem_nhdsWithin.mono bound)
  simpa using ht

namespace Enrichment

variable {S : Space} {ι : Type} [LinearOrder ι] {T : Stage G ι S}
  (E : Enrichment T) {i j : ι} (h : i < j) (b : Bin G) (d : ℝ≥0) (p : Pack)

theorem early_all (s t : Strip G) (hd : 0 < d) (hm : b.Early s t d) :
    (E.pane j i h b d).sp (put T p i s.profile) ≤
      (E.pane j i h b d).sp (put T p j t.profile) := by
  refine Pane.localize _ _ _ _ _ p.size_pos fun ε hε z hz => ?_
  obtain ⟨I, _, X, Y, hX, gX, gY, hXY⟩ := Patch.exists_pair s t _
    (T.fine p (max s.age t.age)) z⁻¹ (fun _ hx => hm.1 z hz (subset_closure hx)) ε hε
  refine ⟨_, continuous_inv.continuousAt (x := z) hXY, fun c _ hc => ?_⟩
  refine E.block_bound h c d p i j (.inl rfl) X Y (fun k => ?_) ε hX
  exact E.early h p (X.strip k) (Y.strip k) (le_max_left ..) (le_max_right ..)
    (gX k) (gY k) c hd ⟨fun _ hu => hc hu k,
      fun x hx => hm.2 x (closure_mono (Y.subset k) hx)⟩

theorem late_all (s t : Strip G) (hd : 0 < d) (hm : b.Late s t d) :
    (E.pane j i h b d).sp (put T p j s.profile) ≤
      (E.pane j i h b d).sp (put T p i t.profile) := by
  refine Pane.localize _ _ _ _ _ p.size_pos fun ε hε z hz => ?_
  obtain ⟨I, _, X, Y, hX, gX, gY, hXY⟩ := Patch.exists_pair s t _
    (T.fine p (max s.age t.age)) z (fun _ hx => hm.1 z hz (subset_closure hx)) ε hε
  refine ⟨_, hXY, fun c _ hc => ?_⟩
  refine E.block_bound h c d p j i (.inr rfl) X Y (fun k => ?_) ε hX
  exact E.late h p (X.strip k) (Y.strip k) (le_max_left ..) (le_max_right ..)
    (gX k) (gY k) c hd ⟨fun _ hu => hc hu k,
      fun x hx => hm.2 x (closure_mono (X.subset k) hx)⟩

end Enrichment
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
