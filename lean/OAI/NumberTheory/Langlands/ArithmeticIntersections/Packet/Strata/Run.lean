module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Grid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Enrich

/-!
# Existence of samples filling every bin
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
open TimeGroup _root_.MeasureTheory Filter Topology

private def fixing (s : Finset Wire) : Subgroup Sym where
  carrier := {g | ∀ x : Wire, x ∉ s → g • x = x}
  one_mem' := fun x _ => one_smul _ x
  mul_mem' := by
    intro g h hg hh x hx
    rw [mul_smul, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    exact (congrArg (g⁻¹ • ·) (hg x hx).symm).trans (inv_smul_smul _ _)

private theorem finite_fixing (s : Finset Wire) : Finite (fixing s) := by
  have mem (g : fixing s) (x : s) : g.val • x.val ∈ s := by
    by_contra hn
    have e := (fixing s).inv_mem g.property _ hn
    rw [inv_smul_smul] at e
    exact hn (e ▸ x.property)
  refine Finite.of_injective (fun g : fixing s => fun x : s =>
    (⟨g.val • x.val, mem g x⟩ : s)) ?_
  intro g h e
  have he (x : Wire) : g.val • x = h.val • x := by
    by_cases hx : x ∈ s
    · exact congrArg Subtype.val (congrFun e ⟨x, hx⟩)
    · rw [g.property x hx, h.property x hx]
  exact Subtype.ext (funext fun t => Equiv.ext fun c => congrArg Wire.copy (he ⟨t, c⟩))

private def sample (D : Grid G) (i : ℕ × Finset Wire) : Sample G := by
  classical
  exact {
    cells := Finset.univ.image (D.cell i.1)
    disj := by
      intro c hc b hb ne
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      exact D.disjoint_cell i.1 (fun e => ne (congrArg _ e))
    sym := fixing i.2
    finite := finite_fixing i.2
  }

private theorem filled (D : Grid G) (b : Bin G) :
    Tendsto (fun n => (sample D (n, ∅)).mass b) atTop (𝓝 b.area) := by
  classical
  let s n := sample D (n, ∅)
  apply tendsto_area_sum b (fun n (c : (s n).sub b) => c.val)
  · intro n x y ne
    exact (s n).disj ((s n).mem_sub.mp x.property).1 ((s n).mem_sub.mp y.property).1
      (fun e => ne (Subtype.ext e))
  · exact fun n x => ((s n).mem_sub.mp x.property).2
  · apply D.cover
    intro x hx
    refine ⟨_, b.isOpen.mem_nhds hx, fun n i hi => ?_⟩
    have hm : D.cell n i ∈ (s n).cells :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact ⟨⟨_, (s n).mem_sub.mpr ⟨hm, subset_closure.trans hi⟩⟩,
      subset_closure.trans (D.closure_core n i)⟩

theorem Run.exists [T2Space G] [SecondCountableTopology G] :
    Nonempty (Run G (ℕ × Finset Wire)) := by
  obtain ⟨D⟩ : Nonempty (Grid G) := Grid.exists
  let U : UFrame (ℕ × Finset Wire) := ⟨Ultrafilter.of (atTop ×ˢ atTop)⟩
  have le : U.f ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have f : Tendsto Prod.fst U.f atTop := tendsto_fst.mono_left le
  have s : Tendsto Prod.snd U.f atTop := tendsto_snd.mono_left le
  exact ⟨{
    U := U
    ci := ⟨_, f⟩
    s := sample D
    mass b := (filled D b).comp f
    sym g hg := by
      filter_upwards [s.eventually (eventually_ge_atTop hg.toFinset)] with i hi
      intro x hx
      by_contra h
      exact hx (hi (hg.mem_toFinset.mpr h))
  }⟩

theorem Source.enrich [RankQuotients.{0}] [T2Space G] [SecondCountableTopology G]
    {S : Space} {ι : Type} [LinearOrder ι] {T : Stage G ι S}
    (Q : Source T) : Nonempty (Enrichment T) :=
  Q.enrich_of_run (Classical.choice Run.exists)

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
