module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.FocusClopen

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Focus

/-! The focusing input for kernel splitting. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable {f : Profile G} {w : ℝ}


variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]

lemma Phase.canFocusClopen [HaveTapeRank] (h : l.Phase m) : l.source.CanFocusClopen := by
  rintro w hw I o ⟨x,i⟩ U u n c hc
  have pos : 0 < (haarProb G).real U :=
    ENNReal.toReal_pos (u.isOpen.measure_pos _ n).ne' (measure_ne_top _ _)
  obtain ⟨f,focus,B,k,s⟩ := h.separation.exists_focus_rect h.label h.tape
    h.interpolates (o.mem_nhds i) u.isClosed.isCompact pos u.isOpen subset_rfl hc
  refine ⟨f,focus w,?_⟩
  intro t g hg g' hg'
  rw [le_antisymm s.upper s.le]
  unfold Box.interiorBar
  by_cases ht : t.toAdd ∈ B.band.interior
  · rw [indicator_of_mem,indicator_of_mem]
    · exact ⟨ht,hg'⟩
    exact ⟨ht,hg⟩
  rw [indicator_of_notMem, indicator_of_notMem] <;> exact fun q => ht q.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
