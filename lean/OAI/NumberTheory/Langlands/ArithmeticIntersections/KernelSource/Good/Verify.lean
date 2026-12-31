module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Estimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SlotTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Defect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Near
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Penalty laws from slope laws
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}

namespace Good

variable [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) (hw : 0 < w)
include hk hw

variable [DeviationAPI]

theorem obs_sat {z : TimeGroup G} (hF : F ≤ k.focusing w z)
    {A : R.Bundle} (ha : A.Neutral) {S : A.Cut} (hs : A.Rational S)
    {U : ((k.T w).tensor A).Cut} (hu : ((k.T w).tensor A).Clear U)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ f in F, gap U ((k.ker w f).boxPlus S) ≤ f.mass * ε) :
    k.Obs F w (A.sat S) (((k.T w).tensor A).sat U) := by
  have ht := hk.source.neutral hw.le
  refine ⟨ht, ha.obj, hu.sat_neutral (ht.tensor ha), fun ε he ↦ ?_⟩
  have := hs.isSat.2
  obtain ⟨δ,hδ,hc⟩ := hk.chi_small_slot hw hF (A.sat S).quot he
  filter_upwards [h δ hδ, hc, (aims_of_le hF).rational hk.toRankLaws hw tendsto_const_nhds]
    with f hf hc hr
  refine (k.owes_slotDefect ..).mono le_rfl (hc _ ?_)
  rwa [k.rk_slotDefect _ _ A hr, hu.asRat.fiber_sat, hs.fiber_sat]

theorem verify_penalty (hF : F ≤ k.focusing w 1) : k.PenaltyLaws F w where
  bound h := by simpa using hk.obs_bound hw hF h
  near := hk.obs_near hw hF
  sat := obs_sat hk hw hF

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
