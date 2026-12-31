module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-! Regularity transports exactly under right translation.
No transfer API is needed for this. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [Ambient R] [T2Space G] [SecondCountableTopology G]
variable [HaveTapeRank] [HaveTapeSource] [KernelAPI]

lemma Phase.regular_right (h : l.Phase m) (f : Profile G) (z : TimeGroup G) :
    l.Regular (f.right z) ↔ l.Regular f := by
  obtain ⟨w,q⟩ := exists_gt (max f.mass (f.right z).mass)
  obtain ⟨hw,hw'⟩ := max_lt_iff.mp q
  rw [← h.interpolates.height_ne_top_iff h.label h.tape hw,
    ← h.interpolates.height_ne_top_iff h.label h.tape hw',
    h.source_good.regular.height_right, Ne, ENNReal.mul_eq_top]
  simp [(TimeGroup.scale_pos z).not_ge]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
