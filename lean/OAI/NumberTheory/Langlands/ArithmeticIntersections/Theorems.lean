module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.KernelPhase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI.Jets
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Translation and sections theorem (Paper 1)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

attribute [local instance]
  KernelAPI.proved OptimizationAPI.proved FiniteTestAPI.proved FocusSlopeAPI.proved
  SuccessiveAPI.proved JetDegreeAPI.proved Arith.DeviationAPI.proof

theorem KernelSource.Good.results {k : KernelSource R G} (hk : k.Good s m) :
    k.Results s m := by
  exact hk.results_of

namespace Tape.Label

attribute [local instance]
  HaveTapeSource.proved TapeMap.CoreMapAPI.proved TapeMap.PhaseAPI.proved

variable {L : ℝ} {t : Tape P L}

theorem Phase.kernelTheorem {l : t.Label G} {d : PrimeMotion P G}
    (h : l.Phase d) : l.KernelTheorem d := by
  exact h.kernelTheorem_of

theorem scalarKernel [Subsingleton G] (h : t.Valid) :
    (t.trivialLabel G).KernelTheorem (PrimeMotion.trivial P G t.uses) := by
  let := PNT.primeTheorem
  exact scalarKernel_of h

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
