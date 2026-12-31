module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot.SlotProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-!
# Assemble Pad input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac


open Jet

theorem padAPI [PNT.PrimeTheorem] [KernelAPI] [SpecializationAPI] [SetupAPI] : PadAPI where
  pad {R} _ {P} {L} {A} h := by
    have phase := h.valid.trivial_phase Unit
    rw [h.uses] at phase
    have setup : Setup (tag A) (test P) := phase.jetSetup
    have spec := setup.specializationLaws h.full
    exact ⟨h,setup,spec,Slot.theorem_slot spec h.valid setup.label,setup.good.sectionLaws⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
