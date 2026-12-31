module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.ZebraLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance.ZebraProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grant

/-!
Closes horizontal law.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Estate

variable (b : Estate w)

theorem motionLaw [HasDonors g K] : b.MotionLaw := by
  have := motionKit
  exact b.via_zebra b.payrollLaw (fun _ perf => perf.zebra)

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
