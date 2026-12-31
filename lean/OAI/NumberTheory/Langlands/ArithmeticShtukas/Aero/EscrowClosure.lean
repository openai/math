module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wages
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Endowment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionEndClosure

/-!
# Issuing estate escrow

Via the Motion and MotionKit closures.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

theorem estateEscrow [HasDonors g K] (s : Street g K L) :
    EstateEscrow s := by
  let := motionKit
  exact endowment (fun e => e.motionLaw.toPayrollLaw)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
