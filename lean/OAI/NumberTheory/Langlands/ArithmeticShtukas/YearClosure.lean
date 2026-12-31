module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.YearPlay
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.AmpClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Fr.Valuation

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

attribute [local instance]
  haveTrajectory haveLocale ShellProof.shellAPI
  Compression.Closure.thermalAPI Compression.Closure.thermalNaturalAPI
  Fr.degreeAPI

public theorem yearLaws [GenericKit.{0}] [VelocityKit.{0}] : YearLaws := by
  constructor
  intro F _ _ S _ B _ T _ L K R P gear E t cert tuned
  apply Pit.play (@FieldSetup.rings _ _ _ S) cert tuned
  intro d hd _ y
  have h := tuned.valid d hd
  exact @And.left _ _ (Speaker.fidelity (d.outpost gear) d.scope y h.vocal h.choir)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
