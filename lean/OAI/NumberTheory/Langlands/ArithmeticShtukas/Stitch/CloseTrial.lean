module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Trial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Holiday
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.CrowdProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Cube

/-!
# Closing the Trial obligation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open LatticeModifications

theorem trialAPI [Probe.PricingAPI] : TrialAPI := by
  have := Sweep.dash_closed
  exact ⟨holiday Detect.Orbit.crowdLaw Detect.Orbit.crowdCube Replay.noEncore⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
