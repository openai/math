module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlowDefs

/-!
# Flow operations
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open Ray (Phase freq)

variable {d : ℕ} {ι : Type}

/-- Instantaneous log frequency rate for a Hamiltonian. -/
def freqRate (p : Phase d → ℝ) (z : Phase d) : ℝ :=
  (z.2 ⬝ᵥ (Ray.hamil p z).2) / freq z ^ 2

/-- Shift the reference Sobolev level. -/
def Flow.shift [DecidableEq ι] (F : Flow d ι) (r : ℝ) : Flow d ι where
  p := F.p
  b t z := F.b t z + (r * freqRate (F.p t) z) • (1 : EndMat ι)

/-- Dual flow. -/
def Flow.dual (F : Flow d ι) : Flow d ι where
  p := F.p
  b t z := - star (F.b t z)

/-- Flow for the qualitative HF propagation of a wave equation. -/
def flow [DecidableEq ι] (L : LinearEq ι) (e : Bool) : Flow 3 ι where
  p := Wave.ham L.prin e
  b t z := (bmat L e t z).map Complex.ofReal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
