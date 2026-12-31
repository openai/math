module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.Show

/-!
# Transfer of sideband stability

This interface asserts the spool certificate in zoom variables for the wave
pump assembled at the cleared station. It includes detectability in terms
of limiting optical signals. See ADS hstable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section

noncomputable section

open WGeo WStable ZoomCalc

variable [Request] [Design] [Book] [Block] [Loom] [OptNorm]

/-- Pump, past time orientation. Uses the breath rate from the primary cell.
Note the distinction between detuning parameters and actual speeds. -/
def Boat.staff (v : Boat) : Staff where
  α := K.sqrt (mon (s 600) / (2 * K.real qOpt))
  d0 := v.speed.d0
  «ω» := v.speed.Ω
  wave t := v.wave ((-t) • ((mon (s 600) / K.pi) • v.speed).ν)
  σ := K.real book.factor * K.real WGeo.target * mon (s 600) / (K.pi * v.grid.u 0)

variable [Loft] [Vapor] [Cleared]

def Cleared.staff : Staff := Cleared.x.boat.staff

namespace WStable

class TransferTheory [SecNorm] : Prop where
  hilbert : Cleared.staff.Hilbert
  score : ∃ n ≤ 100 * book.n, ∃ s : Score n,
    s.Good Cleared.staff ∧ Detect.Shows (s.hit Cleared.staff) s.A

end WStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
