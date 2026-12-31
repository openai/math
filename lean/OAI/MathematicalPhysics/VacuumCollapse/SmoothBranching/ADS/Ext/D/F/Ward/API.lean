module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk

/-!
# Recovery from balances

ADS `demit`. The return-current calculation for emission provides a
`Decoder` (controls for balances). If the balances are solved, and the
screen and real-primary obstructions cleared, the imaginary-primary
obstructions are automatically cleared too. As throughout steering,
“solved” and “cleared” mean to high price; fixed targets are sufficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Forecast] [Zoom]

class Theory : Prop where
  decoder {b : Pict.House} {u : Fan.Ash b.active} {f : Gateway}
      {q : Glider.Book f} {w : Sweep b f} :
    w.Valid u q → ∃ D : Decoder f, D.Valid ∧ ∀ {x} {a : Rail f},
      WardRow.Valid f x → Price 0 x → a.Funded → D.Match x a →
      Price (100 * b.u) (D.score x a) →
      Price (42 * b.u) (fun j v => (w.tails a j v).re) →
      Price (42 * b.u) (w.knots a) →
      w.Earn a (42 * b.u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward
