module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveAltar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Rail

/-!
# Controls for current and flow

ADS `demit`, return-current calculation. To fit into simultaneous
steering we present **balances** with identity leading response on
the whole input space (no need to have already achieved other returns).

`Decoder` stages these rows: cast their launches (G primary pins,
E inside traces); for full launches extending them, score the balance
rows. This allows the other steering launches to use these pins.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Forecast] [Zoom]

structure Decoder (f : Gateway) where
  cast : WardRow f → Rail f
  score : WardRow f → Rail f → WardRow f

namespace Decoder

variable {f : Gateway} (D : Decoder f)

/-- The full launches extend the staged ones. -/
def Match (x : WardRow f) (a : Rail f) : Prop :=
  a.pin = (D.cast x).pin ∧ a.trace = (D.cast x).trace

/-- Balances ready for simultaneous iteration. -/
structure Valid : Prop where
  cast {x} : WardRow.Path f x → Rail.Ready (fun t => D.cast (x t))
  pin {x} : WardRow.Valid f x → Price 0 x → FlatPin f (D.cast x).pin
  score {x} {a : Rail f} :
    WardRow.Valid f x → Price 0 x → a.Funded → D.Match x a →
    WardRow.Valid f (D.score x a)
  identity {x} {a : Rail f} :
    WardRow.Valid f x → Price 0 x → a.Funded → D.Match x a →
    Price (f.c.ω * 1e-12) (D.score x a - x)
  arc {x a} : WardRow.Path f x → Rail.Ready a → (∀ t, D.Match (x t) (a t)) →
    Arc (fun t => D.score (x t) (a t))

end Decoder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward
