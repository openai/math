module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cell

/-!
# Fields on pencil cells

The reflecting proof (ADS gend). Here we package the leg palette over a
family of spacetimes (would-be active spacetime or its reference). The
cell coordinates can be spacetime or labels. `Strung` describes fields
on the cell suitable for linear-response calculations and also the base
geometry, for instance Hamiltonian functions and pencil charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]
variable [Shade]

/-- Cell fields for a family over the dial. -/
abbrev Cell (A : Type) := Dial → Lab.TField A

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- A family of leg fields. -/
structure Strand (σ : Bool) (f : Dial → Pulse.Rail A) : Prop where
  bound : ∃ p, ∀ z, Vol z → Pulse.Due (Pulse.lane Beacon.pilot.width) p (f z)
  glyph (z) (hz : Vol z) (p) (hp : DialTier p z) :
    Pulse.Glyph (Shade.plan p) Lens.tri Beacon.pilot.width (way σ) (f z)
  line (z) (hz : FullLine z) :
    ∀ q, Price 0 q → ∀ θ, ∀ χ ∈ Pulse.lane Beacon.pilot.width,
      ∀ n, Arc (fun t => f (z t) q θ χ n)
  twist (φ z z') (hz : Vol z) (hz' : Vol z') (h : Twist φ z z') :
    ∀ q, Price 0 q → ∀ θ, ∀ χ ∈ Pulse.lane Beacon.pilot.width,
      ∀ n, f z' q θ χ n = f z q (θ+φ) χ n

/-- Palette compatibility for a cell field. -/
def Strung (σ space : Bool) (f : Cell A) : Prop :=
  Strand σ (fun z => stow σ space z (f z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
