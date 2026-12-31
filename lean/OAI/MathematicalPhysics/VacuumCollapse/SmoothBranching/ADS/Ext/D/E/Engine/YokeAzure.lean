module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Cartesian passage for the soft clock

Annular digit construction (ADS dann; cf. F.D). On the lit part of
the annulus we can carry one pulse harmonic across the pocket cover.
This includes its correction under spatial differentiation. The
Cartesian extension of the correction can have a very cheap width,
appropriate even to much colder tests than for the harmonic itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place

section
variable [Zoom]
structure Azure where
  z : K → KV 4 → KC
  r : KV 4 → KV 4

variable [Request] [Design] [Forecast]

structure Azure.Valid {b : Book} (u : Azure) (a : Atlas b) : Prop where
  wide {η} : IntK η → Price (-b.d) η → UniformZ (5*b.d) (u.z η)
  wideGrad : UniformZ (1000*b.w) u.r
  eq {η} : IntK η → ∀ p, b.Shutter p →
    u.z η (b.ann.pocketChart p) = KC.wave (η * a.lamp.χ p)
  diff {η} : IntK η → Price (-b.d) η → ∀ p, b.Shutter p →
    let x := b.ann.pocketChart p
    ∀ v, difZ (u.z η) x v =
      u.z η x * KC.I * ↑(2*K.pi*η*(u.r x ⬝ᵥ v))
  grad (p) : b.Shutter p → ∀ v,
    difZ a.lamp.χ p v = u.r (b.ann.pocketChart p) ⬝ᵥ difZ b.ann.pocketChart p v

end

class AzureTheory : Prop where
  extend [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b} :
    b.ann.Regular b.w → 0 < b.w → a.lamp.Clear b.ann b.w b.d →
    ∃ u : Azure, u.Valid a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
