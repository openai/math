module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Actor

/-!
# Licensing a slot stride

Criterion for one scalar piece of an oscillator move in E sectors.
Auxiliary deployments for solver closures, incl. idle brush regimes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Aurora Place
open scoped ArrayFast

section

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]

/-- Slot regime licensed for E strides and translation arguments. -/
structure Office.Licensed {b : Book} (o : Office b) : Prop where
  slap {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → o.Slap s τ
  season_mono {s : Show o.toJar} {τ τ' : Season} :
    s.Valid → τ.Valid → τ'.Valid → τ.Widens τ' → o.space s τ ≤ o.space s τ'
  role {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid →
    ∀ {y}, o.space s τ y → ∀ {r h}, Role s r h →
    (∀ d l, CartInt l → l.1 = 0 → h.run (seat y) d l = 0) →
    LiftsOn (Function.uncurry (h.run (seat y))) {p | CartInt p.2} →
    (∀ l, CartInt l → ∀ a X, PeriodicZ fun θ => h.run (seat y) (a, θ, X) l) →
    ∃ z, o.space s τ z ∧ ∀ d l, CartInt l → seat z d l = h.run (seat y) d l

end

/-- Era deployment of the license. -/
class LicenseTheory [Request] [Design] [Forecast] [Size] [Socket] [Charter] : Prop where
  licensed [Zoom] {i z o} : Office.Honest i z o → o.Licensed

namespace Office.Honest
export LicenseTheory (licensed)
end Office.Honest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
