module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Recipe

/-!
# Sweeps of a leg

Reflecting proof, ADS Chapter G. We work on one leg with localization,
depending also on the monophonic recipe and amplitude dial, in order
to calculate a prepayment force.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open Catalyst (Recipe Boll)
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

/-- Family through one leg, usable in either coordinate system. -/
abbrev Band (A : Type) := Dial → Recipe → Phase → KV 4 → A

variable {A : Type}

def Cost (σ space : Bool) (p : ℝ) [Prices A] (f : Band A) : Prop :=
  ∀ ξ, Vol ξ → ∀ R ∈ Boll, ∀ θ x, (θ,x) ∈ rect σ space ξ → Price p (f ξ R θ x)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Family through one leg, respecting widths, localization
along the leg, and dial variations. -/
structure Sew (σ space : Bool) (f : Band A) : Prop where
  bound : ∃ p, Cost σ space p f
  lifts {ξ} (hξ : Vol ξ) (i : Cart.Index A) :
    LiftsOn (fun w => Cart.coord (f ξ w.1 w.2.1 w.2.2) i) (Boll ×ˢ rect σ space ξ)
  hol {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {θ x} (hx : (θ,x) ∈ rect σ space ξ) :
    Hol (fun S => f ξ S θ x) (disc 0 R)
  strung {R} (hR : R ∈ Boll) : Strung σ space (fun ξ => f ξ R)

/-- With price. -/
structure Stitch (σ space : Bool) (p : ℝ) (f : Band A) : Prop extends Sew σ space f where
  cost : Cost σ space p f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
