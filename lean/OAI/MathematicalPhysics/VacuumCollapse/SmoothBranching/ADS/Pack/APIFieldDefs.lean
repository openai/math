module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# Through fields in the separated packet formula

At through times q and q', we evaluate at q the angular field sourced
by a packet at q'. Always write τ = q − q'. Moments are angular densities
relative to **probability area**, in the energy and carrier conventions
of `Pack.Base`. See ADS, imech; qpack on separated interactions.

* `crossVal`: leading value for two rays passing through the center.
* `crossTime`, `crossImpact`: for expanding about the first ray.
* `crossAdj`: field of dipoles from the second ray.

We allow mixed matrix elements, so the fields are complex; we use the
through operators separately on real and imaginary parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Wave
open scoped ComplexConjugate

variable [Zoom] [Through]

/-- Leading field. -/
def crossVal (τ : K) (y y' : Rad) (n : KS2) : KC :=
  KC.mk
    (Through.total τ (fun x => (mρ y y' x).re) n)
    (Through.total τ (fun x => (mρ y y' x).im) n)

/-- Field for time moment. -/
def crossTime (τ : K) (y y' : Rad) (n : KS2) : KC :=
  KC.mk
    (Through.totalTime τ (fun x => (mρ y y' x).re) n)
    (Through.totalTime τ (fun x => (mρ y y' x).im) n)

/-- Field for impact parameter moment (closest position has the **negative**
displacement). -/
def crossImpact (τ : K) (y y' : Rad) (n : KS2) (i : Fin 3) : KC :=
  KC.mk
    (KS2.grad (Through.impact τ (fun x => (mρ y y' x).re)) n i)
    (KS2.grad (Through.impact τ (fun x => (mρ y y' x).im)) n i)

/-- Field of dipoles; `dipAdj` takes the *opposite* time argument. -/
def crossAdj (τ : K) (y y' : Rad) (n : KS2) : KC :=
  KC.mk
    (Through.dipAdj (-τ) (fun x => (mTime y y' x).re)
      (fun x i => (mImpact y y' x i).re) n)
    (Through.dipAdj (-τ) (fun x => (mTime y y' x).im)
      (fun x i => (mImpact y y' x i).im) n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
