module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLeading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide

/-!
# Comparing actual and leading equations

Reflecting proof; see ADS, station equations (`imech`;`isynth`).
`HullBridge` interface:

* Comparison with angular compensation; this need not assume slow
  profiles, and allows a change in rotation rate. Uses the unweighted
  near-reference bounds.
* Comparison `Sh.act` with `Sh.model` on the wallet ball (so, also with
  the slowness and inclination weights).
* Zoom further, to detect the effect of screening. To first order in
  the screen scale, this effect is proportional to the pilot mass.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [Loft] [Vapor]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]

class HullBridge : Prop where
  divide {v : Boat} {tray ext r p} :
    v.Deck tray ext r → v.Ridge → Credible p →
    v.Divide (helm p) tray ext r

  raw {ext r x p ω g} :
    Sh.Safe ext r x → Credible p → Price 0 ω → EvenZ r g → Price (0.9*Ar) g →
    Price (0.01*Ar) ((x.sloop ω).divG (helm p) x.lam + x.addCol g -
      (fun i => (x.calm.bud (ω * Loft.beta i) i).G))

  fits_addCol {ext r x g} :
    Sh.Safe ext r x → EvenZ r g → Price (0.9*Ar) g →
    Bank.Fits Loft.tray ext r (x.addCol g)

  price_addCol {ext r x g} :
    Sh.Safe ext r x → EvenZ r g → Price (0.9*Ar) g →
    Price (-(c 113 : ℝ)) (x.addCol g)

  arc_addCol {ext r} {x : K → Sh} {g : K → KS2 → K} :
    (∀ t ∈ delta, Sh.Safe ext r (x t)) →
    (∀ t ∈ delta, EvenZ r (g t)) →
    (∀ t ∈ delta, Price (0.9*Ar) (g t)) →
    Arc x → Arc g →
    Arc (fun t => (x t).addCol (g t))

  addCol_zero {x : Sh} {g} : x.U g = 0 → x.U' g = 0 → x.addCol g = 0

  hol {r p} : r ∈ acres → Credible p →
    Hol (Sh.act p) ((Sh.wallet r).ball hullSize Loft.o)

  error {r p x} : r ∈ acres → Credible p →
    Sh.wallet r hullSize (x - Loft.o) →
    RResid.wallet r (0.002 * Jj) (Sh.act p x - x.model)

  screen {r p x} : r ∈ acres → Credible p →
    Sh.wallet r hullSize (x - Loft.o) →
    RResid.wallet r (life - c 132 * lumen) (Sh.act p x - Sh.act none x)

  screen_sub {r x} {q q' : Pilot} : r ∈ acres → q.Worthy → q'.Worthy →
    Sh.wallet r hullSize (x - Loft.o) →
    RResid.wallet r (2*life - c 132 * lumen)
      (Sh.act (some q) x - Sh.act none x -
        (q.mass / q'.mass) • (Sh.act (some q') x - Sh.act none x))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
