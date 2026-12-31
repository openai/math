module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Podium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Perch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintCovariance

/-!
# Credit: seed edit effects

Interface to the oscillator calculation with a finite list of leg inputs. A ticket
(two-wave or 24-wave) selects a transaction on one color of the annular palette.
This theorem is independent of geometric specifics of ADS (including how the
rays are aimed); instead we prescribe what a pose must look like. We localize the
energy charge (and where needed also the optical charge) precisely to a legacy
scene for that pose.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

section

open Lyre Head T.Glide Geo DSL

variable [Request] [Design] [Forecast] {m : Menu} [Zoom]

namespace Podium

variable {y : SkyYard m} {h : Hue m} (p : Podium y h)

def boost (z : K4) : Boost.Frame where
  α := unit y
  J := p.jac z

/-- Position of the scene in the oscillator gallery. -/
structure Pass : Prop where
  a : p.a = (y.skin.old h p.l).warp
  hinge (z) : p.s.hinge z = (y.b.wing h).hinge (p.a z)
  left (z) : p.s.left z = - y.skin.edge h
  right (z) : p.s.right z = y.skin.edge h
  taper (z) : p.s.taper z = ((y.kit.cut (p.hit z) : K) : KC)
  lower (z) : p.s.Γ z = ((y.skin.perch h).lower (p.a z)).map (algebraMap K KC)
  upper (z) : p.s.G z = ((y.skin.perch h).upper (p.a z)).map (algebraMap K KC)
  pol (z) : p.s.pol z = ((y.skin.perch h).frame (p.a z)).map (algebraMap K KC)
  amp (z) : p.s.amp z = (clipInv y.kit.tiny ((y.skin.perch h).quarter (p.a z)) : K)
  μ (z) : p.s.μ z = (((y.skin.perch h).volume (p.a z) : K) : KC)
  ν {z} : z ∈ p.s.D → p.s.ν z = p.s.μ z
  clip {z} : z ∈ p.s.D → clipInv y.kit.tiny (p.jac z).det = (p.jac z).det⁻¹
  jac_lifts : LiftsOn p.jac p.s.D
  hit_lifts : Lifts p.hit
  fits {z} : z ∈ p.s.D → Boost.Fits p.boost p.hit z

end Podium

namespace Booth

variable [Pen.Press] [E.Size]
variable (b : Booth m) {h : Hue m}

/-- Fit to the metric seen by the bare stove. -/
structure Seated (p : Podium b.y h) : Prop extends p.Room b.post, p.Pass where
  bg {z} : z ∈ p.s.D → p.s.bg z = (p.boost z).metric (b.nominal p.σ (p.hit z))
  vol {z} : z ∈ p.s.D → p.s.μ z = (p.boost z).volume (Raw.vol (b.nominal p.σ) (p.hit z))
  cosmo (z) : p.s.Λ = (p.boost z).cosmo b.oracle.Λ

variable (h) {n : ℕ}

/-- Analyzing the pure charge requires no actual perturbed background. -/
structure Receipt (g : Ticket m n) (J : SkyInk) (q : Invoice) : Prop
    extends b.Honors (g.seed b.y b.post h J) g.mark q where
  away (σ x) : NearZ x (b.y.patch h)ᶜ →
    q.1 σ x = 0 ∧ ∀ w, (x,w) ∈ b.Ω → q.2 σ (x,w) = 0
  poses (p : Podium b.y h) : b.Seated p → p.Dab J p.s →
    ∃ Y, p.Projected b.post g J Y ∧
      (∀ z ∈ p.s.D,
        (p.boost z).charge (q.1 p.σ (p.hit z)) =
        ((b.y.b.tau : KC) * p.s.n ^ 2) • (p.strip b.post g J Y).mean p.s z) ∧
      b.Viewed p g J Y q

end Booth

end

class Credit [Request] [Design] [Forecast] [Pen.Press] : Prop where
  receipt [Zoom] [E.Size] {m : Menu} (b : Booth m) (h : Hue m)
      {n : ℕ} (g : Ticket m n) (J : SkyInk) :
    b.Agency →
    g.Planted b.y b.post h J →
    (∀ i, b.Usable (g.seed b.y b.post h J i)) →
    ∃ q, b.Receipt h g J q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
