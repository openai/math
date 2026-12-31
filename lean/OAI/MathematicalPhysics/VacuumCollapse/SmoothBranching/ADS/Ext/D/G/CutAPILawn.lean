module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutAPISlice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutAPIDay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHull

/-!
# Transition waves: raw calculus

Using poses with specified motion economics (Day); the choice of
poses can vary by regime. See also ADS `dann` and F.C2.
`Proper`: overall setup. `Lawn`: laws on `Grows`, and some further
motion and width tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

namespace Yard
variable [Zoom] {ρ : Type} [Finite ρ] (y : Yard m ρ)

/-- Yard correctness conditions.
The `wind` estimates charge regularity only in the auxiliary parameter.
We use `Proper` in several regimes, e.g., with all hues enjoyed or
with only band zero active. -/
structure Proper [Flute] : Prop where
  setting : ∃ p : Concert m, p.Ready ∧ y.b = p.roll ∧
    y.skin.f = p.f ∧ y.skin.Setting p.A p.d
  limit_pos : 0 < y.limit
  limit : y.limit ≤ y.b.limit
  growing : 1 ≺ₖ y.limit
  mask : y.mask ∈ Set.Icc 257 512
  gleam : y.gleam ≤ 0.8
  day : y.Day
  wind : UniformZ y.skin.cost y.wind
  variation (σ τ) : τ ∈ disc y.skin.cost σ →
    Price (y.skin.f * (db m * c 11.8)) (y.wind τ - y.wind σ)
  arc_wind {z} : z ∈ y.poses → Arc (fun t => y.wind (z t).1)
  arc_cut {z} : z ∈ y.poses → ∀ h, (z 0).2 ∈ y.patch h →
    Arc (fun t => y.kit.cut (z t).2)

variable [E.Size]

/-- The gears without wind. -/
def calm (b : Roll m K) (h : Hue m) (a : Coord K) : Mode m K :=
  embed h fun
    | .mask => b.mask h a.1
    | .knot p i => if i.castSucc ∈ vertexSet p then
        b.vertex h p i.castSucc 1 0 a / (2 * K.pi) else 0
    | .tick p i => if i.castSucc ∈ vertexSet p then
        b.vertex h p i.castSucc 0 1 a / (2 * K.pi) else 0

/-- A clock multiplication law, with the multiplier constant over a
mask frequency when its hard digit is nonzero. -/
structure From (g f : Surface m ρ) : Prop where
  modes (j) : CartInt j → ∃ c : KC, Clock.mode g j = c • Clock.mode f j
  mask (h j) : CartInt j → (score j).hard h ≠ 0 →
    ∃ c : KC, ∀ k, CartInt k → trim h k = trim h j →
      Clock.mode g k = c • Clock.mode f k

structure Law : Prop where
  lifts_gear (h) : Lifts (fun z : (ρ → K) × Coord K => y.gear h z.1 z.2)
  dot (h σ a) (k : Mode m K) :
    k ⬝ᵥ y.gear h σ a =
      (score k).mask h * y.psi h σ a.1 +
      y.b.line h (y.packet h σ a) ((score k).hard h) / (2 * K.pi)
  music (h σ a t) (k : Mode m K) :
    k ⬝ᵥ (y.gear h σ (a.1, t) - y.gear h σ a) =
      (y.b.music h ((score k).hard h) (a.1, t) -
        y.b.music h ((score k).hard h) a) / (2 * K.pi)
  hol_gear (h σ a) : y.b.Lit h a → HolAt (y.gear h σ) a
  dif_gear (h σ a) : y.b.Lit h a →
    difZ (y.gear h σ) a = difZ (calm y.b h) a
  outfit {z} : z ∈ y.poses → ∃ q, y.Outfit z q
  stationary (f : (ρ → K) × K4 → KC) (lift : Lifts f) :
    y.Grows (fun z => f z.2) ↔ ∀ z ∈ y.poses, Arc (fun t => f (z t))
  stable : Hull.Stable (fun f : Unit → Surface m ρ => y.Grows (f ()))
  mul {f g} : y.Grows f → y.Grows g → y.Grows (f * g)
  star {f} : y.Grows f → y.Grows (fun z => star (f z))
  from_modes {f g} : y.Grows f → Lifts g → Clock.Periodic g → From g f → y.Grows g
  dif {f} : y.Grows f → ∀ w, UniformZ w f →
    ∀ u : K4, y.Grows (fun z => difZ f z (0, 0, u))
  range {f} : y.Grows f → ∀ k, CartInt k → k ≠ 0 →
    ∀ σ x, Clock.mode f k (σ, x) ≠ 0 →
      y.skin.plan.Has k ∧ x ∈ y.skin.plan.face k
  width {f} : y.Grows f → ∀ k, y.skin.plan.Has k →
    ∀ σ x, x ∈ y.skin.plan.face k →
      Hol (fun u => Star.star (y.b.additive (score k) u * y.b.tone (score k) false u) *
        Clock.mode f k (σ, u)) (disc y.route x)
  width_song {f} : y.Grows f → ∀ k, y.skin.plan.Has k →
    ∀ σ x, x ∈ y.skin.plan.face k →
      Hol (fun u => Star.star (y.b.tone (score k) true u * y.b.tone (score k) false u) *
        Clock.mode f k (σ, u)) (disc y.route x)

end Yard

/-- Raw calculus API. -/
class Lawn [Request] [Design] [Forecast] [Flute] [E.Size] : Prop where
  law [Zoom] {m : Menu} {ρ : Type} [Finite ρ] {y : Yard m ρ} :
    y.Proper → y.Law

namespace Yard.Proper
alias law := Lawn.law
end Yard.Proper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
