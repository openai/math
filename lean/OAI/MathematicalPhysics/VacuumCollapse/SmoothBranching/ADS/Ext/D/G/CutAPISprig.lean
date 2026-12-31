module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPILawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post

/-!
# Transition waves: marker warranty

Occupancy, planting, regularity and pure-TT clearance of positive markers.
See ADS `dann`, F.C2.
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
variable [Zoom] {ρ : Type} [Finite ρ]
variable (y : Yard m ρ)

/-- The carrier ink is smooth globally as regards mere lifting.
On occupied slots require deck independence, regularity along
weather flights, and some width in auxiliary parameters. -/
structure Dye (h : Hue m) (I : Ink ρ) : Prop where
  lifts : Lifts (fun z : (ρ → K) × Launch K × K => I z.1 z.2.1 z.2.2)
  duplicate (σ v) : |v| ≤ 2 → ∀ x ∈ y.patch h, ∀ a, y.Witness h x a →
    ∀ a', y.Witness h x a' → I σ a.1 v = I σ a'.1 v
  arc {z a} : y.Flight h z a → ∀ v, |v| ≤ 2 →
    Arc (fun t => I (z t).1 (a t).1 v)
  hol (σ v) : |v| ≤ 2 → ∀ x ∈ y.patch h, ∀ a, y.Witness h x a →
    Hol (fun s => I s a.1 v) (disc y.skin.cost σ)

structure Launches (P : Post m K) (e : Leaf m) (I : Ink ρ) : Prop where
  length : P.Length y.skin.f
  enjoys : y.skin.enjoys e.hue
  valid : e.Valid
  dye : y.Dye e.hue I
  fixed : y.fixed = none

variable [E.Size]

structure Quiet (f : Mode m K × (ρ → K) × K4 → KM) : Prop where
  zero (σ x) : Clock.mode f 0 (σ, x) = 0
  buzz (k) : CartInt k → ∀ σ, let u := fun x => Clock.mode f k (σ, x); y.kit.buzz k u = u
  idle (k) : CartInt k → ∀ σ x, NearZ x {p | y.kit.cut p = 1} →
    y.skin.Idle k (fun u => Clock.mode f k (σ, u)) x

structure Planted (P : Post m K) (e : Leaf m) (I : Ink ρ) : Prop where
  uniform : UniformZ y.skin.cost (y.seed P e I)
  symm (z) : (y.seed P e I z).IsSymm
  periodic : Clock.Periodic (y.seed P e I)
  support (θ σ x) : y.seed P e I (θ, σ, x) ≠ 0 → x ∈ y.patch e.hue
  lit (θ σ a) : y.b.Lit e.hue a →
    y.seed P e I (θ, σ, (y.b.chart e.hue).pos a) = y.pixel P e I θ σ a
  modes (k) : CartInt k → ∀ σ x, Clock.mode (y.seed P e I) k (σ, x) ≠ 0 →
    ∃ n : K, IntK n ∧ trim e.hue k = e.tone n
  grows (i j) : y.Grows (fun z => y.seed P e I z i j)
  quiet : y.Quiet (y.seed P e I)

end Yard

class Sprig [Request] [Design] [Forecast] [Flute] [E.Size] : Prop where
  planted [Zoom] {m : Menu} {ρ : Type} [Finite ρ] {y : Yard m ρ} : y.Proper →
    ∀ {P e I}, y.Launches P e I → y.Planted P e I

namespace Yard.Proper
alias planted := Sprig.planted
end Yard.Proper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
