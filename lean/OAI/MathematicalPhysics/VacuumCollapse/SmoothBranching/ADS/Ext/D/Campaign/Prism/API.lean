module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lattice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame

/-!
# Timelike aiming across the optical cut

At the second join we interpolate graphs in two coordinate systems,
incurring a tiny, angularly smooth discrepancy in the aperture. Replace
this discrepancy by a quadratic correction + another canonical change;
feed the former to the final correction by pencils.

Following F, C4 ("Cutting the optical changes…"), B1 timelike aiming.
The shell comparison is implemented as a homotopy of spatial energies,
so as to be consumed by `Plate.CarryTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

namespace Prism

variable [Request] [Design] [Forecast]

abbrev w (y : Year) : ℝ := y.x * c 166
abbrev pay (y : Year) : ℝ := y.f * y.menu.v 210
abbrev start (y : Year) : ℝ := y.f * y.menu.v 233.999
abbrev fee (y : Year) : ℝ := start y / 10
abbrev finish (y : Year) : ℝ := y.f * y.menu.v 240.5
abbrev width (y : Year) : ℝ := y.x * c 199

variable [Zoom]

abbrev A := Rotate.Iso.az
abbrev X (t ζ : K) := (A t ζ).pos
abbrev M (ζ : K) := (A 0 ζ).m

def jac (ψ : K4 → K4) (x : K4) : Rotate.RM :=
  Matrix.of fun i j => difZ ψ x (Pi.single j 1) i

def symbol (L : K4 → Rotate.RM) : Plate.FullFn K :=
  fun z => z.2 ⬝ᵥ (L z.1 *ᵥ z.2)

def Deck (group : Credit.Lattice) (g : K → K4 → Rotate.RM) : Prop :=
  ∀ ⦃v v' t ζ⦄, group.Jump v v' t ζ → ∀ x, g v' (X t ζ x) = M ζ * g v x * (M ζ)ᵀ

structure Stage where
  y : Year
  group : Credit.Lattice
  g : K → K4 → Rotate.RM
  P : K → Plate.FullFn K
  target : Plate.Family K
  area : ℝ → Set K4
  ψ : K4 → K4

namespace Stage

variable (s : Stage)

/-- Reserve of spacetime support. -/
structure Bump (r r' : ℝ) (η : K4 → K) : Prop where
  uniform : UniformZ (w s.y) η
  price (x) : Price (-w s.y) (η x)
  off {x} : x ∉ s.area r' → η x = 0
  one {x} : x ∈ s.area r → η x = 1
  deck {v v' t ζ} : s.group.Jump v v' t ζ → ∀ x, η (X t ζ x) = η x

structure Ready : Prop where
  group : s.group.Good (w s.y)
  film : Prize.Film (w s.y) (pay s.y) s.g s.P
  dilate (v c x p) : High 0 (c - 1) → ExactPrice 0 p →
    s.P v (x, c • p) = c^2 * s.P v (x, p)
  joint : Plate.Joint (w s.y) s.target
  residual (v) : Plate.Paid (start s.y) (s.target v - Prize.read (s.g v) (s.P v))
  off {v z} : z ∈ Plate.band → z.1 ∉ s.area 0 →
    s.target v z = Prize.read (s.g v) (s.P v) z
  deck_g : Deck s.group s.g
  deck_P {v v' t ζ} : s.group.Jump v v' t ζ →
    ∀ x p, ExactPrice 0 p → s.P v' (X t ζ x, M ζ *ᵥ p) = s.P v (x, p)
  deck_target {v v' t ζ} : s.group.Jump v v' t ζ →
    Plate.Like t ζ (s.target v) (s.target v')
  area_mono : MonotoneOn s.area (Set.Icc 0 1)
  area_disc {r x} : r ∈ Set.Icc 0 1 → x ∈ s.area r → disc (w s.y) x ⊆ s.area r
  bump {r r'} : 0 ≤ r → r < r' → r' ≤ 1 → ∃ η, s.Bump r r' η
  map : UniformZ (w s.y) s.ψ
  jacobian (x) : Price (-w s.y) (jac s.ψ x)
  det {x} : x ∈ s.area 1 → (jac s.ψ x).det ≠ 0
  jacobian_inv {x} : x ∈ s.area 1 → Price (-w s.y) (jac s.ψ x)⁻¹
  deck_map {v v' t ζ} : s.group.Jump v v' t ζ →
    ∀ x, s.ψ (X t ζ x) = s.ψ x + Pi.single 0 t

structure Claim (L : K → K4 → Rotate.RM) (E G : K → Plate.Family K) : Prop where
  symm (v x) : (L v x).IsSymm
  deck_L : Deck s.group L
  uniform : UniformZ (width s.y) (Function.uncurry L)
  price (v x) : Price (fee s.y) (L v x)
  off_L {v x} : x ∉ s.area 1 → L v x = 0
  energy : Plate.Streams (width s.y) 0 E
  generator : Plate.Streams (width s.y) (fee s.y) G
  off_G {v h z} : Price 0 h → z ∈ Plate.slit → z.1 ∉ s.area 1 → G v h z = 0
  deck_G {v v' t ζ h} : s.group.Jump v v' t ζ → Price 0 h →
    Plate.Like t ζ (G v h) (G v' h)
  error (v h z) : Price 0 h → z ∈ Plate.sphere →
    Price (finish s.y) (Plate.error (E v) (G v) h z)
  final (v z) : z ∈ Plate.sphere → Price (finish s.y) (E v 1 z - s.target v z)
  initial (v z) : z ∈ Plate.sphere →
    E v 0 z = Prize.read (s.g v) (s.P v + symbol (L v)) z

end Stage
end Prism

class Prism : Prop where
  solve [Zoom] [Request] [Design] [Forecast] {s : Prism.Stage} (h : s.Ready) :
    ∃ L E G, s.Claim L E G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
