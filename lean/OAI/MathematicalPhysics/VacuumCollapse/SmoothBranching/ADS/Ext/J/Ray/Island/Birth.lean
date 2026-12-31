module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Commissioning an island

We request a durable certificate for the spatial graph `H` (ADS, station islands).
This is the input interface. The output, a stamp valid under future zoom changes,
is via `Ray.Gift`.

At each station:

* Work only on the directions normalized to positive unit axial momentum.
  A footprint (mask) depends on pitch, circuit coordinate and spatial momentum.
* Where masked in: the graph there is obtained by a mixed generating transform,
  solving a nondegenerate implicit problem with Hamiltonian `R`
  in oscillator variables. Provide the solution as the seed.
* Provide resonance code on the space of (normalized) spatial actions.
  On any spatial torus orbit actually used, `R` varies at most along one
  coded direction; the code also certifies exit along a short segment.
  No coding near the transition collar (at the indicated solutions).

Other requirements: fields (locally) lifted, periodic, with controls on
size and analytic width. The station footprints have separation in pitch.
All hard uses sit solidly in some station.

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide Rotor

variable [Zoom]

abbrev SpotArg := (K × K) × KV 3

structure Station where
  mask : SpotArg → K
  seed : Point → X4
  S : Polar → K
  R : Orbit → K
  code : K × K → KV 3
  onSeed : Set Point
  onS : Set Polar
  onR : Set Orbit

namespace Station

variable (i : Station)

def test (x : Point) := i.mask ((x.1 2, x.1 3), x.2)

def Active (x : Point) := x.2 0 = 1 ∧ i.test x ≠ 0

def Hot (x : Point) :=
  0 < x.2 0 ∧ i.test (Plate.zoom (x.2 0)⁻¹ x) = 1

def spatial (u : KV 3) (z : Orbit) := act (Fin.cons 0 u) z

def address (a : Actions) := (a 2 / a 1, a 3 / a 1)

def finish (η : K) (x : K × K) (w : KV 3) :=
  ((x.1 + η * (w 1 / w 0)) / (1 + η), (x.2 + η * (w 2 / w 0)) / (1 + η))

def License (η : K) (z : Orbit) :=
  (∀ u, i.R (spatial u z) = i.R z) ∨
  let x := address (action z)
  let w := i.code x
  CartInt w ∧ 0 < w 0 ∧ i.code (finish η x w) = 0 ∧
    ∀ u, w ⬝ᵥ u = 0 → i.R (spatial u z) = i.R z

def source (x : Point) : Orbit := (x.1, i.seed x)

def destination (x : Point) := Shell.dst (mixed i.S) (i.source x)

/-- The mixed equation at the seed (momentum unknown `P`). -/
def equation (x : Point) (P : X4) := Shell.test (mixed i.S) i.R x.1 P

structure Solves (b : ℝ) (H : Graph) (x : Point) : Prop where
  price : Price (-b) (x.1 2, x.2)
  seed : x ∈ i.onSeed
  paper : polar (i.source x) ∈ i.onS
  lands : i.destination x ∈ i.onR
  axial : i.seed x 1 = 1
  energy : i.seed x 0 = -H x
  equation : i.equation x (i.seed x) = (0, x.2)
  inverse (y) : Price 0 y → ∃ v, Price (-b) v ∧ difZ (i.equation x) (i.seed x) v = y
  fence : i.test x ≠ 1 → i.code (address (action (i.destination x))) = 0

structure Bounds {X Y : Type} [Sub X] [Prices X] [Prices Y] [Arcs X] [Arcs Y]
    (b : ℝ) (f : X → Y) (U : Set X) : Prop where
  wide (x) : x ∈ U → disc b x ⊆ U
  hol (x) : x ∈ U → Hol f (disc b x)
  price (x) : x ∈ U → Price (-b) (f x)

structure Valid (b : ℝ) (η : K) (t : Tempo) (H : Graph) : Prop where
  mask : Bounds b i.mask Set.univ
  seed : Bounds b i.seed i.onSeed
  S : Bounds b i.S i.onS
  R : Bounds b i.R i.onR
  code : Bounds b i.code Set.univ
  period_mask (x : SpotArg) (u) : Turn u →
    i.mask ((x.1.1, x.1.2+u), x.2) = i.mask x
  period_seed {x} : x ∈ i.onSeed → ∀ v, t.Deck v →
    (x.1+v, x.2) ∈ i.onSeed ∧ i.seed (x.1+v, x.2) = i.seed x
  period_S {x} : x ∈ i.onS → ∀ u, Turn u →
    ((x.1.1, x.1.2+u), x.2) ∈ i.onS ∧ i.S ((x.1.1, x.1.2+u), x.2) = i.S x
  period_R {x} : x ∈ i.onR → ∀ v, t.Deck v →
    (x.1+v, x.2) ∈ i.onR ∧ i.R (x.1+v, x.2) = i.R x
  orbit {x} : x ∈ i.onR → ∀ u, spatial u x ∈ i.onR
  conic {x} : x ∈ i.onR → ∀ a, 0 < a → ExactPrice 0 a →
    i.R (OpticK.scale a x) = a * i.R x
  license {x} : x ∈ i.onR → ax x = 1 → i.License η x
  solves {x} : i.Active x → i.Solves b H x

end Station

structure Joint (I : Tablet) (f : I → Station) : Prop where
  mask : Lifts (fun x : I × SpotArg => (f x.1).mask x.2)
  seed : LiftsOn (fun x : I × Point => (f x.1).seed x.2) {x | x.2 ∈ (f x.1).onSeed}
  S : LiftsOn (fun x : I × Polar => (f x.1).S x.2) {x | x.2 ∈ (f x.1).onS}
  R : LiftsOn (fun x : I × Orbit => (f x.1).R x.2) {x | x.2 ∈ (f x.1).onR}
  code : Lifts (fun x : I × (K × K) => (f x.1).code x.2)

structure Ready [Request] [Design] [Forecast] (s : Scene) (t : Tempo) (H : Graph)
    (b : ℝ) (η : K) (I : Tablet) (f : I → Station) : Prop where
  cost : 0 < b
  margin : 10^30 * b < s.bill
  center_pos : 0 < s.center
  center_price : Price (-b) s.center
  center_low : Low b s.center
  freq_pos : 0 < t.freq
  freq_price : Price (-b) t.freq
  m_pos : 0 < t.m
  m_price : Price (-b) t.m
  m_int : IntK t.m
  conic : Plate.Conic H
  short : 0 < η ∧ η < 1/10000000
  joint : Joint I f
  valid (i) : (f i).Valid b η t H
  location (i x) : (f i).Active x →
    |s.ann.x (x.1 2) - s.center| ≤ 0.001 * s.center
  spaced (i j x y) : i ≠ j → (f i).Active x → (f j).Active y → Low b (x.1 2 - y.1 2)
  cover (x) : s.On x → x.2 ≠ 0 → Hard H x → ∃ i, (f i).Hot x

end

open ZoomCalc

class BirthTheory [Rule] : Prop where
  gift [Zoom] [Request] [Design] [Forecast]
    (s : Scene) (t : Tempo) (H : Graph) (b : ℝ) (η : K) (I : Tablet) (f : I → Station) :
    Ready s t H b η I f → Gift s t H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island
