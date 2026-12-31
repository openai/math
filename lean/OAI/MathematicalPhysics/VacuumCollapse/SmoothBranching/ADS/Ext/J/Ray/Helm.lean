module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour

/-!
# Outcomes of the normal form steps

We feed the Lens a tour, to obtain a stationary pilot first. For any incoming course
on the tour it then supplies an ambient envelope (incoming perturbed Hamiltonian,
in the oscillator coordinates) and a chart back and forth. For the downstream proof
we keep only the map from spatial to ambient variables. In this parametrization
a small scalar parameter `r` stands for energy discrepancy.

The Spin step takes an envelope and a marker-builder; it yields an ambient deformation
and an actual marker field which works for the endpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open OpticK T.Glide Rotor

set_option genSizeOf false
set_option genInjectivity false

section

variable [Zoom] [Request] [Design] [Forecast]

namespace Tour

variable (s : Tour)

/-! ### Lens -/

structure Chart where
  S : s.index → Polar → K
  go : s.index → Point × K → Orbit
  rate : s.index → Point × K → K

abbrev Depart (i : s.index) (x : Point × K) :=
  s.Old i 8 x.1 ∧ Price (s.fare 6) x.2

def quay : Set (s.index × Point × K) := {x | s.Depart x.1 x.2}

namespace Chart

variable {s} (c : s.Chart)

def pair (i : s.index) (x : Point × K) : Orbit := (x.1.1, (c.go i x).2)

def paper : Set (s.index × Polar) :=
  {y | ∃ x, s.Depart y.1 x ∧ y.2 ∈ disc (s.fare 7) (polar (c.pair y.1 x))}

def shift (v : X4) (z : Point) : Point := (z.1 + v, z.2)

def scalePt (a : K) (z : Point) : Point := (z.1, a • z.2)

structure Run (p : s.Pilot) (f : s.Field) (H : Graph) (i : s.index) (x : Point × K) : Prop where
  hol : Hol (c.go i) (disc (s.fare 7) x)
  price : Price (-s.fare 7) ((c.go i x).1 - x.1.1, (c.go i x).2)
  rate : Price (-s.fare 7) (c.rate i x) ∧ Low (s.fare 7) (c.rate i x)
  hol_rate : Hol (c.rate i) (disc (s.fare 7) x)
  new : p.New i 9 (c.go i x)
  near : s.Old i 4 x.1 → p.New i 5 (c.go i x)
  hard : p.New i 2 (c.go i x) → s.Old i 3 x.1
  lip : p.New i 6 (c.go i x) → s.Old i 7 x.1
  conic (a : K) : 0 < a → ExactPrice 0 a →
    c.go i (scalePt a x.1, a*x.2) = OpticK.scale a (c.go i x)
  shift (v : X4) : v 2 = 0 → Turn (v 3) → H (shift v x.1) = H x.1 →
    c.go i (shift v x.1,x.2) = ((c.go i x).1 + v, (c.go i x).2)
  dst : Shell.dst (mixed (c.S i)) (c.pair i x) = c.go i x
  spat : Shell.spat (dx (mixed (c.S i)) (c.pair i x)) = x.1.2
  time : (c.go i x).2 0 = x.2 - H x.1
  lands : p.R i (c.go i x) + f i (c.go i x) = c.rate i x * x.2

structure Valid (p : s.Pilot) (f : s.Field) (H : Graph) : Prop where
  lifts_S : LiftsOn (Function.uncurry c.S) c.paper
  price_S (i z) : (i,z) ∈ c.paper → Price (-s.fare 7) (c.S i z)
  periodic_S (i z) : (i,z) ∈ c.paper → ∀ u, Turn u →
    c.S i ((z.1.1,z.1.2+u),z.2) = c.S i z
  hol_S (i z) : (i,z) ∈ c.paper → Hol (c.S i) (disc (s.fare 7) z)

  lifts : LiftsOn (Function.uncurry c.go) s.quay
  lifts_rate : LiftsOn (Function.uncurry c.rate) s.quay
  run {i x} : s.Depart i x → c.Run p f H i x

end Chart

/-! ### Spin -/

/-- Rotor action restricted to the three spatial parameters. -/
def spatial (u : KV 3) (z : Orbit) := act (Fin.cons 0 u) z

/-- Rotation license. Unless the Hamiltonian is spatially constant on
the orbit, a specific marker must be present and the only spatial dependence
is through that marked angle. -/
def License (code : K × K → KV 3) (z : Orbit) (R : Orbit → K) : Prop :=
  (∀ u, R (spatial u z) = R z) ∨
  let x := address (action z)
  let w := code x
  CartInt w ∧ 0 < w 0 ∧ code (s.finish x w) = 0 ∧
    ∀ u, w ⬝ᵥ u = 0 → R (spatial u z) = R z

structure Motion where
  delta : K → s.Field
  G : s.Field
  code : s.Code

def band (p : s.Pilot) : Set (s.index × K × Orbit) :=
  {x | Price 0 x.2.1 ∧ p.New x.1 9 x.2.2}

namespace Motion

variable {s} (m : s.Motion) (p : s.Pilot) (f : s.Field)

def path (v : K) : s.Field := p.R + f + m.delta v

structure Valid (g : s.Gate) (t : Tempo) : Prop where
  step (v) : Price 0 v → s.Envelope p g t s.cap (s.budget 0.16) (m.delta v)
  gen : s.Envelope p g t s.cap (s.budget 0.16) m.G
  start : m.delta 0 = 0
  hol {i v z} : Price 0 v → p.New i 9 z →
    Hol (fun x => m.delta x.1 i x.2) (disc (s.fare 10) (v,z))
  lifts : LiftsOn (fun x => m.delta x.2.1 x.1 x.2.2) (s.band p)
  vanishes {i v z} : Price 0 v → p.New i 9 z → ¬ p.New i 6 z →
    m.delta v i z = 0 ∧ m.G i z = 0
  residual {i v z} : Price 0 v → p.New i 9 z →
    Price (s.fy (s.v 241.27)) (difZ (fun a => m.path p f a i z) v 1 -
      br (m.path p f v i) (m.G i) z)

  lifts_code : Lifts (Function.uncurry m.code)
  price_code (i x) : Price (-s.fare 10) (m.code i x)
  hol_code (i x) : Hol (m.code i) (disc (s.fare 10) x)
  support_code {i a} : p.Bowl i 5 a → m.code i (address a) ≠ 0 → p.Bowl i 2 a
  license {i z} : p.New i 5 z → Price (s.gy 400) (p.R i z) →
    ax z = 1 → s.License (m.code i) z (m.path p f 1 i)

end Motion

end Tour

end

class LensTheory : Prop where
  station [Zoom] [Request] [Design] [Forecast]
    (s : Tour) : s.Ready →
      ∃ p : s.Pilot, p.Valid ∧
        ∀ g, s.Closed g →
          ∀ t H, s.Course g t H →
            ∃ f c, s.Envelope p g t s.pages (s.budget 0.24) f ∧
              Tour.Chart.Valid c p f H

class SpinTheory : Prop where
  motion [Zoom] [Request] [Design] [Forecast]
    (s : Tour) : s.Ready →
      ∀ p : s.Pilot, p.Valid →
        ∀ g, s.Closed g →
          ∀ t : Tempo, t.Valid s.toParams → s.Marks p g t →
            ∀ f, s.Envelope p g t s.pages (s.budget 0.24) f →
              ∃ m : s.Motion, m.Valid p f g t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
