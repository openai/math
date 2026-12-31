module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WardFoundationPost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Kiosk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road.WaveSpectra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Rail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules

/-!
# Integrated variation contract

ADS demit, imaginary returns: Ward identities in stationary glider rotations.
On a rotation, `Flow` essentially pairs the metric variation with the effective
Euler density, averaged over angles and station depth. On a compatible rotation,
`J` combines the corresponding integral of current with an incoming Komar
term. Its slow derivative offsets `Flow`, up to controlled errors.

Descriptions of the leading parts, and analytic dependence, allow use of these
identities throughout a successive approximation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Ultra
variable [Request] [Design] [Forecast] [Zoom] (f : Gateway)

/-- Rates of rotation, as a function of a single interpolating parameter.
The rates on E are determined by the rates on gliders. For a compatible rotation
there is also an axial rate, for the continuation into the incoming region. -/
structure Rate where
  part : Part
  rel : K → f.Glider → K
  shift : K → K

namespace Rate

def compat (g : f.Scroll f.Glider) : Rate f := ⟨none, g.rel, g.shift⟩

def dual (g : f.Scroll f.Connector) (h : HalfBelt) : Rate f := ⟨some h, g.rel, g.shift⟩

variable {f}

inductive Valid : Rate f → Prop where
  | compat (g : f.Scroll f.Glider) : g.Plays f.compat f.axial → g.Compatible → Valid (compat f g)
  | dual (g : f.Scroll f.Connector) (h) : g.Plays f.dual 0 → g.shift = 0 → Valid (dual f g h)

variable (r : Rate f)

def endpoint : f.Carrier → f.Target
 | .inl i => .inl i
 | .inr i => .inr (i, r.part.getD .wire)

/-- Local action on the packet alphabet. -/
def score (s : K) : Score f.register K where
  d := 0
  e i := (f.crew (f.port (r.endpoint i))).dot (r.rel s)
  g := r.rel s

end Rate

/-- The boundary term of variation of the *bare* action.
Here fields are in pocket coordinates and units. -/
def B (g v : Spot → KM) (i : Fin 4) (z : Spot) : KC :=
  let g' := fun u => g (z.1, z.2.1, u)
  let v' := fun u => v (z.1, z.2.1, u)
  EE.Spot.boundary (Raw.vol g') g' v' z.2.2 i

abbrev limitPrice := f.c.f * f.c.m.v 233
abbrev leadPrice := 0.4 * limitPrice f

structure Cool (g : K → K → K → K) : Prop where
  lifts : Lifts (fun z : K × K × K => g z.1 z.2.1 z.2.2)
  ctrl (s τ w) : Hol (fun x => g s x w) (disc 0 τ)
  slow (s τ w) : Hol (g s τ) (disc f.c.η w)
  period (s τ w) {v} : T.Glide.Turn v → g s τ (w + v) = g s τ w

/-- Data passed to the solver; indexed by rotation parameter and shooting controls. -/
structure Temperature where
  Flow : K → Wave.Rail f → K → K
  J : K → Wave.Rail f → K → K
  V : K → Wave.Rail f → Spot → KM

variable {f}

def sign : HalfBelt → K
  | .wire => 1
  | .gate => -1

/-- Spectral action through the station. Even for a half-rotation we give the
infinitesimal change on both sides (though only the intended half is used
for the Ward identity). -/
structure Velocity (r : Rate f) (s : K) (g v : Spot → KM) : Prop where
  symm {z} : depth z ∈ f.fore → (v z).IsSymm
  wide : T.Glide.Adapted (f.c.f * ADS.c 196) (cylinder f.fore) v
  hums {z} : depth z ∈ f.fore →
    f.road.Hums f.c.wall (f.c.place z.2.1 z.2.2) (v ∘ f.road.scroll z)
  sector {z ℓ} : depth z ∈ f.fore → f.pay.Allowed f.c.wall ℓ →
    f.road.chime (v ∘ f.road.scroll z) ℓ =
      (KC.I * (((r.score s).read ℓ : K) : KC)) • f.road.chime (g ∘ f.road.scroll z) ℓ
  aft {z} : depth z ∈ f.fore → ¬ Fuzzy (depth z) f.c.bedTop → Price (0.6 * limitPrice f) (v z)
  boundary (i) : LiftsOn (B g v i) (cylinder f.fore)

/-- `g R` are the metric and approximate residual; `earn` is availability of
residual control of a specified order; `p` is the packet price unit. -/
structure Verdict (r : Rate f) (p : ℝ) (g R v : Spot → KM) (Flow J : K → K)
    (earn : ℝ → Prop) : Prop where
  formula (w) : Price (43.6 * p)
    (Flow w - (f.area (f.shoal r.part) (f.deep r.part) (fun z => EE.pair (R z) (v z)) w).re)
  compatible : r.part = none → ∀ (t), earn t → t ≤ 42 * p → ∀ w,
    Price (min (43.1 * p) (t + (f.c.f * f.c.m.v 236) / 2)) (Flow w + f.tilt * difZ J w 1)
  current : r.part = none → ∃ k : K, ∀ w, Price (leadPrice f)
    (J w - k - (f.area (f.shoal none) (f.deep none) (B g v 0) w).re)
  jump {h} : r.part = some h → ∀ w, Price (leadPrice f)
    (Flow w - sign h * (f.mean (B g v 2) f.center w).re)

/-- The verdict holds along a family of controls. -/
structure Temperature.Law (T : Temperature f) (r : Rate f) (p : ℝ) (a : Wave.Rail.Path f)
    (g R : K → Spot → KM) (earn : ℝ → Prop) : Prop where
  cool_J : Cool f (fun s τ => T.J s (a τ))
  cool_Flow : Cool f (fun s τ => T.Flow s (a τ))
  velocity (s τ) : Velocity r s (g τ) (T.V s (a τ))
  verdict (s τ) : Verdict r p (g τ) (R τ) (T.V s (a τ))
    (T.Flow s (a τ)) (T.J s (a τ)) earn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
