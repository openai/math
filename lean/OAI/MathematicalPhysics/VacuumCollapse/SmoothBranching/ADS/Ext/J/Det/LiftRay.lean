module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMARelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseBeam

/-!
# Lifting a test on the plane

See ADS jfabric ("Variation of the symbol at an event"), F E5
("generator"). Leading phase response and regular-branch formulas
for the ideal isolated leg. Also coarse Lipschitz and general bounds,
including at the smaller charges; used on bonds.

* `wave0`, `var0`: ideal wave and marked wave, in slope normalization.
* `Lift.gain`: move from slope normalization to a normalization of
  order one for regular WKB branches.
* `Lift.Split`: exact WKB decomposition on both branches.
* `Lift.ResponseLaw`: from a sufficiently silent test, one ray
  primitive governs the leading phase response on *all* such waves.
* `LiftTheory`: contract.

All formulas here use the **local plane**. To get formulas for
actual legs use also the local comparison and single-leg Ward
calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false
@[expose] public section

noncomputable section

open ZoomCalc

namespace Lift

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Regular branches -/

/-- Per-leg WKB scaling. -/
def gain (s : Stage) (r : Reed) : K :=
  K.sqrt (s.n * s.τ) / WF.Radial.factor r.level

/-- On both branches: carrier, contribution to leading amplitude. -/
def carrier (s : Stage) (r : Reed) (b : Bool) (X : K4) : KC :=
  KC.phase (s.n * Beam.full s.toPlane (asLeg s r) b X)

def chief (s : Stage) (r : Reed) (b : Bool) (X : K4) : KM :=
  let a := asLeg s r
  let z := Beam.screen s.toPlane X
  let v := Beam.V s.toPlane a b z
  Beam.scone s.toPlane a r.level z v • Beam.polarization s.toPlane a z v

/-- Total leading multiplier for marked phase response per n. -/
def turn (s : Stage) (r : Reed) (R : Response) (b : Bool) (X : K4) : KC :=
  let a := asLeg s r
  let z := Beam.screen s.toPlane X
  let v := Beam.V s.toPlane a b z
  a.q • (KC.I * R ((z 0,z 1), a.y, v))

/-- Exact WKB formula for a fixed leg. Amplitudes slow and leading
term specified. -/
def Split (s : Stage) (r : Reed) (fee : ℝ)
    (wave : MF) (lead : Bool → MF) : Prop :=
  let D := {X | Beam.Regular s.toPlane (asLeg s r) X}
  ∃ f : Bool → MF,
    (∀ b, LiftsOn (f b) D) ∧
    (∀ b X, X ∈ D →
      Hol (f b) (disc (s.ny 0.001) X) ∧
      Price fee (f b X) ∧
      Price (s.ny 0.85) (f b X - lead b X)) ∧
    ∀ X ∈ D, wave X = ∑ b, carrier s r b X • f b X

def PlainLaw (s : Stage) : Prop :=
  ∀ r : Reed, s.TestReed r → Tall s r →
    Split s r 0 (gain s r • wave0 s r) (chief s r)

/-- One ray primitive governs the regular branches. -/
def ResponseLaw (s : Stage) (k : K) (L : MF) : Prop :=
  ∃ R : Response, Ray s (tag s k).ell L R ∧
    ∀ r : Reed, s.TestReed r → Tall s r →
      Split s r (-(s.ny 0.00001))
        ((gain s r / s.n) • var0 s k L r)
        (fun b X => turn s r R b X • chief s r b X)

/-! ## Coarse bounds -/

abbrev toll (s : Stage) := s.ny (s.v 230.10)

structure Here (s : Stage) (r : Reed) : Prop where
  test : s.TestReed r
  pitch : Price 0 (r.B / r.q)
  level : Price 0 (r.level / r.q)

structure Sized (s : Stage) (l : Label) (f : MF) : Prop where
  profile : Profile l f
  light : Light f
  uniform : UniformZ (toll s) f
  short (X) : f X ≠ 0 → Price 0 (X 2)
  price : Price (-toll s) f

/-- Global bounds (also for small local legs). The difference bounds
are only on the unit range in Y,U,t. -/
structure Bounds (s : Stage) : Prop where
  wave {r} (hr : Here s r) :
    Sized s (s.baseNote r).lab (wave0 s r)
  var {k} (hk : OkTag s k) {L} (hL : Bud s (tag s k).ell L)
    {r} (hr : Here s r) :
    Sized s ((s.baseNote r).lab + mute (tag s k).ell) (var0 s k L r)
  wave_lip {r r'} (hr : Here s r) (hr' : Here s r')
    {p} (diff : Price p (r - r')) :
    Close (p - toll s) (wave0 s r - wave0 s r')
  var_lip {k} (hk : OkTag s k) {L L'}
    (hL : Bud s (tag s k).ell L) (hL' : Bud s (tag s k).ell L')
    {r r'} (hr : Here s r) (hr' : Here s r')
    {p} (change : Balm p (L - L')) (diff : Price p (r - r')) :
    Close (p - toll s) (var0 s k L r - var0 s k L' r')

end Lift

/-- Isolated ideal wave calculation. -/
class LiftTheory : Prop where
  plain [Request] [Design] [Forecast] [Zoom] {s : Stage} (hs : s.Valid) :
    Lift.PlainLaw s
  response [Request] [Design] [Forecast] [Zoom] {s : Stage} (hs : s.Valid)
    {k} (hk : OkTag s k) {L} (hL : Bud s (tag s k).ell L) (h : Silenced s k L) :
    Lift.ResponseLaw s k L
  bounds [Request] [Design] [Forecast] [Zoom] {s : Stage} (hs : s.Valid) :
    Lift.Bounds s

/-!
## A complementary contract on the plane

A second input for bonds: quantitative nondegeneracy of the
unmarked cubic coupling, on resonant legs.
-/

class BondScaleTheory : Prop where
  scale [Request] [Design] [Forecast] [Zoom] (s : Stage) : s.Valid →
    ∃ t : ℝ, 0 < t ∧ Bond.TrueScale s t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
