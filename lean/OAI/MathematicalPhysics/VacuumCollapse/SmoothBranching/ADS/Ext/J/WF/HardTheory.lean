module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian

/-!
# Hard band and radial waves

Two contracts in wavefront analysis at the glider station.

* `HardTheory`: the hard solver in centered bands, including at the
  smaller charges; and angular suppression for the direct quadratic
  response.
* `HermiteTheory`: WKB representation of the scalar radial wave of
  one carrier, in both the position and turn regimes.

See ADS jbelt ("bands"), janchor (angular regularity), and F E2/E3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-! ## The hard solver -/

section

variable [Zoom] [Request] [Design] [Forecast]

/-- Hard-band inversion. Works both in actual pilot metrics and
in the ideal plane metric. We write a retained slot in slot-plus-voice
notation as this applies also at the frequency root and under sliding.

Zones, losses and gaps are as in `Stage`. -/
structure HardLaws (s : Stage) (t : Keyboard) : Prop where
  vacant {l : Label} (aud : s.Audible l) {g : ℝ} (lo : 0 ≤ g)
    (hi : g ≤ s.fy 0.1) (gap : s.Gap l g) :
    t.G.Pass l 0 (s.hard l) (g + s.overhead)
  pinned {l : Label} {i : Voice} (voice : i.Valid l)
    (tuned : s.Tuned (l.note i)) :
    t.G.Pass l (t.pin (l.note i)) (s.hard l) s.pinLoss
  pin_ne {n : Note} (tuned : s.Tuned n) : t.pin n ≠ 0

end

section

variable [Zoom]

/-- Periodic on the circuit. -/
def CircuitPeriodic {A : Type} (f : K → A) : Prop :=
  ∀ s k, IntK k → f (s + k * (2 * K.pi)) = f s

/-- Angular leakage cancellation condition on a test.
Its components, even along a narrow-angular-band graph in the core,
do not pair with narrow angular data. -/
def Annihilates (H : MF) (r w : ℝ) : Prop :=
  ∀ (f : K → K) (u : K → KC), CircuitPeriodic f → UniformZ w f →
    Price (-r) f → CircuitPeriodic u → UniformZ w u →
    ∀ i j,
      (∫ᶻ t,
        let s := 2 * K.pi * t
        u s * H (section4 (f s) s) i j
        ∂unitZ) = 0

end

class HardTheory : Prop where
  actual [Zoom] [Request] [Design] [Forecast] {s : Stage}
    (hs : s.Valid) {G : Rest} (hg : s.Timber G) :
    HardLaws s (s.keys G)
  ideal [Zoom] [Request] [Design] [Forecast] {s : Stage}
    (hs : s.Valid) (G : Rest) :
    HardLaws s (s.keys G).ideal
  direct_zero [Zoom] [Request] [Design] [Forecast] {s : Stage}
    (hs : s.Valid) {G : Rest} (hg : s.Timber G)
    {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ s.fy s.b')
    (plane : s.toPlane.Valid w) (width : UniformZ w G.g)
    {H : MF} (reg : Reg H) (still : Still H) (ann : Annihilates H s.pitchR w)
    {n : Note} (tuned : s.Tuned n) :
    (s.keys G).direct H n = 0

/-! ## The radial wave -/

namespace Radial

variable [Zoom]

/-- Classical squared momentum gap in oscillator coordinates with
the charge factor removed. -/
def energy (q h x : K) : K :=
  (2 * h + 1) / q - x ^ 2

/-- Radial phase. We will use the representation formula for positive
charges, in the classically allowed region. -/
def action (q h x : K) : K :=
  ∫ᶻ z, q * (energy q h z).sqrt ∂boxZ 0 x

/-- Large level and charge. -/
structure Large (N : ℝ) (q h : K) : Prop where
  large : 0 < N
  charge : ExactPrice (-N) q
  level : ExactPrice (-N) h
  charge_pos : 0 < q
  level_pos : 0 < h
  int : IntK h

/-- Positive gap with inverse no bigger than cost `b`. -/
def Interior (b : ℝ) (q h x : K) : Prop :=
  0 < energy q h x ∧ Low b (energy q h x)

/-- Exact formulas on one level, scoped to turns resolved at cost `b`.
`A` denotes the interior amplitude and `c` the (center) constant. -/
structure Formula (N b : ℝ) (q h : K) (A : K → KC) (c : K) : Prop where
  positive : 0 < c
  unit : ExactPrice 0 c
  form {x : K} (hx : Interior b q h x) :
    Hermite.scaled q h x = 2 * (A x * KC.phase (action q h x)).re
  hol {x : K} (hx : Interior b q h x) :
    Hol A (disc b x)
  price {x : K} (hx : Interior b q h x) :
    Price (-b / 4) (A x)

  lead {x : K} (hx : Interior b q h x) :
    Price (N - 4*b)
      (A x - (c / (energy q h x).sqrt.sqrt) • KC.phase (-(K.pi * h / 2)))
  turn {x : K} (hx : Price b (energy q h x)) :
    Hol (Hermite.scaled q h) (disc (N - b / 2) x)
  forbidden {x : K} (hx : energy q h x < 0) (hy : Low b (energy q h x)) :
    Hermite.scaled q h x = 0

/-- A family of formulas, jointly liftable for all good parameters at
the given costs `N`, `b`. The constant depends only on the level. -/
structure Laws (A : K → K → K → KC) (c : K → K) (N b : ℝ) : Prop where
  formula {q h : K} (hq : Large N q h) :
    Formula N b q h (A q h) (c h)
  lifts_amp : LiftsOn (fun v : K × K × K => A v.1 v.2.1 v.2.2)
    {v | Large N v.1 v.2.1 ∧ Interior b v.1 v.2.1 v.2.2}
  lifts_factor : LiftsOn c
    {h | 0 < h ∧ IntK h ∧ ExactPrice (-N) h}

/-- WKB amplitude and factor (fixed choices). -/
def data : (K → K → K → KC) × (K → K) :=
  Classical.epsilon fun p =>
    ∀ N b : ℝ, 0 < N → 0 ≤ b → b ≤ N / 100 → Laws p.1 p.2 N b

def amp := data.1

def factor := data.2

end Radial

class HermiteTheory : Prop where
  laws [Zoom] (N b : ℝ) (pos : 0 < N) (lo : 0 ≤ b) (hi : b ≤ N / 100) :
    Radial.Laws Radial.amp Radial.factor N b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
