module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.JunctionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Emission

/-!
# Optical normal form in a family of islands: bookkeeping

This is the interface between:
* preliminary angular localization, the outer step (needed on junctions),
* mixed graph/chart normalization (Lens),
* resonant averaging (Spin),
* arithmetic consequences of the expansion (Gap), and
* shell solve / decoding seed / final assembly.

A `Tour` is the family of stations where normalizations are to be done, packaging
the common features of junction and emission cases. The incoming Hamiltonian after
preliminary localization satisfies `Course` (in the emission case this follows
directly from input hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide Rotor

set_option genSizeOf false
set_option genInjectivity false

section

variable [Zoom] [Request] [Design] [Forecast]

structure Tour extends Scene where
  atJ : Bool
  index : Tablet
  p : index → K

abbrev Junction.tour (j : Junction) : Tour := ⟨j.scene, true, .of Unit, fun _ => j.p⟩
abbrev Emission.tour (e : Emission) : Tour := ⟨e.toScene, false, e.index, e.p⟩

namespace Tour

variable (s : Tour)

def g : ℝ := if s.atJ then s.weight else s.weight * Spot.γ s.m
abbrev gy (x : ℝ) := s.g * x
abbrev budget (x : ℝ) := s.fy (x * s.cost)
abbrev fare (k : ℚ) := s.fy (s.v k)

/-- Valuation of the transverse scaling unit and logarithmic radii. -/
def unit : ℝ := if s.atJ then s.fy ((1 - s.β) / 2) else s.gy 0.5
def radius (k : ℝ) : ℝ :=
  if s.atJ then s.ny (s.v 230.32 + k)
  else s.gy (0.1 + (0.81 + 0.01 * k) * 0.0000001)

abbrev lip (k : ℝ) := s.unit - s.radius k

def spinCost : ℝ := if s.atJ then s.ny s.H₀ else s.gy 0.201
def zoomCost : ℝ := if s.atJ then s.ny (s.v 230.36) else s.gy 0.0004

def pages : ℕ := if s.atJ then s.m.v 241.44 else s.m.v 241.95
def cap : ℕ := if s.atJ then s.m.v 241.46 else s.m.v 242

def scale : K := mon s.unit

def frame (i : s.index) : Frame := s.b.frame (s.p i) s.scale

/-- Geometry/twist hypotheses for the common construction. -/
structure Ready : Prop where
  scene : s.toScene.Ready
  center_price : Price 0 s.center
  center_low : Low (s.gy 0.3) s.center
  lifts : Lifts s.p
  quiet (i) : s.b.Quiet (s.p i)
  close (i) : |s.ann.x (s.p i) - s.center| ≤ 0.0001 * s.center
  healthy (i) : s.HealthyAt (s.p i)
  spaced {i j} : i ≠ j → Low (s.lip 15) (s.p i - s.p j)
  twist {i j h} : IntK j → IntK h → Price 0 h → (j ≠ 0 ∨ h ≠ 0) →
    Low (s.gy 0.0005) (j + h * (s.frame i).Φ)
  lifts_A : Lifts (fun x : s.index × K => (s.frame x.1).A x.2)
  lifts_B : Lifts (fun x : s.index × K => (s.frame x.1).B x.2)
  lifts_C : Lifts (fun x : s.index × K => (s.frame x.1).C x.2)
  lifts_ρ : Lifts (fun x : s.index × K => (s.frame x.1).ρ x.2)
  lifts_ξ : Lifts (fun x : s.index × K => (s.frame x.1).ξ x.2)

/-! ### Incoming graph -/

structure Tube (i : s.index) (k : ℝ) (z : Point) : Prop where
  pos : 0 < z.2 0
  pitch : Price (s.lip k) (z.1 2 - s.p i)
  dir : Price (s.lip k) ((z.2 0)⁻¹ • z.2 - gl s.b z.1)

structure Old (i : s.index) (k : ℝ) (z : Point) : Prop extends s.Tube i k z where
  axial : ExactPrice 0 (z.2 0)

abbrev Coord := X4 × KV 2

def swirl (i : s.index) (x : Coord) : Point :=
  let q := pen s.b (s.p i) s.scale x.1
  (q, gl s.b q + s.scale • Fin.cons 0 x.2)

def deep : Set Coord := {x | Price (-s.radius 12) (x.1 2, x.2)}

def window (x : Coord) : Set Coord :=
  let w := s.zoomCost
  let v := s.radius 12 + w
  box ![w,w,v,s.fare 3] x.1 ×ˢ disc v x.2

def pitch (i : s.index) (z : Point) : K :=
  ((s.frame i).lab (-pil s.b z, z.2 0)).pitch

/-- Allowed frequencies at a given cost and pitch. -/
abbrev Gate := s.index → ℕ → K → Freq → Prop

structure Closed (g : s.Gate) : Prop where
  zero (i y) : g i 0 y 0
  add {i m n y l l'} : g i m y l → g i n y l' → g i (m+n) y (l+l')
  mono {i m n y l} : m ≤ n → g i m y l → g i n y l
  recenter {i n y y' l} : g i n y l → Price 0 (y-y') → g i n y' l

/-- Incoming data after preliminary localization. -/
structure Course (g : s.Gate) (t : Tempo) (H : Graph) : Prop where
  valid : t.Valid s.toParams
  conic : Plate.Conic H
  periodic : t.Periodic H
  support (z) : s.On z → z.2 ≠ 0 → Hard H z → ∃ i, s.Tube i 0 z
  paid (i x) : x ∈ s.deep →
    Price (s.budget 0.25) (H (s.swirl i x) - pil s.b (s.swirl i x))
  lifts : LiftsOn (fun x => H (s.swirl x.1 x.2)) (Set.univ ×ˢ s.deep)
  hol (i x) : x ∈ s.deep → Hol (fun y => H (s.swirl i y)) (s.window x)
  spectrum (i x) : x ∈ s.deep → ∀ l, t.Active H (s.swirl i x) l →
    g i s.pages (s.pitch i (s.swirl i x)) l

/-! ### Stationary pilot in normal form -/

structure Pilot where
  W : s.index → (K × K) → K
  A : s.index → K × K

def lab (i : s.index) (a : Actions) := (s.frame i).lab (a 0, a 1)

def pair (i : s.index) (a : Actions) : K × K :=
  ((s.lab i a).pitch, s.scale * (a 3 / (s.lab i a).q))

def square : Set (K × K) := disc (s.gy (-0.12)) 0

namespace Pilot

variable {s} (p : s.Pilot)

def quadratic (i : s.index) (x : K × K) : K :=
  (s.frame i).c * x.1^2 + 2 * (p.A i).1 * x.1 * x.2 + (p.A i).2 * x.2^2

structure Valid : Prop where
  lifts_A : Lifts p.A
  cross (i) : Price (s.gy (-0.0013)) (p.A i).1
  last (i) : Price (s.gy (-0.0026)) (p.A i).2
  lifts : LiftsOn (Function.uncurry p.W) (Set.univ ×ˢ s.square)
  hol (i) : Hol (p.W i) s.square
  cubic {i x r} : x ∈ s.square → Price r x →
    Price (s.gy 0.48 + 3*r) (p.W i x - p.quadratic i x)

def ham (i : s.index) (a : Actions) : K :=
  a 2 + (s.lab i a).ell + (s.frame i).Φ * a 3 + (s.lab i a).q * p.W i (s.pair i a)

def R (i : s.index) (z : Orbit) : K := p.ham i (action z)

structure Bowl (i : s.index) (k : ℝ) (a : Actions) : Prop where
  pos : 0 < a 1
  axial : ExactPrice 0 (a 1)
  pitch : Price (-s.radius k) (s.lab i a).pitch
  osc : Price (-2 * s.radius k) (a 3 / (s.lab i a).q)
  shell : Price (s.gy 300) (p.ham i a)

abbrev New (i : s.index) (k : ℝ) (z : Orbit) := p.Bowl i k (action z)

abbrev bore : Set (s.index × Orbit) := {x | p.New x.1 9 x.2}

end Pilot

/-! ### The incoming ambient Hamiltonian -/

abbrev Field := s.index → Orbit → K

def fan : Set Actions := box ![s.fare 8, s.fare 8, s.fare 8, s.spinCost] 0

def Active (t : Tempo) (f : Orbit → K) (z : Orbit) (l : Freq) : Prop :=
  ∃ k, CartInt k ∧ t.freqOf k = l ∧ fourierCoeffZ (fun u : K × K =>
    KC.ofK (f (slide (u.1 * (2*K.pi/t.freq)) (u.2 * (2*K.pi)) z.1, z.2))) k ≠ 0

/-- Tame on the bore, with persistent width under the action, and axial except
in the smaller bowl. -/
structure Envelope (p : s.Pilot) (g : s.Gate) (t : Tempo)
    (n : ℕ) (r : ℝ) (f : s.Field) : Prop where
  conic {i z} : p.New i 9 z → ∀ a : K, 0 < a → ExactPrice 0 a →
    f i (OpticK.scale a z) = a * f i z
  periodic {i z} : p.New i 9 z → ∀ v, t.Deck v → f i (z.1+v,z.2) = f i z
  lifts : LiftsOn (Function.uncurry f) p.bore
  paid {i z} : p.New i 9 z → Price r (f i z)
  orb {i z} : p.New i 9 z →
    Hol (fun x => f i (act x.1 x.2)) (s.fan ×ˢ disc (s.fare 10) z)
  spectrum {i z} : p.New i 9 z → ∀ l, Active t (f i) z l →
    g i n (s.lab i (action z)).pitch l
  soft {i z} : p.New i 9 z → ¬ p.New i 1 z → ∀ a, f i (slide 0 a z.1,z.2) = f i z

/-! ### Spatial markers

The endpoint will light probes by *actual nonvanishing* of orbital coefficients.
There is no claim their set is internal; rather, the signal itself lifts jointly.
The arithmetic step can use saturation with countably many signal thresholds.
-/

def label (t : Tempo) (k : Actions) : Actions := ![t.freq * k 0, k 1, k 2, k 3]

def line (k : Actions) : KV 3 := ![k 1, k 2, k 3]

structure Probe (p : s.Pilot) (g : s.Gate) (i : s.index) (a l : Actions) : Prop where
  gate : g i s.cap (s.lab i a).pitch (l 0, l 1)
  spin : Price (-s.spinCost) (l 3)
  small : Price (s.gy 80) (difZ (p.ham i) a l)
  hard : l 1 ≠ 0 → p.Bowl i 1 a

abbrev Signal := (s.index × Orbit) × Actions → KC

structure Sensor (p : s.Pilot) (g : s.Gate) (t : Tempo) (sig : s.Signal) : Prop where
  lifts : LiftsOn sig (p.bore ×ˢ Set.univ)
  probe {i z k} : p.New i 5 z → CartInt k → sig ((i,z),k) ≠ 0 →
    s.Probe p g i (action z) (label t k)

abbrev Code := s.index → K × K → KV 3

def η : K := mon (s.gy 40)

def finish (x : K × K) (w : KV 3) : K × K :=
  ((x.1 + s.η * (w 1 / w 0)) / (1 + s.η),
   (x.2 + s.η * (w 2 / w 0)) / (1 + s.η))

def address (a : Actions) : K × K := (a 2 / a 1, a 3 / a 1)

def Marked (code : K × K → KV 3) (x : K × K) (k : KV 3) : Prop :=
  let w := code x
  CartInt w ∧ 0 < w 0 ∧ k = (k 0 / w 0) • w ∧ code (s.finish x w) = 0

structure Marker (p : s.Pilot) (sig : s.Signal) (code : s.Code) : Prop where
  lifts : Lifts (Function.uncurry code)
  price (i x) : Price (-s.fare 10) (code i x)
  hol (i x) : Hol (code i) (disc (s.fare 10) x)
  marks {i z k} : p.New i 5 z → Price (s.gy 400) (p.R i z) →
    ax z = 1 → CartInt k → line k ≠ 0 → sig ((i,z),k) ≠ 0 →
      s.Marked (code i) (address (action z)) (line k)
  support {i a} : p.Bowl i 5 a → code i (address a) ≠ 0 → p.Bowl i 2 a

def Marks (p : s.Pilot) (g : s.Gate) (t : Tempo) : Prop :=
  ∀ sig, s.Sensor p g t sig → ∃ code, s.Marker p sig code

end Tour

namespace Junction

variable (j : Junction)

open Classical in
/-- Price-radius at which the preliminary normalization may let an axial
frequency pass. For soft modes there is no requirement. -/
def reach (δ : ℝ) (f : Freq) : ℝ :=
  if Price 0 (j.frame.lab f).q then 4 else δ

structure Loft (δ : ℝ) (small g : j.tour.Gate) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  closed : j.tour.Closed small
  allowed {u f} : j.Allowed u f →
    small () (j.m.v 241.42) (u 2 / j.ξ (u 3)) f
  band {y f} : small () j.tour.pages y f → f.2 ≠ 0 →
    Book.qBand j.toStage (j.frame.lab f).q
  move {y f} : small () j.tour.pages y f →
    ∀ y', (f.2 ≠ 0 → Price (j.ny (-j.reach δ f)) (y' - y)) →
      g () j.tour.pages y' f

end Junction

end

/-- Preliminary angular localization for the junction problem. -/
class OuterTheory : Prop where
  narrow [Zoom] [Request] [Design] [Forecast]
    (j : Junction) : j.Setup → j.book.Valid j.toStage → j.tour.Ready →
      ∀ δ small g, j.Loft δ small g →
        ∀ t H, j.Input t H →
          ∃ H', Route j.scene t H H' ∧ j.tour.Course g t H'

/-- Arithmetic consequences in the junction and emission budgets.
In emission also record passage to the common incoming hypothesis. -/
class GapTheory : Prop where
  junction [Zoom] [Request] [Design] [Forecast]
    (j : Junction) : j.Setup → j.book.Valid j.toStage → j.tour.Ready →
      ∀ p : j.tour.Pilot, p.Valid → ∀ t : Tempo, t.Valid j.toParams →
        ∃ δ small g, j.Loft δ small g ∧ j.tour.Closed g ∧ j.tour.Marks p g t
  emission [Zoom] [Request] [Design] [Forecast]
    (e : Emission) : e.Valid → e.tour.Ready →
      ∀ p : e.tour.Pilot, p.Valid → ∀ t H, e.Input p.A t H →
        ∃ g, e.tour.Course g t H ∧ e.tour.Closed g ∧ e.tour.Marks p g t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
