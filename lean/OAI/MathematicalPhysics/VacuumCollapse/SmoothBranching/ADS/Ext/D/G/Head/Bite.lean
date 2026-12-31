module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.HeadRoll

/-!
# Calibration receipt for transition phases

A predicate on the roll, for use on the vacuum operator side of the
wave engine. See ADS `dann`, F.C2. The tone of a score is either for hard
colors only, or for the mask harmonics only. The formulas matter when the
corresponding colors have bright chart at a point. For a score in range:

* `mom` is the tone's frequency covector. Though the tone oscillates at
  high frequency, `mom` is much softer.
* There is a calibration for the leading tone (the hard one if available;
  otherwise the mask one). In boosted coordinates and after frequency
  normalization we recover the model momentum to high precision.
* The driving of a hard secular mode by the mask tone is also calibrated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

namespace Score

def active (s : Score m K) (red : Bool) : Finset (Hue m) :=
  if red then s.pegs else s.masks

def leading (s : Score m K) : Bool := s.pattern != .soft

end Score

namespace Roll

section
variable (b : Roll m K)

abbrev chart (h : Hue m) := (b.wing h).chart

def sing (s : Score m K) (red : Bool) (h : Hue m) (a : Coord K) : KC :=
  if red then KC.phase (b.song h (s.hard h) a)
  else KC.wave (s.mask h * b.mask h a.1)

def voice (s : Score m K) (red : Bool) (h : Hue m) (x : K4) : KC :=
  let t := b.chart h
  ∑ j, (t.share j x : KC) * b.sing s red h (t.back j x)

def tone (s : Score m K) (red : Bool) (x : K4) : KC :=
  ∏ h ∈ s.active red, b.voice s red h x

def mom (s : Score m K) (red : Bool) (x : K4) : K4 :=
  let u := b.tone s red
  fun i => (difZ u x (Pi.single i 1) * star (u x)).im

def Lit (h : Hue m) (a : Coord K) : Prop := Stave.Bright ((b.chart h).light a)

def Live (s : Score m K) (red : Bool) (x : K4) : Prop :=
  ∀ h ∈ s.active red, Stave.Bright ((b.chart h).pad x)

def jac (h : Hue m) (a : Coord K) : Geo.Mat K :=
  Matrix.of fun i j => difZ (b.chart h).pos a (Wing.unit j) i

def gInv (h : Hue m) (a : Coord K) : Sym K :=
  let e := (b.wing h).pol 0 a
  e * eᵀ

def freq (s : Score m K) : K := b.base s * b.ratio s

/-- Boosted leading-tone frequency, normalized. -/
def boost (s : Score m K) (a : Coord K) : K4 :=
  let z := b.beta s
  let x := (b.chart s.anchor).pos a
  (b.freq s)⁻¹ • ((b.jac s.anchor a * Matrix.diagonal ![z^2,z,z,1])ᵀ *ᵥ b.mom s s.leading x)

def square (g : Sym K) (p : K4) : K :=
  let v : Two K := ![p 1,p 2]
  v ⬝ᵥ (g *ᵥ v) - 2 * p 0 * p 3

end

abbrev tol (m : Menu) (f : ℝ) : ℝ := f * (m.v 243 : ℝ)⁻¹

abbrev breadth (m : Menu) (f : ℝ) : ℝ := f * (db m * c 5)

abbrev hardCap (m : Menu) : ℝ :=
  Spice.hard m + 2 * Spice.dilation m + db m * c 7

/-- Properties of an active tone, in spacetime coordinates. -/
structure PlaysTone (b : Roll m K) (f : ℝ) (s : Score m K) (red : Bool) : Prop where
  voice (h) (a) : b.Lit h a →
    b.voice s red h ((b.chart h).pos a) = b.sing s red h a
  lifts : Lifts (b.tone s red)
  live_unit (x) : b.Live s red x → b.tone s red x * star (b.tone s red x) = 1
  live_width (x) : b.Live s red x →
    Hol (b.tone s red) (disc (f * Spice.ceiling m) x)
  live_diff (x) : b.Live s red x → ∀ v,
    difZ (b.tone s red) x v =
      KC.I * ((b.mom s red x ⬝ᵥ v : K) : KC) * b.tone s red x
  live_hol (x) : b.Live s red x → Hol (b.mom s red) (disc (breadth m f) x)
  live_price (x) : b.Live s red x →
    Price (-(f * (if red then hardCap m else db m * c 9))) (b.mom s red x)

/-- Algebraic properties for the model. -/
structure PlaysModel (s : Score m K) (g : Sym K) (p : K4) : Prop where
  price : Price 0 p
  longitude : s.exc = false → Low 0 (p 0)
  virtual : s.sec = false → Low 0 (square g p)

/-- Frequency calibration. -/
structure Holds (b : Roll m K) (f : ℝ) (s : Score m K) : Prop where
  ratio_pos : 0 < b.ratio s
  ratio : Price (f * (db m * c 11)) (b.ratio s - 1)
  hard : s.leading → Low (-(f * (db m * c 11))) (b.base s) ∧
    Price (-(f * (0.1 * Spice.ceiling m))) (b.base s)
  soft : s.leading = false → Low (-(f * (db m * c 7))) (b.base s) ∧
    Price (-(f * (db m * c 9))) (b.base s)
  sec : s.sec → ExactPrice (-(f * Spice.hard m)) (b.base s)
  plus : Price (-(f * (db m * c 11.9))) (b.base s)
  follows : s.sec → ∀ g,
    let d := s.hard s.anchor
    b.model s g = (d.count * b.ref d.pool d.vertex) • ray g (b.vel d.pool d.vertex)
  boosts (a) : b.Lit s.anchor a → b.Live s s.leading ((b.chart s.anchor).pos a) →
    Price ((if s.sec then f * Spice.hard m else 0) + tol m f)
      (b.boost s a - b.model s (b.gInv s.anchor a))
  model (g) : Price (tol m f) (g - 1) → PlaysModel s g (b.model s g)
  lull (a) : b.Lit s.anchor a → s.driver = none →
    b.mom s false ((b.chart s.anchor).pos a) ⬝ᵥ (b.jac s.anchor a).col 3 = 0
  driver : s.driver ≠ none → Low (-(f * (db m * c 7))) (b.driver s) ∧
    Price (-(f * (db m * c 9))) (b.driver s)
  drives (a) : b.Lit s.anchor a → b.Live s false ((b.chart s.anchor).pos a) →
    s.driver ≠ none →
    Price (tol m f)
      ((b.mom s false ((b.chart s.anchor).pos a) ⬝ᵥ (b.jac s.anchor a).col 3)
       / b.driver s - 1)

/-- Predicate for the vacuum side of the engine. -/
structure Bite (b : Roll m K) (f : ℝ) : Prop where
  tone (s) : b.Range f s → ∀ red, PlaysTone b f s red
  masquerade (s) : b.Range f s → ∀ x, b.Live s false x →
    Hol (b.tone s false) (disc (f * (db m * c 9)) x)
  freq (s) : b.Range f s → s.play → Holds b f s

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
