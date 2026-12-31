module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame

/-!
# Weather tests on later packets

For ADS `dann`, addressing earlier chords through the aperture
and high-frequency probes at the pulse and new E tones. Compare F.D.

Here is a language for weather compatibility. The pulse yaw χ
of the lamp and hard E frequencies come with

* hypotheses on fresh amplitudes;
* calibrated meridian components on the aperture;
* multipliers which are analytic through the aperture, and (for the
  hard frequencies) also under appropriate tilts.

Use the full pulse yaw for demodulation in the `Fresh` test. The hard
`FreshEH` test uses only a local linear frequency,
working also for amplitudes that include other (milder) tones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable (b : Book)

abbrev lit (X : KV 4) : Prop := ∃ p, b.Shutter p ∧ b.ann.pocketChart p = X

/-- Prices for spatial boxes of analyticity; pocket coordinates. -/
def frost (h : ℝ) : Fin 4 → ℝ := ![h,h,2*b.d+h,b.d+h]

/-- A width slightly broader than the blank. -/
abbrev dust : ℝ := b.f / b.page.v 242.2

/-- Through-box required of a pulse-mode amplitude. -/
def pane : Fin 4 → ℝ := ![b.tz,b.tz,2*b.d+b.band,b.d+b.band]

/-- Recovery domains on the annulus meeting the pulse tones. -/
def Windows (U : Set (KV 4)) : Prop :=
  ∀ ⦃p q⦄, b.Shutter p → b.Shutter q → b.ann.pocketChart p ∈ U →
    Price (0.8*b.d) (q - p) → High (2*b.d) (q 2 - p 2) → b.ann.pocketChart q ∈ U

/-- Columns (+,−,Z,X), with − multiplied by pitch squared and (Z,X)
by pitch. -/
def axes (p : KV 4) : KMat 4 4 :=
  (T.Glide.jac b.ann.pocketChart p * Geo.frame (b.ann.gPocket p) false) *
    Matrix.diagonal ![1,b.dial.pi^2,b.dial.pi,b.dial.pi]

/-- Multipliers which are analytic through a box at a given
pocket point, with no dependence on sky at that point. -/
structure Clear (p : KV 4) (F : KV 3 → KV 4 → KC) : Prop where
  sky (v) : F v (b.ann.pocketChart p) = F 0 (b.ann.pocketChart p)
  box (v) : Hol (F v ∘ b.ann.pocketChart) (box (frost b b.blank) p)

/-! ## Pulse tones -/

/-- Pulse harmonic eligibility. -/
def Snow (η : K) : Prop := IntK η ∧ η ≠ 0 ∧ Price (-b.band) η

/-- Pulse-compatible multiplier. -/
structure Still (F : KV 3 → KV 4 → KC) : Prop where
  lifts : Lifts (Function.uncurry F)
  clear (p) : b.Shutter p → Clear b p F

variable {b} (a : Atlas b)

/-- Fresh amplitude through the pulse tone. -/
structure Fresh (η : K) (Y : KV 4 → KC) : Prop where
  support (X) : Y X ≠ 0 → lit b X
  box (p) : b.Shutter p →
    Hol (fun q => KC.wave (-(η * a.lamp.χ q)) * Y (b.ann.pocketChart q))
      (box (pane b) p)

/-- Counter-ray frequency model for the pulse tone, at harmonic one. -/
def north : K := 2 * K.pi * a.lamp.M * b.dial.pi^2

/-- At a Lit point we can also linearly freeze for probes on a disk.
Frequency in radians, including the harmonic. -/
structure Compass : Prop where
  low : Low (-2.2*b.d) (north a)
  patch {p η} : b.Shutter p → Snow b η →
    ∃ r : KV 4,
      let X := b.ann.pocketChart p
      let v := (η * north a)⁻¹ • ((axes b p)ᵀ *ᵥ r)
      Price 0 v ∧ Price (0.2*b.d) (v 1 - 1) ∧
      ∀ Y, Fresh a η Y →
        Hol (fun X' => KC.phase (-(r ⬝ᵥ (X' - X))) * Y X') (disc (2.15*b.d) X)

/-! ## Hard tones -/

variable (b)

abbrev flash : ℝ := Rung.freq * b.d
abbrev tilt : ℝ := b.yr.nextDialPrices.pi
abbrev tint : ℝ := b.f / b.page.v 243
abbrev hush : ℝ := b.f / b.page.v 244.85

/-- Prices expected in a Penrose chart. -/
structure Sharp (X k : KV 4) (u : ℝ) : Prop where
  head : Price (-u) (k 0)
  body : Price (-u - b.d + tilt b) k
  axial : Price (-u - b.d + tilt b + tint b) (k 1)
  door : b.ann.level X ≤ 3*b.dial.Ldiam → Price (-u - 0.1*b.d) (k 1)

/-- Testing cartesian frequencies in a Penrose patch. -/
def test (g : Glass) (q r : KV 4) : KV 4 :=
  (T.Glide.jac (b.ann.pocketChart ∘ g.port) q)ᵀ *ᵥ r

variable {b}

/-- Focus with possible frequency tilt. -/
def Tilted (X r r' : KV 4) (u reserve : ℝ) : Prop :=
  ∃ (g : Glass) (q : KV 4),
    g.Lit b.ann b.w b.d a.lamp ∧ q ∈ Glass.patch ∧ b.ann.pocketChart (g.port q) = X ∧
    Sharp b X (test b g q r) u ∧ Low (-u) (test b g q r 0) ∧
    Sharp b X (test b g q r') (u - reserve)

def Focused (X r : KV 4) (u : ℝ) : Prop :=
  ∃ (g : Glass) (q : KV 4),
    g.Lit b.ann b.w b.d a.lamp ∧ q ∈ Glass.patch ∧ b.ann.pocketChart (g.port q) = X ∧
    Sharp b X (test b g q r) u ∧ Low (-u) (test b g q r 0)

/-- A field of frequencies in turns, indexed by labels of type I. -/
structure Lightbox (_b : Book) (I : Type) where
  grid : Set I
  vue : KV 4 → I → Prop
  grad : KV 4 → I → KV 4

variable {I R : Type} [Reps I R] (m : Lightbox b I)

/-- Use Lightbox fields with view at points where the prices hold
and analyticity works on a through-box. -/
structure Exposure : Prop where
  lifts : LiftsOn (Function.uncurry m.grad) (Set.univ ×ˢ m.grid)
  view (X i) : m.vue X i → lit b X
  box (p i) : b.Shutter p → m.vue (b.ann.pocketChart p) i →
    let S := box (frost b (dust b)) p
    Hol (fun q => m.grad (b.ann.pocketChart q) i) S ∧
    ∃ u ∈ Set.Icc (0.98*flash b) (1.02*flash b), ∀ q ∈ S,
      let X := b.ann.pocketChart q
      m.vue X i ∧ Focused a X (m.grad X i) u

/-- Fresh amplitude. -/
structure FreshEH (i : I) (Y : KV 4 → KC) : Prop where
  support (X) : Y X ≠ 0 → m.vue X i
  hol (X) : m.vue X i →
    Hol (fun X' => KC.wave (-(m.grad X i ⬝ᵥ (X' - X))) * Y X')
      (disc (0.6*flash b) X)

/-- Suitable multiplier. Besides the width conditions, it varies slowly
for tilting the frequency. The turn size for this last test can be chosen
arbitrarily as long as the tilt reserves also a little hush budget. -/
structure Hush (F : KV 3 → KV 4 → I → KC) : Prop where
  lifts : LiftsOn
    (fun z : KV 3 × KV 4 × I => F z.1 z.2.1 z.2.2)
    {z | z.2.2 ∈ m.grid}
  clear (p i) : b.Shutter p → m.vue (b.ann.pocketChart p) i →
    Clear b p (fun v X => F v X i)
  hush (v X i r u reserve w) :
    m.vue X i → Tilted a X (m.grad X i) r u reserve → w + hush b ≤ reserve →
      ∃ g, Hol g (disc (-w) (0 : K)) ∧
        ∀ t ∈ disc (-w) (0 : K), ∀ i', m.vue X i' →
          m.grad X i' = m.grad X i + t • r → F v X i' = g t

/-- Meridian period claims (reciprocal of counter-ray frequency). -/
structure Tempo (per : KV 4 → I → K) : Prop where
  lifts : LiftsOn (Function.uncurry per) (Set.univ ×ˢ m.grid)
  hush : Hush a m (fun _ X i => per X i)
  reads (p i) : b.Shutter p → m.vue (b.ann.pocketChart p) i →
    let X := b.ann.pocketChart p
    let v := per X i • ((axes b p)ᵀ *ᵥ ((2 * K.pi) • m.grad X i))
    v 1 = 1 ∧ Price 0 v ∧ Price (0.62*flash b) (per X i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
