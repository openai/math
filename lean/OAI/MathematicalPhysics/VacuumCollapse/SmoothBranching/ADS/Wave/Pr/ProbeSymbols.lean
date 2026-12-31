module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics

/-!
# Curvature probes of a ruling wave

API for the sharp symbol calculation used in the fixed-frequency control
matrix of the reflecting proof (ADS). Our approach normalizes even the displacement-sensitive probes:
combine *two* zonal degrees to null out their symbol on a ruling,
then amplify. This and the similarly amplified mixed probes detect a
first-order envelope operator rather than just an energy moment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mem Pack Screen Matrix

/-- The three nonzero normalization constants for the principal symbols. -/
class Chime where
  quad [Zoom] : K
  fourth [Zoom] : K
  pole [Zoom] : K

section
variable [Zoom]

/-- Coefficients of a probe. Mainly used for one summand at a time. -/
structure Call where
  tap : K → K := 0
  mix : Fin 2 → K := 0
  slope : K := 0

namespace Call

/-- Slowly varying probes of at most linear growth. -/
structure Gentle (p : Call) : Prop where
  tap : RegularZ 0 p.tap Set.univ
  growth (a : ℝ) : a ≤ 0 → ∀ {y}, Price a y → Price a (p.tap y)
  mix : Price 0 p.mix
  slope : Price 0 p.slope

/-- Zero coefficients. -/
instance : Zero Call := ⟨{}⟩

/-- Component proportional to ruling frequency; shear coordinates of
`AF.Line`. -/
def drive (p : Call) (ψ : K) (y : Y) : K :=
  p.tap (y 0) - y 1 * (p.mix 0 * K.cos ψ + p.mix 1 * K.sin ψ)

/-- Principal envelope operator (as a density of the action). -/
def key (p : Call) (β f ψ : K) (u : Y → KC) (y : Y) : KC :=
  (f * p.drive ψ y) • u y -
    (2 / β * (-p.mix 0 * K.sin ψ + p.mix 1 * K.cos ψ)) •
      (-KC.I * difZ u y (arr2 0 1)) -
    p.slope • (-KC.I * difZ u y (arr2 1 0))

/-- Taper equal to one in a neighborhood of zero; radius of support one. -/
def window (x : K) : K := K.smoothTransition (2 - 2*x^2)

variable [Chime]

/-- Probe at displacement x = (τ - t)/(R*ℓ); no taper. -/
def tuning (p : Call) (frm : KS3) (R ℓ x : K) : Spectrum :=
  let z := frm.rotate *ᵥ arr3 0 0 1
  let m := frm.rotate *ᵥ arr3 (p.mix 0) (p.mix 1) 0
  let c := p.slope * R / (2*ℓ)
  (Matrix.of fun i j => R^2 / Chime.quad * z i * ((p.tap x + c) * z j + m j / ℓ),
   fun i j => Matrix.of fun k l =>
     -c * R^4 / Chime.fourth * z i * z j * z k * z l)

/-- Actual time test with taper. -/
def probe (p : Call) (frm : KS3) (τ R ℓ windowSize : K) : Signal :=
  fun t => window ((τ-t)/windowSize) • p.tuning frm R ℓ ((τ-t)/(R*ℓ))

/-- Agreement near a chamber. Only this, plus broad global size and
bandwidth conditions, matters. -/
def Rings (p : Call) (χ : Signal) (L : Line) (ℓ : K) : Prop :=
  ∀ t, High 0 (L.τ - t) →
    χ t = p.tuning L.frm |L.β| ℓ ((L.τ - t) / (|L.β| * ℓ))

end Call

namespace Focal

/-- Envelope gradient. -/
def act (L : Line) (g : Chirps) (p : Call) (U : Sheets) : Sheets :=
  fun i ψ => p.key L.β (g i ψ / L.β) ψ (U i ψ)

/-- Chirp gradient mod constants. In the wave-action normalization the
density before mean projection is
`∂_g (Re kip2 U (key .. U))`, where f = g/β. This explicit formula
doesn't involve stationary differentiation of U itself. -/
def phase (L : Line) (p : Call) (U : Sheets) : Chirps :=
  fun i ψ =>
    let F (ψ : K) := (kip2 (U i ψ) (fun y => p.drive ψ y • U i ψ y)).re / L.β
    F ψ - integralZ circleZ F

variable [Tide]

/-- Exact tidally forced row, pulled back to the envelope variables at a
solution, including the ℓ² normalization. -/
def row (L : Line) (ℓ : K) (g : Chirps) (χ : Signal) (U : Sheets) : Sheets :=
  ℓ^2 • L.recover ℓ g (Tide.op χ (L.render ℓ g U))

/-- Chirp row from testing with stamp variations alone. -/
def beat (ℓ : K) (U M : Sheets) : Chirps :=
  fun i ψ => (-2 / ℓ^2) * saw (fun ψ => (kip2 (U i ψ) (M i ψ)).im) ψ

/-- Longitudinal sup + derivative price on sheet data. -/
def clear (q : ℝ) (U : Sheets) : Prop :=
  Price q U ∧ ∀ i ψ y, Price q (difZ (fun φ => U i φ y) ψ 1)

/-- Likewise for chirps. -/
def clearBeat (q : ℝ) (g : Chirps) : Prop :=
  Price q g ∧ ∀ i ψ, Price q (difZ (g i) ψ 1)

variable [Chime]

/-- Narrow range of frequencies and bandwidths (depending on the cell),
label by label. -/
structure SetUp (s : RayRow) (a p r e : ℝ) (ℓ : K) (L : Line)
    (g : Chirps) (c : Call) (χ : Signal) (U : Sheets) : Prop where
  pos : 0 < a
  tiny : a ≤ 1 / 10^100
  p_ok : |p - 1| ≤ a
  r_ok : |r - 1| ≤ a
  e_ok : |e - 1| ≤ a
  tuned : TunedPair s p r e ℓ L g
  web (i) : CutWeb p r e (U i)
  gentle : c.Gentle
  rings : c.Rings χ L ℓ
  broad : BroadAt p χ

end Focal
end

open Focal in
class Symbols [Chime] [Tide] : Prop where
  quad [Zoom] : ExactPrice 0 Chime.quad
  fourth [Zoom] : ExactPrice 0 Chime.fourth
  pole [Zoom] : ExactPrice 0 Chime.pole

  harmonic [Zoom] {s a p r e ℓ L g c χ U q} :
    SetUp s a p r e ℓ L g c χ U → Price q U →
      Price (q - 10^50*a) (row L ℓ g χ U)

  membrane [Zoom] {s a p r e ℓ L g c χ U q} :
    SetUp s a p r e ℓ L g c χ U → clear q U →
      clear (q + r - 10^50*a) (row L ℓ g χ U - act L g c U) ∧
      clearBeat (q + q + r - 10^50*a)
        (beat ℓ U (row L ℓ g χ U) - phase L c U)

  probe_broad [Zoom] {r : ℝ} : 0 ≤ r → r ≤ 2 →
    ∀ (frm : KS3) {c : Call} {τ R ℓ w : K}, c.Gentle → Price 0 τ →
      ExactPrice 0 R → ExactPrice r ℓ → ExactPrice 0 w →
      BroadAt r (c.probe frm τ R ℓ w)

  rings_probe [Zoom] (L : Line) (c : Call) (ℓ : K) {w : K} : ExactPrice 0 w →
    c.Rings (c.probe L.frm L.τ |L.β| ℓ w) L ℓ

  rings_off [Zoom] (L : Line) (frm : KS3) (c : Call) (R ℓ : K) {τ w : K} :
    ExactPrice 0 w → 2 * |w| ≤ |τ - L.τ| →
    Call.Rings 0 (c.probe frm τ R ℓ w) L ℓ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
