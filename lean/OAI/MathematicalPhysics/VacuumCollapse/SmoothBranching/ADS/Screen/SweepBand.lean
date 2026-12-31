module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tone

/-!
# Equation on the inner band

ADS qscreen. For use in the matched solver. On the inner band we have
to compare an actual metric with a tilted model. When we *change* the
tilt, we analyze the change of residual at the cost scale of tilt
velocity, rather than the tilt itself.

The statements are about the closed band: prices are tested for
inner radius ≥3. This includes addresses at the screen itself. We
give rules for the equation itself and for checking approximate
compatibility in inner units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Hear Kin
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

namespace Band

/-- Test throughout band. -/
def IP (D v : ℝ) (H : Inn) : Prop :=
  ∀ x ∈ innerBand D, Price v (H x)

/-- Test on a short time window (inner units). -/
def LocalIP (D : ℝ) (T : K) (v : ℝ) (H : Inn) : Prop :=
  ∀ x ∈ innerBand D, Price 0 (x 0 - T) → Price v (H x)

def fromLab (R : Range) (g : LabTen) : Inn :=
  inner ftn R.Q g

def fromLoad (R : Range) (f : LabTen) : Inn :=
  innerF ftn R.Q f

/-- Lab residual in inner units. -/
def sound (R : Range) (ν : Phase) (g : LabTen) : Inn :=
  fromLoad R (Lab.res ν g)

abbrev fee (D : ℝ) : ℝ := 100 * D

structure Setup (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) : Prop where
  worthy : q.Worthy
  valid : R.Valid j
  axes : R.Q = b.Q
  width : R.w = q.width
  budget : Budget R.k D
  omega : Price 0 b.omega
  lapse : Bell R.P 0 b.lapse
  lap (t) : Price (lumen / 4) (b.lapse t - 1)
  vary (t t') : Price (9/10*life) (b.lapse t - b.lapse t')

structure Angle (R : Range) (α : K → KV 2) : Prop where
  bell : Bell R.P 0 α
  size (t) : Price (9/10*life) (α t)

/-- Tilt change and rate in inner units (argument lab time). -/
structure Flick (R : Range) (b : Baton) (v : ℝ) (δ w : K → KV 2) : Prop where
  bell : Bell R.P 0 δ
  rate : Bell R.P 0 w
  size (t) : Price (v - life - 2 * lumen) (δ t)
  cost (t) : Price v (w t)
  eqn (t) : ftn • leadRate b δ t = w t

/-- A band-tested metric and associated angle. -/
structure WellTempered (q : Pilot) (R : Range) (j D : ℝ) (b : Baton)
    (g : LabTen) (α : K → KV 2) : Prop where
  full : R.Full j 0 g
  symm (θ x) : x ∈ fieldSet ftn → (g θ x).IsSymm
  angle : Angle R α
  near : IP D (9/5*life) (fromLab R g - model q b α)

/-- Regular on annuli. -/
structure Notes (R : Range) (H : Inn) : Prop where
  reg : RegAF R.w H
  symm (x) : x ∈ extAF R.w → (H x).IsSymm

structure Wavelet (q : Pilot) (R : Range) (j D : ℝ) (b : Baton)
    (g : LabTen) (α : K → KV 2) : Prop where
  pilot : IP D (lumen / 4) (fromLab R g - q.g)
  timelike : Lab.timelike gate g

  /-- Lipschitz (for limits). -/
  lip {g' α' v} :
    WellTempered q R j D b g' α' → 0 ≤ v →
    IP D v (fromLab R g' - fromLab R g) →
      ∀ ν, IP D (v - fee D) (sound R ν g' - sound R ν g)

  /-- If an inner force accurately predicts the scaled load, which is
  compatible, get an improved price on its divergence. -/
  div {ν v u T f H} :
    R.Full j u f → (∀ θ x, x ∈ fieldSet ftn → (f θ x).IsSymm) →
    (∀ θ x, x ∈ fieldSet ftn → divB ν g f θ x = 0) →
    Notes R H → LocalIP D T v H →
    LocalIP D T (v + lumen / 4) (H - fromLoad R f) →
      ∀ x ∈ innerBand D, x 0 = T →
        Price (v + lumen / 4 - fee D) (EE.Spot.divDen q.g H x)

  /-- Correction with a tilt change. `H` is the inner correction
  field, approximating the *remaining* metric change on the short
  time window. -/
  step {v G g' δ w H} {x : KV 4} :
    19/10*life ≤ v → 0 ≤ G → G ≤ lumen / 4 →
    x ∈ innerBand D →
    Flick R b v δ w →
    WellTempered q R j D b g' (α + δ) →
    Notes R H → LocalIP D (x 0) v H →
    LocalIP D (x 0) (v + G)
      (fromLab R g' - fromLab R g - (model q b (α + δ) - model q b α) - H) →
      ∀ ν, Price (v + G - fee D)
        (sound R ν g' x - sound R ν g x -
          (Tip.chop q.g H x + Tip.tilt q (w (ftn * x 0)) x))

/-- Tilt difference in lab coordinates. Cut off toward the wall.
Chosen at a strip (prior to choosing the plan). -/
def turn (q : Pilot) (s : Strip) (j : ℝ) (b : Baton)
    (α α' : K → KV 2) : LabTen := fun _ x =>
  let y := toCabin ftn b.Q x
  let C := (cabinMat b.Q)⁻¹
  ((1 - mask s j x) * kZ x ^ 2) • (Cᵀ * (model q b α' y - model q b α y) * C)

structure Tones (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) : Prop where
  tone {g α} : WellTempered q R j D b g α → Wavelet q R j D b g α

  /-- Startup with no tilt and smaller lapse variation.
  If the metric is particularly accurate, residual is small. -/
  start {v g} :
    (∀ t t', Price life (b.lapse t - b.lapse t')) →
    v ≤ 2 * life →
    WellTempered q R j D b g 0 →
    IP D v (fromLab R g - model q b 0) →
      ∀ ν, IP D (v - fee D) (sound R ν g)

  /-- Near the screen we can compare with this exact kinematic reference. -/
  rest :
    (∀ t t', Price life (b.lapse t - b.lapse t')) →
    ∀ T P, 0 < P →
      ∃ c, Reliable q P c ∧ brace q c = 0 ∧
        Short T (2 * life - fee D) ((model q b 0, b.setting) - c)

  model_zero : ∀ x ∈ innerBand D,
    model q b 0 x = (b.coframe x)ᵀ * q.g x * b.coframe x

  model_lip {α α' v} :
    Angle R α → Angle R α' → (∀ t, Price v (α' t - α t)) →
      IP D v (model q b α' - model q b α)

  model_cabin {α α'} :
    Angle R α → Angle R α' → ∀ x ∈ cabin, model q b α x = model q b α' x

  wall (α α' θ x) : 1 ≤ rhoDisk x → x ∈ fieldSet ftn → turn q R.P.s j b α α' θ x = 0

  inner (α α') : ∀ x ∈ innerBand D,
    fromLab R (turn q R.P.s j b α α') x = model q b α' x - model q b α x

  outer {α α' v} :
    Angle R α → Angle R α' → (∀ t, Price v (α' t - α t)) →
      ∀ θ, ∀ x ∈ outerBand D,
        Price (v + 2 * life - fee D) (turn q R.P.s j b α α' θ x)

end Band

open Band

class BandTheory : Prop where
  tones {q R j D b} : Setup q R j D b → Band.Tones q R j D b

  det {q : Pilot} :
    q.Worthy →
    ∃ p > 0, ∀ {R j D b g α},
      Setup q R j D b → WellTempered q R j D b g α →
        ∀ θ, ∀ y ∈ innerBand D,
          let x := toLab ftn R.Q y
          Price p ((g θ x).det - (kBg x).det)

  /-- Tilt term as a matched field. -/
  turn_lyric {X Rx : Type} [Reps X Rx] {q : Pilot} {S : Scope X} {j v}
      {b : X → Baton} {α α' : X → K → KV 2} :
    q.Worthy → S.Valid j →
    (∀ a ∈ S.F.dom, S.Q a = (b a).Q) → S.w = q.width →
    S.Item 0 (fun a => (b a).omega) → S.Bell 0 (fun a => (b a).lapse) →
    S.Bell 0 α → S.Bell 0 α' →
    (∀ a ∈ S.F.dom, ∀ t, Price v (α' a t - α a t)) →
      S.Lyric ftn j 0 v (fun a => Band.turn q (S.F.strip a) j (b a) (α a) (α' a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
