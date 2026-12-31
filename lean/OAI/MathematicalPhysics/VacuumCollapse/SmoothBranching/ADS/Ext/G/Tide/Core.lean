module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.ExteriorEllPilotGood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg

/-!
# The stationary electric response

For the photon computation in ADS. Here we work at a fixed macro time.
The second-order (in the small screen mass parameter) inner metric coefficient `h`
grows quadratically towards the AF end. We need its latitude-odd part to high
relative accuracy, since it is responsible for splitting two grazing radii.
`GaugeTheory` gives a gauge in which this term is well approximated in a weighted
$C^2$ sense by the explicit Schwarzschild response `elect` to its electric datum.
It also gives bounds for the whole coefficient in this gauge.

We use the round-screen coordinates of `Pilot` and the stationary inner
profiles `Ear`. All calculations are over the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open Screen ZoomCalc AxK
open scoped Matrix

section
variable [Zoom]

/-! ## Input -/

/-- Time-even part, for a value of a stationary field. -/
def timeEven (v : KMat 4 4) : KMat 4 4 :=
  (2:K)⁻¹ • (v + keta 4 * v * keta 4)

/-- Bounds on the pilot, with improvement away from the screen. -/
structure Weather (P : Pilot) (D S : ℝ) : Prop where
  close : BoundAF P.width 2 1 D (P.g - schwarz 1)
  far : ∀ x, 6 ≤ srad x → Price S (P.g x - schwarz 1 x)
  far_even : ∀ x, 6 ≤ srad x → Price (S + D) (timeEven (P.g x - schwarz 1 x))

def swirl (z : K) (h : Inn) : Inn :=
  fun x => (rotM z)ᵀ * h (rot z x) * rotM z

def swirlV (z : K) (X : KV 4 → KV 4) : KV 4 → KV 4 :=
  fun x => (rotM z)ᵀ *ᵥ X (rot z x)

/-- Latitude-odd part, on fields with inversion symmetry. -/
def minus (h : Inn) : Inn :=
  (2:K)⁻¹ • (h - swirl K.pi h)

open KerrK (square)

/-- AdS quadratic in angle-radius coordinates. -/
def sea : Inn :=
  fun x =>
    let y := ksp x
    let s := y ⬝ᵥ y
    (-s) • square dt +
      (2*s/3) • (1 - square dt) + (1/3:K) • square (ktx 0 y)

/-- The physical part of the regular quadratic datum of interest
is given by the harmonic quadratic `signal A`, where `A` is horizontal. -/
def signal (A y : KV 3) : K :=
  y 2 * (A ⬝ᵥ y)

/-- The required properties of the leading regular quadratic.
`close` and `electric` are required just on the unit sphere. -/
structure Quadratic (L : ℝ) (A : KV 3) (T : Inn) : Prop where
  poly : ∃ H : Fin 3 → Fin 3 → KMat 4 4, ∀ x,
    T x = ∑ i, ∑ j, (ksp x i * ksp x j) • H i j
  symm : ∀ x, (T x).IsSymm
  even : ∀ x, EvenAt T x
  eqn : ∀ x, EE.Spot.linEinstein 0 (fun _ => keta 4) T x = (3:K) • keta 4
  close : ∀ n : KS2, Price L ((T - sea) (ktx 0 n.1))
  electric : ∀ n : KS2, minus T (ktx 0 n.1) 0 0 = signal A n.1

/-- Hypotheses on the second-order field in its original gauge. -/
structure Foggy (P : Pilot) (L e err cost : ℝ) (h : Inn) (A : KV 3) : Prop where
  ear : Ear P.width P.width 1 2 h
  symm : ∀ x ∈ extAF P.width, (h x).IsSymm
  even : ∀ x ∈ extAF P.width, EvenAt h x
  bound : BoundAF P.width 0 (-2) (-cost) h
  eqn : ∀ x ∈ extAF P.width,
    Price err (EE.Spot.linEinstein 0 P.g h x - (3:K) • P.g x)
  screen : ∃ b : Knob, b.2 = 0 ∧ RegularZ P.width b.1 Set.univ ∧
    (∀ n, b.1 (-n) = b.1 n) ∧
    (∀ n, Price err (Kin.clin P h b 0 n)) ∧
    (∀ n, Price err (Knob.point n (Kin.reply P h b 0)))
  horiz : A 2 = 0
  price : Price e A
  top : ∃ T : Inn, Quadratic L A T ∧ Ear P.width P.width 1 1 (h - T)

structure Regime (P : Pilot) (D S L e err cost : ℝ) : Prop where
  good : P.Good
  spin : ExactPrice S P.spin
  weather : Weather P D S
  nonneg : 0 ≤ D
  le_spin : D ≤ S
  le_top : D ≤ L
  elec_nn : 0 ≤ e
  accurate : e + S + D + 10 * P.width ≤ err
  cost_nn : 0 ≤ cost

/-! ## Explicit Schwarzschild responses

The static reference for the cosmological term comes from Kottler;
besides turning on Λ, we vary the mass to preserve the principal
curvatures at the photon sphere.

For the electric solution, one can find the following formulas by solving
the associated Legendre equation in static Regge-Wheeler gauge and then
adding a gauge term for boundary alignment.
-/

def normalization : K :=
  K.log 3 - 16/15

def ν : K :=
  4 / (45 * normalization)

namespace Model

/-- In terms of the reciprocal radius. -/
def f (z : K) : K := 1 - 2*z

def tan (N : KV 4) : KMat 4 4 := 1 - square dt - square N

/-- Tensor with time, radial and angular parts. -/
def radial (N : KV 4) (a b c : K) : KMat 4 4 :=
  a • square dt + b • square N + c • tan N

/-- Static field divided by radius squared. -/
def kottler (z : K) (N : KV 4) : KMat 4 4 :=
  radial N
    (-f z * (3 + 8*z + 30*z^2)/3)
    ((3 + 20*z - 9*z^2)/f z/3)
    ((2 + 14*z + 21*z^2)/3)

/-- Degree-two harmonic for spatial trace-free `S` and angular Hessian. -/
def Y (S : KMat 4 4) (N : KV 4) : K :=
  N ⬝ᵥ (S *ᵥ N)

def Z (S : KMat 4 4) (N : KV 4) : KMat 4 4 :=
  (2:K) • (tan N * S * tan N - Y S N • tan N)

def logPart (z : K) : K := K.log (3*f z)

def H (z : K) : K :=
  f z * (logPart z - 16/15) + 2*z - 2*z^2 - 8*z^3/(15*f z) - 4*z^3/5

def J (z : K) : K :=
  (1 - 2*z^2) * (logPart z - 16/15) + 2*z + 2*z^2 - 8*z^3/5

def Gcoef (z : K) : K := 2*z^2 * logPart z / 15

def polar (S : KMat 4 4) (z : K) (N : KV 4) : KMat 4 4 :=
  Y S N • radial N (f z * H z) (H z / f z) (J z) + Gcoef z • Z S N

def signalMatrix (A : KV 3) : KMat 4 4 :=
  let a := ktx 0 A
  let u := ktx 0 (Pi.single 2 1)
  (2:K)⁻¹ • (Matrix.vecMulVec u a + Matrix.vecMulVec a u)

def slope (S : KMat 4 4) (N : KV 4) : KMat 4 4 :=
  Y S N • radial N (4/3) 12 5 + Z S N

end Model

def static : Inn :=
  fun x => srad x ^ 2 • Model.kottler (srad x)⁻¹ (dr x)

def storm (S : KMat 4 4) : Inn :=
  fun x => normalization⁻¹ • srad x ^ 2 • Model.polar S (srad x)⁻¹ (dr x)

def elect (A : KV 3) : Inn :=
  storm (Model.signalMatrix A)

/-! ## Gauge and response -/

def adjusted (P : Pilot) (h : Inn) (X : KV 4 → KV 4) : Inn :=
  h + EE.Spot.lieCov X P.g

/-- Gauge conclusion: the stationary vector vanishes at the screen
and has at most cubic growth, with an improved bound for the cubic term.
In this gauge the field and its latitude-odd part are approximated by
the static reference and the electric response respectively. -/
structure Clear (P : Pilot) (D L e cost : ℝ) (h : Inn) (A : KV 3) (X : KV 4 → KV 4) :
    Prop where
  reg : RegAF P.width X
  sta : ∀ x ∈ extAF P.width, StationaryAt X x
  even : ∀ x ∈ extAF P.width, X (parity x) = parity (X x)
  face : ∀ x, srad x = 3 → X x = 0
  growth : ∀ x ∈ extAF P.width, ∀ s, ExactPrice (-s) (srad x) →
    Price (min L (-cost - 100*P.width + s) - 3*s) (X x)
  total : BoundAF P.width 2 (-2) D (adjusted P h X - static)
  split : BoundAF P.width 2 (-2) (e + D) (minus (adjusted P h X) - elect A)

/-- The gauge operator is axial-equivariant and preserves liftable families.
The last clause gives arc preservation, including axial regularity. -/
structure Law (P : Pilot) (D L e err cost : ℝ) (op : Inn → KV 4 → KV 4) : Prop where
  clear : ∀ {h A}, Foggy P L e err cost h A → Clear P D L e cost h A (op h)
  equiv : ∀ {h h' A A' z}, Foggy P L e err cost h A → Foggy P L e err cost h' A' →
    Set.EqOn (swirl z h) h' (extAF P.width) → Set.EqOn (swirlV z (op h)) (op h') (extAF P.width)
  lifts : ∀ {B R : Type} [Reps B R] {s : Set B} {h : B → Inn} {A : B → KV 3},
    (∀ t ∈ s, Foggy P L e err cost (h t) (A t)) →
    LiftsOn (Function.uncurry h) (s ×ˢ extAF P.width) →
    LiftsOn (fun z : B × KV 4 => op (h z.1) z.2) (s ×ˢ extAF P.width)
  arc : ∀ {h : K → Inn} {A : K → KV 3} {z : K → K},
    (∀ t ∈ delta, Foggy P L e err cost (h t) (A t)) →
    (∀ x ∈ extAF P.width, Arc (fun t => swirl (z t) (h t) x)) →
    ∀ x ∈ extAF P.width, Arc (fun t => swirlV (z t) (op (h t)) x)

end

/-- The stationary gauge theorem with facts about the explicit responses. -/
class GaugeTheory where
  X [Zoom] : Pilot → Inn → KV 4 → KV 4
  law [Zoom] {P D S L e err cost} :
    Regime P D S L e err cost → Law P D L e err cost (X P)
  static_reg [Zoom] : RegAF 0 static
  static_toric [Zoom] : ∀ x ∈ extAF 0, ToricAt static x
  static_bound [Zoom] : BoundAF 0 2 (-2) 0 static
  static_uniform [Zoom] :
    ∃ C : ℕ, ∀ x ∈ extAF 0, ∀ n ≤ 2, ∀ v : Fin n → KV 4, Cart.size v ≤ 1 →
      Cart.size (iterZ n static x v) ≤ C * srad x ^ (2 - n)
  elect_reg [Zoom] (A) : RegAF 0 (elect A)
  elect_sta [Zoom] (A) : ∀ x ∈ extAF 0, StationaryAt (elect A) x
  elect_bound [Zoom] {p} {A : KV 3} : Price p A → BoundAF 0 2 (-2) p (elect A)
  elect_add [Zoom] (A B) : elect (A + B) = elect A + elect B
  elect_smul [Zoom] (c : K) (A) : elect (c • A) = c • elect A
  elect_face [Zoom] (A x) : srad x = 3 → elect A x = 0
  elect_diff [Zoom] (A x v) : srad x = 3 →
    difZ (elect A) x v = (dr x ⬝ᵥ v) • ν • Model.slope (Model.signalMatrix A) (dr x)
  /-- Contraction of the screen derivative against the photon tangent.
  Along a great circle with direction `u`, the final factor is
  $9Y+Y''$ for the electric signal $Y$. -/
  elect_null [Zoom] (A : KV 3) (x v : KV 4) (u : KV 3) (t : K) :
    srad x = 3 → sdir x ⬝ᵥ u = 0 → u ⬝ᵥ u = 1 → t^2 = 27 →
    let k := ktx t ((3:K) • u)
    k ⬝ᵥ (difZ (elect A) x v *ᵥ k) =
      (dr x ⬝ᵥ v) * 9 * ν * (7 * signal A (sdir x) + 2 * signal A u)
  ν_bounds [Zoom] : 1 < ν ∧ ν < 10

export GaugeTheory (X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
