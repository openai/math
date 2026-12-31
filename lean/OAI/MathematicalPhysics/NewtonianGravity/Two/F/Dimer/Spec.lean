module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Focus

@[expose] public section
noncomputable section

/-!
## The two limiting steps; conjugacy and cone interface

§F:optical and §F:access, with the short-site cut used on **both**
sides of the strong bond. Each of the two edge steps of the dimer
has a polynomial symplectic limit, `strong`, `weak`. We use slightly
different gauges from (F:dimer).

`Dimer.Conjugacy` records the needed relation to the soft model of §U,
including its reversing symmetry and growing cone.

Conjugacy used, to soft coordinates:
`(2Z, Q+2Z−8N, 4(P+2N+dZ−4Z²)−2Z, −Q−2Z)` where d=(m+2)/4.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
open Symp U
open scoped ContDiff

/-- Dimer coordinates, ordered ((Z,P),(N,Q)) in conjugate pairs.
Z and N are Z_o and B_o in (F:dimer). -/
abbrev State := (ℝ × ℝ) × ℝ × ℝ

def area : Bil State := prodForm (canon ℝ) (canon ℝ)

/-- First edge, with the large center coupling. -/
def strong (z : State) : State :=
  ((z.1.1, z.1.2 - 8 * z.1.1 ^ 2), (z.2.1, z.2.2 - 8 * z.2.1))

/-- Second edge, with the bounded center coupling. -/
def weak (m b : ℝ) (z : State) : State :=
  let d := (m + 2) / 4
  let h := m * b / 2
  let Z := z.1.1
  let ζ := Z + z.2.2 / 2
  let s := ζ + Z
  ((ζ, z.1.2 - (d + h) * s + 2 * s ^ 2),
    ((-2 * z.2.1 - z.1.2 + h * ζ + d * Z - s ^ 2) / 2, -z.2.2))

/-- Site reversal (also swaps the parity). -/
def turn (z : State) : State :=
  ((z.1.1, -z.1.2), (-z.2.1, z.2.2))

def height (z : State) : ℝ := -8 * z.2.1

/-- Cone of escape, `height` dominant. -/
def cone (z : State) : Prop :=
  1000 * |z.1.1| < height z ∧ |z.1.2| < 3 * height z ∧ 1000 * |z.2.2| < height z

/-- Arc in the cone on [-r,r], tangent also. -/
def Escapes (γ : ℝ → State) (r : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-r) r, ContDiffAt ℝ 1 γ t ∧ cone (γ t) ∧ cone (deriv γ t)

/-- Conjugacy from the soft model. We include: given the model arc,
for any large M a piece transported inside the cone with starting height
and height ratio larger than M. -/
structure Conjugacy (m b : ℝ) (e : PC 2 ≃ State) : Prop where
  chart : IsChart (std 2) area e (1 / 8)
  smooth_inv : ContDiff ℝ ω e.symm
  step z : weak m b (strong (e z)) = e (Soft.T m b z)
  reversal z : turn (e z) = strong (e (Soft.rev m z))
  scalar z : 2 * (e z).1.1 = z.1 0
  escape (γ : ℝ → PC 2) (hγ : Soft.Arc m b γ) (r : ℝ) (hr : 0 < r) (M : ℝ) :
    ∃ ρ ∈ Set.Ioo 0 r, ∃ n : ℕ, 0 < n ∧
      let η := e ∘ (Soft.T m b)^[n] ∘ γ
      Escapes η ρ ∧ M < height (η (-ρ)) ∧ M * height (η (-ρ)) < height (η ρ)

def ConjugacySpec : Prop :=
  ∀ m b : ℝ, Soft.Params m b → ∃ e, Conjugacy m b e

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Interface for the return argument

Combining the tuned link and the soft cone. By the calibration property,
we have physical passages on which to implement this link. Thus derive
the supply input for §D, at this setup.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

def Spec : Prop :=
  EpochAPI → Action.Spec → ConjugacySpec →
    ∀ T : Setup, T.Good → T.m.total = 1 → T.h = -1 / 2 →
      T.main.IsPara → Frame.CanSteer T → CanFocus T → T.Supply

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Context for the tuned return

The short edges will be read in two coordinate systems: raw and dimer.
Here we fix their transition and the normal matrix formulas needed in space.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul Symp U
open scoped Gauge Pair Real

abbrev StateN := State × Pair

def areaN : Bil StateN := prodForm area Pair.area

/-- Raw coordinates (positions; momenta). -/
abbrev Raw := Bed × Bed

abbrev RawN := Raw × Pair

variable [World]

/-- Return data: setup and soft parameters with a conjugacy, then in
the ultrapower a target angle, a spatial calibration, and tuned data. -/
structure Scene where
  T : Setup
  m : ℝ
  b : ℝ
  e : PC 2 ≃ State
  θ : Ul ℝ
  c : Focus
  t : Tuned

/-- Accuracy exponent for §D. -/
abbrev hRate : ℚ := 1 / 10^13

def mirror : Pair.End :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Matrix of reversed passage with determinant one. -/
def adj (A : Ul Pair.End) : Ul Pair.End :=
  Ul.std mirror * uclm (Ul.std Pair.adj) A * Ul.std mirror

namespace Scene

variable (S : Scene)

def H : Ul ℝ := Ul.std (S.m + 2 * S.m * S.b + 2)
def h : Ul ℝ := Ul.std (S.m * S.b / 2)
abbrev s : Gauge.Scale (Ul ℝ) := S.c.s
abbrev g : Gauge (Ul ℝ) := S.s.gauge

structure Valid : Prop where
  setup : S.T.Good
  params : Soft.Params S.m S.b
  conj : Conjugacy S.m S.b S.e
  angle : Ul.std (π / 2) ≤ S.θ ∧ S.θ ≤ Ul.std (3 * π / 2)
  sin : S.s hRate ≤ |Ul.std Real.sin S.θ|
  focus : S.c.Valid S.T (S.θ / 8)
  tuned : S.t.Valid S.c.toCal S.H S.h

/-- Encode the dimer state into raw state. -/
@[ultra] def enc (q : Bool) (z : Ul State) : Ul Raw :=
  let Z := z.fst.fst
  let P := z.fst.snd
  let N := z.snd.fst
  let Q := z.snd.snd
  let r := S.t.ρ
  let τ := signQ q
  pair (pair (τ*r*Z + r^(2:ℕ)*N) ((τ*r^(2:ℕ)*P - r*Q)/2))
    (pair ((τ*r^(2:ℕ)*P + r*Q)/2) (-τ*r*Z + r^(2:ℕ)*N))

/-- Normal matrix of half-link to long site. -/
def outMat (a : Ul Patch) : Ul Pair.End :=
  S.c.mat (S.t.fwd a) * adj (S.c.mat (S.t.back a))

/-- Normal matrix of reversed half-link. -/
def inMat (a : Ul Patch) : Ul Pair.End :=
  S.c.mat (S.t.back a) * adj (S.c.mat (S.t.fwd a))

/-- Normal matrix for a link with given raw position endpoints. -/
def linkMat (q : Bool) (x y : Ul Bed) : Ul Pair.End :=
  let a := S.t.ends q x y
  let z := S.t.elim a
  S.inMat (pair (flect a.snd) (flect z)) * S.outMat (pair a.fst z)

def edgeMat (q : Bool) (z z' : Ul State) : Ul Pair.End :=
  S.linkMat q (S.enc q z).fst (S.enc (!q) z').fst

end Scene

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Interface: normal modulation

A global chart from soft model space to dimer space, arranging the leading term of
the normal matrix as in (F1).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Gauge Pair ContDiff

local notation "std" => Ul.std

/-- Chart from soft coordinates (normal plane adjoined) to dimer
coordinates (likewise); intended rotation and modulation parameters. -/
structure Coat where
  put : PC 3 → StateN
  off : StateN → PC 3
  θ : ℝ
  ε : ℝ
  a : ℂ

structure Coat.Valid (e : PC 2 ≃ State) (w : Coat) : Prop where
  smooth : ContDiff ℝ ∞ w.put
  smooth_off : ContDiff ℝ ∞ w.off
  left x : w.off (w.put x) = x
  right x : w.put (w.off x) = x
  symp x : Symp.Preserves ((1/8:ℝ) • Two.std 3) areaN (fderiv ℝ w.put x)
  planar x : w.put (pcUp x) = (e x, 0)
  refl x : w.put (pcRefl x) = ((w.put x).1, -(w.put x).2)
  unit : ‖w.a‖ = 1
  pos : 0 < w.ε

/-- Same as `D.Impl.lead`. -/
def Coat.lead (w : Coat) (z : PC 2) : ℂ →L[ℝ] ℂ :=
  Complex.exp (w.θ * Complex.I) •
    (1 + (w.ε * D.obsX z) • (w.a • Complex.conjCLE.toContinuousLinearMap))

def Coat.conj (w : Coat) (f : StateN → StateN) : PC 3 → PC 3 :=
  w.off ∘ f ∘ w.put

/-- Exponent of modulation. -/
abbrev coupling : ℚ := 1 + Exp.n / 2 + Exp.p + Exp.χ

namespace Scene

variable [World] (S : Scene)

/-- One dimer with expected normal matrix formula.
Records intermediate planar point after the strong edge. -/
def HasMatrix (f : Ul (StateN → StateN)) (x : Ul State) : Prop :=
  let a : Ul StateN := pair x 0
  std (DifferentiableAt ℝ (E := StateN) (F := StateN)) f a ∧
  ∃ y z : Ul State,
    un y ≼⟦⊥⟧ 1 ∧ un z ≼⟦⊥⟧ 1 ∧
    y.fst.fst - x.fst.fst ≼⟦S.g⟧ S.s 0.01 ∧
    f a = pair z 0 ∧
    ∀ v, (ud f a v).snd = uclm (S.edgeMat false y z * S.edgeMat true x y) v.snd

/-- The chart takes care of normal modulation: at any planar soft
state (bounded), a dimer step with the specified matrix law has normal
matrix, *in this chart*, close to the desired one with a power saving
relative to ε. -/
structure Coated (w : Ul Coat) : Prop where
  valid : std (Coat.Valid S.e) w
  put {x} : un x ≼⟦⊥⟧ 1 → Good ⊥ ⊤ (std Coat.put w) x 1
  off {x} : un x ≼⟦⊥⟧ 1 → Good ⊥ ⊤ (std Coat.off w) x 1
  angle : std Coat.θ w - S.θ ≼⟦S.g⟧ S.s (2 * hRate)
  size : std Coat.ε w ≍⟦S.g⟧ S.s coupling
  error (f) (z) (hz : un z ≼⟦⊥⟧ 1)
      (hm : S.HasMatrix f (std (⇑S.e) z)) :
    un (std D.normal (std Coat.conj w f) z - std Coat.lead w z)
      ≼⟦S.g⟧ std Coat.ε w * S.s (2 * hRate)

end Scene

def CoatSpec : Prop :=
  ∀ [World] (S : Scene), S.Valid → ∃ w, S.Coated w

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Moving the station to an epoch cut

Transfer across a short piece of a positive-binding wind, to an analytic epoch cut.
Applicable to winds launched near a seam point with center zero.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Metric Symp Final Filter
open scoped ContDiff Real Topology

/-- Epoch cut and its chart from port coordinates; fees for the two
pieces of the wind, up to and from the cut. -/
structure Deck where
  cut : EpochCut
  chart : Port 3 → PC 3
  first : Port 3 → Pair
  rest : Port 3 → Pair

variable (T : Setup)

/-- Port label after the wind. -/
def after (k : ℤ) (x : Port 3) : Port 3 :=
  (x.1, x.2.1, x.2.2 + (- Wind.phase T.par x.2.1 - 2 * π * k))

namespace Deck

structure At (u : ℝ) (d : Deck) (x : Port 3) : Prop where
  safe : T.main.safe 3 T.m T.h (T.spin u, x)
  valid : d.cut.At (T.param u, d.chart x)
  smooth : ContDiffAt ℝ ∞ d.chart x
  equator : d.chart (Port.equator 3 x) = pcRefl (d.chart x)
  preserves : Preserves (portForm 3) (std 3) (fderiv ℝ d.chart x)
  toCut : Hop T.m T.h (T.main.shore 3 .future T.m T.h (T.spin u, x))
    (d.cut.station (T.param u, d.chart x)) (d.first x)
  fromCut (k : ℤ) : Hop T.m T.h (d.cut.station (T.param u, d.chart x))
    (T.main.shore 3 .past T.m T.h (T.spin u, after T k x)) (d.rest x)
  first_pos : 0 < (d.first x).1
  rest_pos : 0 < (d.rest x).1
  continuousAt_first : ContinuousAt d.first x
  continuousAt_rest : ContinuousAt d.rest x

def patch (β η : ℝ) : Set (Port 3) :=
  ball (0, 0, β) η ∩ {x | 0 < x.2.1}

end Deck

def DeckSpec : Prop :=
  EpochAPI →
    ∀ T : Setup, T.Good → T.m.total = 1 → T.h = -1 / 2 → T.main.IsPara →
      ∃ η : ℝ, 0 < η ∧
        ∀ᶠ u in 𝓝 (1 : ℝ), ∀ β : ℝ, ∃ d : Deck,
          (Deck.patch β η).InjOn d.chart ∧ ∀ x ∈ Deck.patch β η, d.At T u x

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
