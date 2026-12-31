module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition

/-!
# Emission endpoint: input for passage to ordinary smooth fields

Interface at the stage of the physical-coordinate verification in Paper II §A16 (in
terminal units and observation frame). This is for Theorem "Emission from a single layer",
so no incidents or first variation. We allow an arbitrarily large polynomial truncation
radius before taking a diagonal. We use cylindrical material labels on an open cylinder
of finite length, with the vorticity bounded away also from its ends; this allows the
straight, tapered implementation of the emission construction.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Set Function Filter
open Analysis.AsymptoticField
open scoped FastCol ContDiff

variable [Scale]

namespace Verify

/-- Crude space or space-time cap, with exponent independent of the promised
jet degree and of the radius of truncation. We use open domains here. -/
structure Cap {E F : Type} {E₀ F₀ : ℕ → Type} [Model E E₀] [Model F F₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    (C : ℝ) (S : Set E) (f : E → F) : Prop where
  reg : RegularOn f S
  jet : ∀ x ∈ S, JetBound {v | ‖v‖ ≤ Real.exp (-C)} f x (Real.exp C)

end Verify

namespace Endpoint

open Verify

/-- Observation interval plus a unit time buffer. -/
def times (T : 𝓡) : Set 𝓡 := Ioo (-1) (T + 1)

/-- Physical domain up to truncation exponent R. -/
def region (R : ℝ) : Set AsymptoticVector3 := {x | ‖x‖ < Real.exp R}

def rad (a : AsymptoticVector3) : 𝓡 := a 0 ^ 2 + a 1 ^ 2 - 1

def labels (X : 𝓡) : Set AsymptoticVector3 :=
  {a | |a 2| < X ∧ rad a ∈ Ioo 0 1}

def core (X ε : 𝓡) : Set AsymptoticVector3 :=
  {a | |a 2| ≤ X / 100 ∧ rad a ∈ Icc ε (1 - ε)}

/-- Local Euler field in compact-impulse form on (`times T` × `region R`).
Interpret pressure by `pressure + |u|²/2 + ∂t φ = q`. Constant background
`U` in this frame. Cylindrical chart `Y`, moving exactly by `u`; the bound
`outside` is on squared distance from the observer. We use this with
`T` positive, `C > 0` and arbitrarily large `R`; when `C < R` the chart
lies inside `region R`.
Localization is of `W` and `q`, to the image of a strict core in labels.
(The potential doesn't have to be localized; we ask for uniform bounds
on it and exploit the freedom to take `R` arbitrarily large.) -/
structure Stage (T : 𝓡) (C R : ℝ) where
  u : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  U : AsymptoticVector3
  W : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  q : 𝓡 → AsymptoticVector3 → 𝓡
  φ : 𝓡 → AsymptoticVector3 → 𝓡
  norm_U : ‖U‖ ≤ Real.exp C
  impulse : Cap C (times T ×ˢ region R) (uncurry W)
  bern : Cap C (times T ×ˢ region R) (uncurry q)
  potential : Cap C (times T ×ˢ region R) (uncurry φ)
  decomp : ∀ t ∈ times T, ∀ x ∈ region R, u t x = U + W t x + cgrad univ (φ t) x
  sol : ∀ t ∈ times T, ∀ x ∈ region R, cdiv univ (u t) x = 0
  euler : ∀ t ∈ times T, ∀ x ∈ region R,
    dirDerivWithin univ 1 (W · x) t + crossProduct (ccurl univ (W t) x)
      (u t x) + cgrad univ (q t) x = 0
  X : 𝓡
  ε : 𝓡
  Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  length : X ∈ Icc 1 (cpowN C)
  /-- In particular ε is positive. (Only the lower bound matters
  for extraction; upper bound records that the core can be nonempty.) -/
  buffer : ε ∈ Icc (cpowN (-C)) (1 / 4)
  particles : Cap C (times T ×ˢ labels X) (uncurry Y)
  injective : ∀ t ∈ times T, InjOn (Y t) (labels X)
  jac : ∀ t ∈ times T, ∀ a ∈ labels X, Real.exp (-C) ≤ ‖(jacobianWithin univ (Y t) a).det‖
  path : ∀ t ∈ times T, ∀ a ∈ labels X, dirDerivWithin univ 1 (Y · a) t = u t (Y t a)
  outside : ∀ t ∈ times T, ∀ a ∈ labels X, 1 / 2 ≤ dotProduct (Y t a) (Y t a)
  support : ∀ t ∈ times T, ∀ x ∈ region R, x ∉ Y t '' core X ε → W t x = 0 ∧ q t x = 0

/-! ## Target in representative, ordinary fields -/

/-- Observation pass-through condition for the diagonal. -/
def Reads (T : 𝓡) (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    {ι : Type} (index : ι → Fin 3) (word : ι → List (Fin 3)) (p : ι → 𝓡 → 𝓡) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ j, cds univ ((word j).map asymptoticUnitVec) (u t) 0 (index j) = p j t

/-- A sequence of emitting fields in terminal units, in the observation frame.
Background `U`, velocity `b`, pressure `P`, force `f`, layer `S`. Col
velocity `u`, smoothly represented through a slab including some time
buffer; used to achieve prescribed emission via `Reads`. `T` and `τ`
are durations (representative and Col); we use with `Rep T τ` and
`0 < τ`. -/
structure Raw (K : ℕ → ℝ) (T : RepresentativeSequence ℝ) (τ : 𝓡) where
  U : RepresentativeSequence R3
  b : RepresentativeSequence (ℝ → R3 → R3)
  P : RepresentativeSequence (ℝ → R3 → ℝ)
  f : RepresentativeSequence (ℝ → R3 → R3)
  S : RepresentativeSequence (ℝ → Set R3)
  u : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  solution : Ev i, SmoothFlow (b i) (P i) (f i) (Icc 0 (T i))
  decays : Ev i, Decays (fun t x => b i t x - U i) (Icc 0 (T i))
  layer : Ev i, Layer (Icc 0 (T i)) (b i) (f i) (S i)
  radius : Ev i, ∀ t ∈ Icc 0 (T i), ∀ x ∈ S i t, ‖x‖ ∈ Ioc (1 / 2) (scalePower (K 0) i)
  origin : U ≼ scalePower (K 0)
  cost (k : ℕ) (t : RepresentativeSequence ℝ)
    (x : RepresentativeSequence R3) (ht : Ev i, t i ∈ Icc 0 (T i)) :
    (fun i => iteratedFDeriv ℝ k (uncurry (b i)) (t i, x i)) ≼ scalePower (K k)
  force (k : ℕ) (t : RepresentativeSequence ℝ)
    (x : RepresentativeSequence R3) (ht : Ev i, t i ∈ Icc 0 (T i)) :
    Rapid (fun i => iteratedFDeriv ℝ k (uncurry (f i)) (t i, x i))
  particles (k : ℕ) (s t : RepresentativeSequence ℝ)
    (x : RepresentativeSequence R3) (hs : Ev i, s i ∈ Icc 0 (T i))
      (ht : Ev i, t i ∈ Icc 0 (T i)) (hx : Ev i, x i ∈ S i (s i)) :
    (fun i => iteratedFDeriv ℝ k (flow (b i) (s i) (t i)) (x i)) ≼ scalePower (K k)
  rep : SMRepOn (fun i p => (b i p.1 (WithLp.toLp 2 p.2)).ofLp) (uncurry u)
    (Ioo (-(1 / 4)) (τ + 1 / 4) ×ˢ univ)

end Endpoint

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
