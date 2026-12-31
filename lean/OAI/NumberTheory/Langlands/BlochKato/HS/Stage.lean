module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.Langlands.BlochKato.HS.Box
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Input API to X8

This captures the part of the stage theory needed in passing the
proximal Hilbert–Schmidt bound to an asymptotically Euclidean space.
See Manuscript 09, sw-degrees X7 pullback theorem and X8.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Filter
open scoped Topology InnerProductSpace

/-- One spatio-temporal slice of the proximal estimate.
`c` (an intercept lower bound, after any tilt cost), `lam` and
`Lip` are uniform parameters. `Lip s` controls degrees on
flags of slope ≤s and is only used as a constant (fix `s` first).
`simple` describes finite flags. `D = v + lam * h` is the optimizing degree.

These conditions suffice for averaging metric derivatives in the
flat test; BoxEnergy packages the stage-scale Hilbert–Schmidt bound.
-/
structure Slice (lam c : ℝ) (Lip : ℝ → ℝ) where
  X : Type
  [metric : PseudoMetricSpace X]
  [cat : CAT0 X]
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  D : X → ℝ
  h : X → ℝ
  d : X → H
  P : X → X
  t : ℝ
  t_pos : 0 < t
  simple : Set X
  dense : Dense simple
  domain : Set X
  concave : GeoConcaveOn domain h
  /-- `good x s`: flag x has ascending slope at most s. -/
  good : X → ℝ → Prop
  upward {x s u} : good x s → s ≤ u → good x u
  mem {x s} : good x s → x ∈ domain

  h_lip {x s y} : good x s → y ∈ domain → h y - h x ≤ Lip s * dist x y
  D_lip {x s y} : good x s → y ∈ domain → D y - D x ≤ Lip s * dist x y
  d_lip {x s y} : good x s → good y s → dist (d x) (d y) ≤ Lip s * dist x y
  good_P (x) : good (P x) (dist x (P x) / t)
  move_P {x s} : good x s → dist x (P x) ≤ t * s
  dist_P (x y) : dist (P x) (P y) ≤ dist x y
  gap (x) {y} : y ∈ domain →
    dist (P x) x ^ 2 + dist (P x) y ^ 2 - dist x y ^ 2 ≤ 2 * t * (D (P x) - D y)
  /-- Upper energy budget, before subtracting the intercept c. -/
  toll : X → ℝ
  energy : BoxEnergy simple (d ∘ P) (fun x e => toll x - c ≤ e)
  /-- Surplus bound using a single trial. -/
  direct (x) {y} : y ∈ domain →
    toll x ≤ (h (P x) - h y) / t + (dist x y / t)^2 / (2 * lam)
  /-- Surplus bound using two trials: midpoint of P x and y, midpoint of P x and z. -/
  split (x) {y z} : y ∈ domain → z ∈ domain →
    2 * lam * toll x ≤
      (D (P x) - D z) / t + lam * ((h z - h y) / t) +
      ((dist x y / t)^2 + (dist x z / t)^2)/2 -
      ((dist (P x) y / t)^2 + (dist (P x) z / t)^2)/4

attribute [instance] Slice.metric Slice.cat Slice.norm Slice.inner

/-- An asymptotically Euclidean flat, with both degree increments linear. -/
structure Flat {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
    (U : UFrame I) (S : I → Slice lam c Lip)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : ∀ i, E → (S i).X
  a : E
  g : E
  bound : ∃ s, ∀ x, ∀ᶠ i in U.f, (S i).good (f i x) s
  metric (x y) : Tendsto (fun i => dist (f i x) (f i y) / (S i).t) U.f
    (𝓝 (dist x y))


  /-- An asymptotic slope bound at zero (used only to bound total prox gain). -/
  rate : ℝ
  sharp : ∃ b : I → ℝ, Tendsto b U.f (𝓝 rate) ∧
    ∀ᶠ i in U.f,
      (S i).D ((S i).P (f i 0)) - (S i).D (f i 0) ≤ b i * dist (f i 0) ((S i).P (f i 0))

  degree (x) : Tendsto (fun i => ((S i).D (f i x) - (S i).D (f i 0)) / (S i).t) U.f
    (𝓝 ⟪a,x⟫_ℝ)
  horizontal (x) : Tendsto (fun i => ((S i).h (f i x) - (S i).h (f i 0)) / (S i).t) U.f
    (𝓝 ⟪g,x⟫_ℝ)

variable {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
  {U : UFrame I} {S : I → Slice lam c Lip}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Flat.costFn (v : Flat U S E) (i : I) : ℝ :=
  ((S i).h ((S i).P (v.f i 0)) - (S i).h (v.f i 0)) / (S i).t

def Flat.motionFn (v : Flat U S E) (i : I) : ℝ :=
  dist (v.f i 0) ((S i).P (v.f i 0)) / (S i).t

structure Flat.Tubes (v : Flat U S E) (r h : ℝ) : Prop where
  motion : Tendsto v.motionFn U.f (𝓝 r)
  cost : Tendsto v.costFn U.f (𝓝 h)
  tubes (x y : E) : Tendsto (fun i =>
    (dist ((S i).P (v.f i x)) (v.f i y) / (S i).t) ^ 2) U.f
      (𝓝 (r^2 + dist x y ^ 2 - 2 * ⟪v.a,y-x⟫_ℝ))

/-- One varying transverse test; we only need limits on its norm-squared
and pairings. -/
structure Sensor (v : Flat U S E) where
  w : ∀ i, (S i).H
  normSq : ℝ
  response : E →ₗ[ℝ] ℝ

  level : Tendsto (fun i => ‖w i‖ ^ 2) U.f (𝓝 normSq)
  slope (x) : Tendsto (fun i =>
      ⟪w i, (S i).d (v.f i x) - (S i).d (v.f i 0)⟫_ℝ / (S i).t)
    U.f (𝓝 (response x))

/-- The two bounds we use in this variant of X8.
The rate term uses squared slope bound (rather than squared
proximal displacement) as in SR §25. -/
def Flat.budget (v : Flat U S E) (h : ℝ) : ℝ :=
  min h ((v.rate ^ 2 - ‖v.a - (2 * lam) • v.g‖ ^ 2) / (4 * lam))

def Flat.Conclusion (v : Flat U S E) : Prop :=
  ∃ r h : ℝ, v.Tubes r h ∧
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (s : ι → Sensor v),
    ∑ i, ((s i).response (b i) - (s i).normSq / 2) ≤ v.budget h - c

class X8 : Prop where
  flat : ∀ {lam c : ℝ} {Lip : ℝ → ℝ} {I : Type}
    {U : UFrame I} {S : I → Slice lam c Lip}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    0 < lam → ∀ v : Flat U S E, v.Conclusion

end OAI.NumberTheory.Langlands.BlochKato.HS
