module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetShow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Cylinder gauge of the diamond, including null infinity

PRS VI.A.1. We include the coordinate choice through both null faces and
vertices, with the exact static end of PRS V.A.2 on a uniform punctured
neighborhood of spatial infinity (`ℒ=m=1`, translation and boost zero).
In addition to spacetime fields in a Cartesian chart on the physical
interior, and the completed wing charts used for measuring radiation, we
provide fields in this closed-diamond gauge. The Cartesian chart is
slicing-preserving.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
local notation "π" => Real.pi

/-- Closed diamond, omitting only spatial infinity. Spatial coordinates
are round normal coordinates centered at the north pole of the round
3-sphere. -/
def closedD : Set (V 4) :=
  {q | |q 0| + rad (sp q) ≤ π ∧ rad (sp q) < π}

def openD : Set (V 4) := {q | |q 0| + rad (sp q) < π}

def weight (q : V 4) := Real.cos (q 0) + Real.cos (rad (sp q))

/-- Unsigned half (time increases outward). -/
def half : Set (V 4) :=
  {q | 0 ≤ q 0 ∧ q 0 + rad (sp q) ≤ π ∧ rad (sp q) < π}

def tip : V 4 := tx π 0

def flatCut (u : ℝ) := Real.smoothTransition (-5 * u - 5/2)

/-- Exact PRS static chart relation in the closed end. The cap point p
there is in the static wedge. In the wedge chart, areal radius, Killing
time, and unit direction are `r, t, dir (sp p)`; cf. Static.API. Here p, q
and t, T all use the *outward* orientation; the signed PRS formula follows
on the past wing simply by the odd symmetry.
On the null face we give the remaining null coordinate. -/
def EndChart (R : ℝ) (p q : V 4) : Prop :=
  let e := Static.bend 1 R p
  let r := Static.r 1 e
  let t := Static.Ξ 1 e 0
  let ℓ := Static.Raw.star 1 r - r
  dir (sp q) = dir (sp p) ∧
    if e 0 = 0 then q 0 - rad (sp q) = 2 * Real.arctan (Static.ret 1 (sp p))
    else ∃ T : ℝ, T = t + flatCut (T/r) * ℓ - flatCut (-T/r) * ℓ ∧
      q 0 + rad (sp q) = 2 * Real.arctan (T+r) ∧
      q 0 - rad (sp q) = 2 * Real.arctan (T-r)

/-- Inverse chart from the global Cartesian coordinates onto the open
diamond. -/
structure OpenChart (F : V 4 → V 4) : Prop where
  bij : BijOn F univ openD
  smooth : ContDiff ℝ ∞ F
  det (p) : (jacmat F p).det ≠ 0
  near : F =ᶠ[𝓝 0] id
  time : ∃ τ : ℝ → ℝ, (∀ p, F p 0 = τ (p 0)) ∧ (∀ s, 0 < deriv τ s)
  orient (b p) : F (orient b p) = orient b (F p)

/-- Convenient germ equality. -/
def CapEq (p : V 4) (c c' : Cartan.Cap) : Prop :=
  ∀ᶠ q in 𝓝 p, c.g q = c'.g q ∧ c.Ω q = c'.Ω q ∧ c.d q = c'.d q

variable {X : Type} [TopologicalSpace X]
variable (R : ℝ) (regular : Set X) (g : X → V 4 → Mat 4 4)
variable (cap : Bool → X → CapWing) (psi : Bool → X → V 4 → V 4)
variable (D : X → Cartan.Cap) (F : V 4 → V 4) (I : Bool → X → V 4 → V 4)

/-- Solution in the closed cylinder gauge, compatibility with wing
completions and global physical chart, and exact end convention. In
`Vacuum`, the temporal condition and the curvature divided by the scale
are built in (for the latter see also `Quiet.WeylAPI`). As in the wing
charts the fields are smooth *through*, jointly continuous to all orders
away from the origin. -/
structure Enclosure : Prop where
  scale (x) : (D x).Ω = weight
  vacuum (x q) : q ∈ closedD → q ≠ 0 ∨ x ∈ regular →
    ∀ᶠ r in 𝓝 q, (D x).Vacuum ∞ r
  metric (x q) : q ∈ closedD → q ≠ 0 → Through (fun i => (D i).g) x q
  inverse (x q) : q ∈ closedD → q ≠ 0 → Through (fun i r => ((D i).g r)⁻¹) x q
  divided (x q) : q ∈ closedD → q ≠ 0 → Through (fun i => (D i).d) x q
  chart : OpenChart F
  physical (x p) : p ≠ 0 ∨ x ∈ regular →
    g x p = Coord.pullback F (D x).physical p
  bij (b x) : BijOn (I b x) half ((cap b x).area R)
  tip (b x) : I b x tip = (cap b x).v
  smooth (b x q) : q ∈ half → Through (I b) x q
  det (b x q) : q ∈ half → (jacmat (I b x) q).det ≠ 0
  compatible (b x p) : 0 ≤ p 0 → psi b x p = I b x (F p)
  conformal (b x) : ∃ h : V 4 → ℝ, ∀ q ∈ half, q ≠ 0 ∨ x ∈ regular →
    0 < h (orient b q) ∧ ContDiffAt ℝ ∞ h (orient b q) ∧
    CapEq (orient b q) (D x) ((cap b x).c.pull (I b x ∘ orient b) h)
  tail : ∃ ε > 0, ∀ q ∈ half, π - ε < rad (sp q) → ∀ b x,
    I b x q ∈ CapWing.wedge R ∧
    EndChart R (I b x q) q ∧
    ∀ i, I b x =ᶠ[𝓝 q] I b i ∧ CapEq (orient b q) (D x) (D i)
  reverse (b) : ∃ L : X → V 4 → V 4,
    (∀ x p, p ∈ (cap b x).area R → Through L x p) ∧
    ∀ x q, q ∈ half → L x (I b x q) = q

/-- Existence of a common interior chart and a compatible solution
in standard closed diamond coordinates for the family. -/
def Enclosed : Prop :=
  ∃ D F I, Enclosure R regular g cap psi D F I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge
