module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Incoming radiation — definitions

See §“Cauchy data and incoming radiation” of the manuscript, and also CLK §N0 and NP0.
We specify the news spaces (including topology and pulse approximation) and
what it means for a spacetime to be the universal smooth retarded vacuum solution
for given news. The incoming realization conclusion is `NewsConclusion`.

Conventions:

* Extrinsic coordinates for the unit sphere and angular tensors.
* Cylinder coordinate `p 0 = -v`, so the news is **minus** the 0 derivative
  of shear. Shear convention: first-order angular metric coefficient (twice the
  geometric shear). The marked round frame fixes this datum intrinsically by
  second fundamental forms on its cuts; no Bondi gauge extension is needed.
* A smooth past conformal completion is given by a single collar chart through
  null infinity including the vertex. No conditions are put on other ends of
  the spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Raw fields; see `News.Smooth`, `News.Schwartz`. -/
abbrev News := V 4 → Mat 3 3

namespace News

/-! ## Space of news -/

/-- A smooth field of symmetric trace-free angular tensors on the cylinder.
Only derivatives at cylinder points are used here. -/
structure AngularAt (f : News) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ f p
  symm : (f p).IsSymm
  tangent : f p *ᵥ sp p = 0
  trace : (f p).trace = 0

def Angular (f : News) : Prop := ∀ p ∈ cyl, AngularAt f p

/-- Smooth field in homogeneous extension; zeroed where not defined. -/
structure Smooth (f : News) : Prop where
  angular : Angular f
  degree : ∀ p, f p = f (tx (p 0) (dir (sp p)))
  zero : ∀ u, f (tx u 0) = 0

/-- Control in a single seminorm. Weight increases by one per time derivative
(scaled derivatives as in the news norm of the manuscript). -/
def Control (k : ℕ) (w : ℝ) (f : News) (c : ℝ) : Prop :=
  ∀ l : List (Fin 4), l.length ≤ k → ∀ p ∈ cyl,
    ‖pds l f p‖ * (1 + |p 0|) ^ (w + l.count 0) ≤ c

structure Schwartz (f : News) : Prop extends Smooth f where
  rapid : ∀ k w, ∃ c, Control k w f c

/-- Compactly supported pulse. -/
def CompactTime (f : News) : Prop :=
  ∃ R : ℝ, ∀ p, R ≤ |p 0| → f p = 0

/-- Relative openness at finite order. -/
structure OpenAtOrder (k : ℕ) (s : Set News) : Prop where
  schwartz : ∀ f ∈ s, Schwartz f
  contains : ∀ f ∈ s, ∃ ε > 0, ∀ g, Schwartz g → Control k 3.9 (g - f) ε → g ∈ s

/-- Approximation by pulses even in Schwartz topology. -/
def PulseDense (s : Set News) : Prop :=
  ∀ f ∈ s, ∃ p : ℕ → News, (∀ n, p n ∈ s ∧ CompactTime (p n)) ∧
    ∀ k w ε, 0 < ε → ∀ᶠ n in atTop, Control k w (p n - f) ε

/-! ## Marking -/

def sky : Set (V 3) := {x | rad x = 1}

/-- Smooth angular diffeomorphism (extrinsic coordinates). -/
def SkyDiffeo (ψ : V 3 → V 3) : Prop :=
  MapsTo ψ sky sky ∧ (∀ n ∈ sky, ContDiffAt ℝ ∞ ψ n) ∧
    ∃ χ, MapsTo χ sky sky ∧ (∀ n ∈ sky, ContDiffAt ℝ ∞ χ n) ∧
      LeftInvOn χ ψ sky ∧ LeftInvOn ψ χ sky

structure Parametrizes (z : V 4 → V 4) : Prop where
  cd : ∀ p ∈ cyl, ContDiffAt ℝ ∞ z p
  bij : BijOn z cyl (scri \ {0})
  angle : ∃ ψ, SkyDiffeo ψ ∧ ∀ p ∈ cyl, sp (z p) = z p 0 • ψ (sp p)
  decreasing : ∀ p ∈ cyl, pd 0 z p 0 < 0

/-- Angular ambient covariant derivative of the j-th tangent vector to a cut. -/
def d₂ (g : V 4 → Mat 4 4) (z : V 4 → V 4) (i j : Fin 3) (p : V 4) : V 4 :=
  da i (da j z) p + Coord.christApply g (z p) (da i z p) (da j z p)

/-- Round frame in the indicated conformal gauge. `w` factor to round
gauge; `v` transverse null normal, normalized in round gauge. -/
structure RoundAt (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (p : V 4) : Prop where
  positive : 0 < w p
  cdW : ContDiffAt ℝ ∞ w p
  cdV : ContDiffAt ℝ ∞ v p
  cut : ∀ i j, w p ^ 2 * bil (g (z p)) (da i z p) (da j z p) = q p i j
  gradient : ∀ x,
    fderiv ℝ Ω (z p) x = w p * bil (g (z p)) (pd 0 z p) x
  null : bil (g (z p)) (v p) (v p) = 0
  normal : ∀ i, bil (g (z p)) (v p) (da i z p) = 0
  transverse : w p ^ 2 * bil (g (z p)) (v p) (pd 0 z p) = 1

def Round (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) : Prop :=
  ∀ p ∈ cyl, RoundAt g Ω z w v p

/-- Geometric shear of cuts. In the transverse second form we can use the
connection of g rather than that of the round representative, since the
pure trace term does not matter. -/
def ShearAt (g : V 4 → Mat 4 4) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) (p : V 4) : Prop :=
  AngularAt σ p ∧ ∃ a : ℝ, ∀ i j,
    σ p i j + w p ^ 2 * bil (g (z p)) (v p) (d₂ g z i j p) = a * q p i j

def Shear (g : V 4 → Mat 4 4) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) : Prop :=
  ∀ p ∈ cyl, ShearAt g z w v σ p

/-- Bondi shear `S=2σ` is the primitive of the news vanishing in the past limit. -/
def Primitive (σ f : News) : Prop :=
  (∀ n ∈ sky, Tendsto (fun u => σ (tx u n)) atTop (𝓝 0)) ∧
    ∀ p ∈ cyl, f p = (-2 : ℝ) • pd 0 σ p

/-! ## Collar chart -/

structure Collar where
  U : Set (V 4)
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  z : V 4 → V 4

namespace Collar

variable (X : Collar)

def body : Set (V 4) := X.U ∩ inside

def physical : V 4 → Mat 4 4 := fun x => ((X.Ω x)⁻¹ ^ 2) • X.g x

def lor : Lor (flat 4) := ⟨fun x => Cone.ofSlice (X.physical x)⟩

/-- Collar with given news. -/
structure Valid (f : News) : Prop where
  isOpen : IsOpen X.U
  sub : scri ⊆ X.U
  cdG : ContDiffOn ℝ ∞ X.g X.U
  sliced : ∀ x ∈ X.U, Sliced (X.g x)
  cdΩ : ContDiffOn ℝ ∞ X.Ω X.U
  positive : ∀ x ∈ X.body, 0 < X.Ω x
  zero : ∀ x ∈ scri, X.Ω x = 0
  flat : X.g 0 = eta 4
  critical : fderiv ℝ X.Ω 0 = 0
  hessian : ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4, pd i (pd j X.Ω) 0 = c * eta 4 i j
  vacuum : ∀ x ∈ X.body, Coord.ricci X.physical x = 0
  parametrizes : Parametrizes X.z
  mark : ∃ w v σ, Round X.g X.Ω X.z w v ∧ Shear X.g X.z w v σ ∧ Primitive σ f

/-- Smooth conformal map germ between past collars, taking the mark to
the mark. `U` is an open neighborhood of the source scri, `a` the
conformal factor there. Only extension from the closed physical side
is relevant. These conditions give a local diffeomorphism on that side,
including at the boundary. -/
structure Identifies (Y : Collar) (U : Set (V 4)) (φ : V 4 → V 4) (a : V 4 → ℝ) :
    Prop where
  isOpen : IsOpen U
  sub : scri ⊆ U
  cd : ContDiffOn ℝ ∞ φ U
  cdA : ContDiffOn ℝ ∞ a U
  positive : ∀ x ∈ U, 0 < a x
  tip : φ 0 = 0
  mark : ∀ p ∈ cyl, φ (X.z p) = Y.z p
  inside : MapsTo φ (U ∩ X.body) Y.body
  conformal : ∀ x ∈ U ∩ (scri ∪ X.body), Coord.pullback φ Y.g x = a x ^ 2 • X.g x
  scale : ∀ x ∈ U ∩ (scri ∪ X.body), Y.Ω (φ x) = a x * X.Ω x

/-- The collar at the vertex is Minkowskian in the standard marking. This uses
a germ identification from standard inversion coordinates into the collar. With
`Q=(T²−R²)/2`, physical coordinates are `(−T,x)/Q`; thus the patch covers
`t+|x_phys| < v₀` for some v₀<0. -/
def EarlyMinkowski : Prop :=
  ∃ (U : Set (V 4)) (φ : V 4 → V 4) (a : V 4 → ℝ),
    IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ a U ∧
    0 < a 0 ∧ φ 0 = 0 ∧
    (∀ x ∈ U ∩ inside, φ x ∈ X.body ∧
      Coord.pullback φ X.g x = a x ^ 2 • eta 4 ∧
      X.Ω (φ x) = a x * ((x 0 ^ 2 - rad (sp x) ^ 2) / 2)) ∧
    (∀ᶠ u : ℝ in atTop, ∀ n ∈ sky,
      φ (tx u⁻¹ (u⁻¹ • n)) = X.z (tx u n))

end Collar

/-! ## Spacetimes -/

variable {N N' : Mfd 4}

/-- Smooth retarded vacuum solution with given news, via past completion
represented in collar form. -/
structure Retarded (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N) (f : News) :
    Prop where
  vacuum : g.Vacuum ∞ M
  collar : X.Valid f
  iso : X.lor.IsoEmb g ∞ X.body M e
  separated : ∀ x ∈ scri, ∀ y ∈ M,
    (x, y) ∉ closure ((fun z => (z, e z)) '' X.body)
  past : ∀ p, g.Line M p → ∃ x ∈ scri, ∃ z : ℝ → V 4,
    Tendsto z atBot (𝓝 x) ∧ (∀ᶠ t in atBot, z t ∈ X.body ∧ e (z t) = p t)

/-- Open isometric embedding extending to a conformal identification
of the marked past boundary germs. -/
def MarkedEmbedding (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N)
    (g' : Lor N') (M' : Set N') (Y : Collar) (e' : V 4 → N') (F : N → N') : Prop :=
  g.IsoEmb g' ∞ M M' F ∧
    ∃ U φ a, X.Identifies Y U φ a ∧
      ∀ x ∈ U ∩ X.body, F (e x) = e' (φ x)

def Universal (g : Lor N) (M : Set N) (X : Collar) (e : V 4 → N) (f : News) : Prop :=
  Retarded g M X e f ∧
    ∀ (N' : Mfd 4) (g' : Lor N') (M' : Set N') (Y : Collar) (e' : V 4 → N'),
      Retarded g' M' Y e' f →
      ∃ F, MarkedEmbedding g' M' Y e' g M X e F ∧
        ∀ H, MarkedEmbedding g' M' Y e' g M X e H → EqOn H F M'

end News

/-- This spacetime admits a past completion making it a universal smooth
retarded solution (with Minkowskian early past for a pulse). -/
def Lor.Retarded {N : Mfd 4} (g : Lor N) (M : Set N) (f : News) : Prop :=
  ∃ X e, News.Universal g M X e f ∧ (News.CompactTime f → X.EarlyMinkowski)

/-- Incoming realization for a set `u` of data whose maximal globally
hyperbolic developments exist. -/
def NewsConclusion (u : Set Data) : Prop :=
  ∃ (k : ℕ) (s : Set News), s.Nonempty ∧ News.OpenAtOrder k s ∧ News.PulseDense s ∧
    ∀ f ∈ s, ∃ d ∈ u, ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
      g.MG M σ → g.data σ = d → g.Retarded M f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
