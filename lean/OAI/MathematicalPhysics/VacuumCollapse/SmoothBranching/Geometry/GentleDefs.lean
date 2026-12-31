module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gentle rates, labels, central cones

Definitions for [V] B, with Za4. Here in chamber coordinates. A radial
sheet `h` invariant under the rays carries angular dynamics `step`.
When, toward the past, this dynamics is sufficiently slow compared with
decay of the contact multiplier (`Gentle`), we will label nearby rays by
angles on the sheet, tracking at a fast exponential rate. This label is
the limit of angular projection pulled back by sheet dynamics.

`Arena`: the I-chamber gentle cone setting. `Vertex` are the cone tests
at a proposed vertex; `Rail` means these hold on a vertical line.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-! ## Central cone incidence -/

/-- Nonconjugate. -/
def Lens (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  ∀ v : V 3, e.2 ⬝ᵥ v = 0 → (phaseD (ray g) s e t (0, v)).1 = 0 → v = 0

section
variable (g : Met)

/-- `y` lies on the future (`d = 1`) or past (`d = -1`) null cone
from `z` in the chamber of radius `R`, direction `p`. Includes vertex. -/
structure Incidence (R d : ℝ) (z : V 4) (p : V 3) (y : V 4) : Prop where
  unit : rad p = 1
  sign : 0 ≤ d * (y 0 - z 0)
  through : Through g (shell 0 R) (z 0) (sp z, p) (y 0)
  pos : (ray g (z 0) (sp z, p) (y 0)).1 = sp y

/-- Cone emission time on vertical line at spatial coordinate `x`,
as function of receiver event `y`. -/
def emit (R d : ℝ) (x : V 3) (y : V 4) : ℝ :=
  Classical.epsilon fun s => ∃ p, Incidence g R d (tx s x) p y

/-- Emission direction (unit spatial momentum). -/
def aim (R d : ℝ) (x : V 3) (y : V 4) : V 3 :=
  Classical.epsilon fun p => Incidence g R d (tx (emit g R d x y) x) p y

/-- Cone-contact partner. For first cone from `z` in time direction `d`,
along direction `p`, specifies meeting event with second cone from `z'`
in time direction `-d`, and corresponding direction from `z'`. -/
def partner (R d : ℝ) (z z' : V 4) (p : V 3) : V 4 × V 3 :=
  Classical.epsilon fun w =>
    Incidence g R d z p w.1 ∧ Incidence g R (-d) z' w.2 w.1

end

namespace Sheet

/-! ## Rates and trapped rays -/

variable (h : Sheet) (g : Met)

/-- Exponential weight `exp(β * σ * (t-s))`. -/
def weight (σ β : ℝ) : Score :=
  fun s _ t => Real.exp (β * (σ * (t-s)))

/-- Coarse gentle rates. In direction `σ` (typically −1 in I) the
contact multiplier shrinks at rate strictly between `.9ξ` and `1.1ξ`
while the angular dynamics is slow. -/
structure Gentle (σ ξ : ℝ) : Prop where
  pos : 0 < ξ
  m_hi : Decay σ (weight σ (0.9*ξ) * h.m g)
  m_lo : Decay σ (weight σ (-1.1*ξ) * (h.m g)⁻¹)
  slow_b : Decay σ (weight σ (-0.001*ξ) * h.b g)
  slow_a : Decay σ (weight σ (-0.001*ξ) * h.a g)

/-- Periodic configuration in a sliced shell. No dynamics hypotheses. -/
structure Setting (P r R : ℝ) : Prop where
  valid : h.Valid g
  periodic : h.Periodic g P
  facing : ∀ s x, 0 < h.facing s x
  inside : ∀ s x, h.r s x ∈ Ioo r R
  setup : Setup g r R
  cd : ∀ z ∈ shell r R, ContDiffAt ℝ 3 g z

/-- Every two-sided trapped ray in the specified region is a sheet ray. -/
def Only (K : Set (V 4)) : Prop :=
  ∀ s e, (∀ t, Through g K s e t) → h.defect s (normed e) = 0

/-! ## Labels -/

/-- Ray backward-complete and approaching the lifted sheet.
No region requirement. -/
structure Approaches (s : ℝ) (e : Phase) : Prop where
  lives : ∀ t ≤ s, Lives g s e t
  defect : Tendsto (fun t => h.defect t (pRay g s e t)) atBot (𝓝 0)

/-- Pull past angle back to section `s` using sheet dynamics. -/
def project (s : ℝ) (e : Phase) (t : ℝ) : V 3 :=
  h.step g t (angle (pRay g s e t).1) s

/-- Past label, on section `s`. -/
def label (s : ℝ) (e : Phase) : V 3 :=
  limUnder atBot (h.project g s e)

/-- Past label read on section `u`. -/
def labelAt (s : ℝ) (e : Phase) (u : ℝ) : V 3 :=
  h.step g s (h.label g s e) u

/-- Nondegeneracy of the label on the vertical sphere of directions. -/
def SkyRank (s : ℝ) (e : Phase) : Prop :=
  ∀ v : V 3, e.2 ⬝ᵥ v = 0 → fderiv ℝ (h.label g s) e (0, v) = 0 → v = 0

/-- Invert sky-label map (defined canonically on the sphere
when the sky-label map is a diffeomorphism). -/
def skyInv (s : ℝ) (x q : V 3) : V 3 :=
  Classical.epsilon fun p => rad p = 1 ∧ h.label g s (x, p) = angle q

/-! ## Central cone tests in an arena -/

/-- Setting for central cones: in I, gentle rates to past, no
two-sided trapping except on sheet. -/
structure Arena (P R ξ : ℝ) : Prop where
  setting : h.Setting g P 0 R
  gentle : h.Gentle g (-1) ξ
  only : h.Only g (shell 0 R)

/-- Gentle cone tests at a vertex, given an arena. -/
structure Vertex (R : ℝ) (z : V 4) : Prop where
  gap : h.gap z < 0
  time : (Cone.ofSlice (g z)).time (tx 1 0)
  rank : ∀ p, rad p = 1 → h.SkyRank g (z 0) (sp z, p)
  lens : ∀ p, rad p = 1 → ∀ t, t ≠ z 0 →
    Through g (shell 0 R) (z 0) (sp z, p) t → Lens g (z 0) (sp z, p) t
  no_self : ∀ p, rad p = 1 → ∀ t, t ≠ z 0 →
    Through g (shell 0 R) (z 0) (sp z, p) t → (ray g (z 0) (sp z, p) t).1 ≠ sp z
  crossing : ∀ p, rad p = 1 → ∀ t,
    Through g (shell 0 R) (z 0) (sp z, p) t →
    h.gap (tx t (ray g (z 0) (sp z, p) t).1) = 0 →
    h.SkyRank g t (pRay g (z 0) (sp z, p) t)

/-- Full vertical rail of vertices. -/
def Rail (R : ℝ) (x : V 3) : Prop :=
  ∀ s, h.Vertex g R (tx s x)

/-- Central cones with sign d foliate this region. -/
def recvRegion (R d : ℝ) : Set (V 4) :=
  shell 0 R ∩ {y | d = -1 → h.gap y < 0}

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
