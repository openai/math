module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compact response

This interface hands small stationary compactly supported sources to a
global elliptic solver and gets an answer solving a reduced Einstein system.

We work on a compact radial belt of the Kerr exterior, in Cartesian
coordinates associated with Boyer-Lindquist coordinates. Thus time is
normalised at infinity; a is the Kerr spin parameter. We also allow a
small cosmological constant on this belt.

One should think of a small h controlling localisation of some of the
sources about the equatorial circle at radius 3. We use Hölder spaces:
the Y bound is essentially a Hölder bound in local balls of size u
(regularised distance to the circle), with mild growth allowed.

The gauge vector is driven by the divergence of the source; if that
vanishes, one gets the unreduced Einstein equation, *and* recovery of the
gauge condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
open EE.Spot Ax
sb_fix_matrix

abbrev FieldM := V 4 → Mat 4 4
abbrev FieldV := V 4 → V 4

/-- Annulus for sources. Includes some margin for smoothing operations. -/
def sourceAnn : Set (V 4) :=
  {x | srad x ∈ Set.Icc 2.5 4.1}

/-- Belt for estimates and the equation. -/
def belt : Set (V 4) :=
  {x | srad x ∈ Set.Icc 2.35 5.05}

/-- Regularised distance. -/
def radius (h : ℝ) (x : V 4) : ℝ :=
  h ^ (0.9 : ℝ) + |srad x - 3| + |x 3|

section

variable {E : Type} [NormedAddCommGroup E]

/-- Y bound on the belt. -/
structure Y (α h C : ℝ) (f : V 4 → E) : Prop where
  bound : ∀ x ∈ belt, √(radius h x) * ‖f x‖ ≤ C
  holder : ∀ x ∈ belt, ∀ y ∈ belt,
    min (radius h x) (radius h y) ^ (0.5 + α) * ‖f x - f y‖ ≤ C * (dist x y) ^ α

variable [NormedSpace ℝ E]

/-- One derivative higher. -/
structure Y1 (α h C : ℝ) (f : V 4 → E) : Prop where
  bound : ∀ x ∈ belt, ‖f x‖ ≤ C
  der : ∀ i, Y α h C (Cal.D i f)

/-- Two derivatives higher. -/
structure X (α h C : ℝ) (f : V 4 → E) : Prop where
  bound : ∀ x ∈ belt, ‖f x‖ ≤ C
  der : ∀ i, Y1 α h C (Cal.D i f)

end

structure SymM (S : FieldM) : Prop where
  symm : ∀ x, (S x).IsSymm
  toric : ∀ x, ToricAt S x
  rev : ∀ x, ReversibleAt S x

structure SymV (H : FieldV) : Prop where
  time : ∀ x, StationaryAt H x
  axial : ∀ z x, H (rot z x) = rotM z *ᵥ H x
  rev : ∀ x, H (Ax.rev x) = revM *ᵥ H x

structure SourceM (S : FieldM) : Prop extends SymM S where
  cd : ContDiff ℝ ∞ S
  support : Function.support S ⊆ sourceAnn

structure SourceV (H : FieldV) : Prop extends SymV H where
  cd : ContDiff ℝ ∞ H
  support : Function.support H ⊆ sourceAnn

structure Allowed (α C h a Λ : ℝ) (S : FieldM) (H : FieldV) : Prop where
  sourceS : SourceM S
  sourceH : SourceV H
  spin : |a| ≤ C
  cosmo : |Λ| ≤ C
  boundS : Y α h C S
  boundH : Y1 α h C H

/-- Default cap for the solvers on a fixed world. -/
abbrev Safe (h a Λ : ℝ) (S : FieldM) (H : FieldV) : Prop :=
  Allowed 0.01 (h ^ (0.01 : ℝ)) h a Λ S H

/-- A choice of response function. -/
class Respond where
  cr : (h a Λ : ℝ) → FieldM → FieldV → FieldM

export Respond (cr)

/-- The reduced equation on the belt. -/
def solves (a Λ : ℝ) (S : FieldM) (H : FieldV) (g : FieldM) : Prop :=
  Set.EqOn (DeT.redDen Λ (vol g) g (Kerr.bl a) H) S belt

structure RawSol (a Λ : ℝ) (S : FieldM) (H : FieldV) (g : FieldM) : Prop where
  metric : ∀ x ∈ belt, IsMetricAt g x
  toric : ∀ x ∈ belt, ToricAt g x
  rev : ∀ x ∈ belt, ReversibleAt g x
  solves : solves a Λ S H g

section
variable [Respond]

/-- Properties of the response function, with cap ε and estimate constant C.

Here we only assert the equation and estimates on a belt; there will be
results about larger domains. The last clause uses that we have permitted
ourselves to return an answer for **arbitrary** small sources, including
ones constructed from a local edit of the solution: it asserts
compatibility with local editing. -/
structure RawWorks (α ε C h : ℝ) : Prop where
  zero : ∀ a : ℝ, |a| ≤ ε →
    Set.EqOn (cr h a 0 0 0) (Kerr.bl a) belt
  sol {a Λ : ℝ} {S : FieldM} {H : FieldV} :
    Allowed α ε h a Λ S H →
    RawSol a Λ S H (cr h a Λ S H)
  lip {a Λ Λ' d : ℝ} {S S' : FieldM} {H H' : FieldV} :
    Allowed α ε h a Λ S H → Allowed α ε h a Λ' S' H' →
    |Λ - Λ'| ≤ d → Y α h d (S - S') → Y1 α h d (H - H') →
    X α h (C*d) (cr h a Λ S H - cr h a Λ' S' H')
  gauge {a Λ d : ℝ} {S : FieldM} {H : FieldV} :
    Allowed α ε h a Λ S H →
    let g := cr h a Λ S H
    Y α h d (divDen g S) →
    X α h (C*d) (DeT.w g (Kerr.bl a) - H)
  edit {a Λ : ℝ} {S S' k : FieldM} {H H' : FieldV} :
    Allowed α ε h a Λ S H → Allowed α ε h a Λ S' H' →
    SourceM k → X α h ε k →
    solves a Λ S' H' (cr h a Λ S H + k) →
    Set.EqOn (cr h a Λ S' H') (cr h a Λ S H + k) belt

structure RawOK (h : ℝ) : Prop extends
    RawWorks 0.01 (h ^ (0.01 : ℝ)) (h ^ (-0.001 : ℝ)) h where
  pos : 0 < h
  lt_one : h < 1

end

class RawTheory [Respond] : Prop where
  eventually_ok : ∀ᶠ h in 𝓝[>] 0, RawOK h
  uniform {α : ℝ} : 0 < α → α ≤ 0.01 →
    ∃ ε > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, RawWorks α ε C h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
