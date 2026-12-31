module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open

/-!
# Layer verification

See also Sew.Defs (unwrapped torus chart), Layer.Basic (Eulerian
description). Interface to the proof that either the Direct or Dynamic
criteria in the chart suffice to return the layer to physical space,
including across the edges adjoining vacuum. We include derivative
costs: it suffices to have them only in chart coordinates on the film,
not on vacuum fields or on expensive charts following individual
particles. See `verify` in Sew.Witness for the result and Sew.Restore for
restoration of units.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Analysis.AsymptoticField
open scoped Matrix

section
variable [Scale]

section
open Vortex
variable {A D : ℝ}

theorem price_mem {v : Spot} :
    v ∈ priceDirs A D ↔ ‖v.1.1‖ ≤ D / A ∧ ‖v.1.2‖ ≤ A⁻¹ ∧ ‖v.2‖ ≤ A⁻¹ := by
  simp [priceDirs, and_assoc]

theorem price_zero (ha : 0 < A) (hd : 0 ≤ D) : (0 : Spot) ∈ priceDirs A D := by
  simp [price_mem, ha.le, div_nonneg hd]

end

/-- Costs in a torus chart. -/
structure SceneTag (A D : ℝ) (T : Trial) (p : 𝓡 × 𝓡) : Prop where
  large : 1 ≤ A
  pos : 0 < D
  jac : ∀ x, (p, x) ∈ T.film → A⁻¹ ≤ ‖T.J (p, x)‖
  lower : ∀ x, (p, x) ∈ T.film → A⁻¹ ≤ ‖T.strand (p, x)‖
  y : ∀ x, (p, x) ∈ T.film → JetBound (Vortex.priceDirs A D) T.Y (p, x) A
  vel : ∀ x, (p, x) ∈ T.film → JetBound (Vortex.priceDirs A D) T.V (p, x) A
  strand : ∀ x, (p, x) ∈ T.film → JetBound (Vortex.priceDirs A D) T.strand (p, x) A
  a : ∀ x, (p, x) ∈ T.film → JetBound (Vortex.priceDirs A D) (fun s => T.a (s.2 2)) (p, x) A
  cut : ∀ x, (p, x) ∈ T.film → JetBound (Vortex.priceDirs A D) (fun s => T.cut (s.2 2)) (p, x) A

/-- Correspondence between Eulerian and chart descriptions. -/
structure Painted (T : Trial) (L : Vortex) : Prop where
  vel : ∀ s ∈ T.film, T.H (T.place s) + L.b s.1 (T.Y s) = T.V s
  a : ∀ s ∈ T.film, (L s.1).a (T.Y s) = T.a (s.2 2)
  w : ∀ s ∈ T.film, (L s.1).W (T.Y s) = T.cut (s.2 2) • T.strand s
  closed : ∀ s ∈ T.film, T.ClosedAt s ↔ (L s.1).ω (T.Y s) = 0
  force : ∀ s ∈ T.film, (L s.1).force (T.Y s) = T.tension s
  bVac : ∀ s ∈ T.vacuum, L.b s.1 s.2 = T.bVac s
  zero : ∀ s ∈ T.vacuum, L s.1 s.2 = 0
  /-- Exterior derivative in the place chart. -/
  pull : ∀ {s}, s ∈ T.film → ∀ i j,
    (dirDerivWithin univ (ax i) T.Y s ⨯₃ dirDerivWithin univ (ax j) T.Y s) ⬝ᵥ (L s.1).ω (T.Y s) =
      dirDerivWithin univ (ax i) T.V s ⬝ᵥ dirDerivWithin univ (ax j) T.Y s -
      dirDerivWithin univ (ax j) T.V s ⬝ᵥ dirDerivWithin univ (ax i) T.Y s

/-- A trial realized in physical space, including the layer equations. -/
structure Physical (T : Trial) (L : Vortex) : Prop extends Painted T L, Scene T where
  baseRep : OpenRep T.base
  history : L.Historic T.base (Function.curry T.H) T.coeff
  price : ∀ ⦃A D : ℝ⦄, ∀ p ∈ T.base, SceneTag A D T p → L.Price (A ^ 1000) D p

/-- Exact identification for two charts read in the same units,
at a particular parameter value/time slice. It is enough that
chart images agree and the indicated observables correspond there.
No assumption on the two vacuum continuations. -/
structure Aligned (T T' : Trial) (p : 𝓡 × 𝓡) : Prop where
  left : p ∈ T.base
  right : p ∈ T'.base
  toRight : ∀ x, (p, x) ∈ T.film → ∃ y, (p, y) ∈ T'.film ∧
    T.Y (p, x) = T'.Y (p, y) ∧ T.V (p, x) = T'.V (p, y) ∧ T.a (x 2) = T'.a (y 2) ∧
    T.cut (x 2) • T.strand (p, x) = T'.cut (y 2) • T'.strand (p, y)
  toLeft : ∀ y, (p, y) ∈ T'.film → ∃ x, (p, x) ∈ T.film ∧ T.Y (p, x) = T'.Y (p, y)

theorem Aligned.wet {T T' : Trial} {p} (h : Aligned T T' p) {x} :
    (p, x) ∈ T.wet ↔ (p, x) ∈ T'.wet := by
  rw [Slab.mem_wet, Slab.mem_wet]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, he, -⟩ := h.toRight z hz
    exact ⟨y, hy, he.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact h.toLeft z hz

theorem Aligned.shell {T T' : Trial} {t μ} (h : Aligned T T' (t, μ)) :
    T.shell μ t = T'.shell μ t := Set.ext fun _ => h.wet

end

/-!
## Carrying the film in physical coordinates

In Paper II A4.10 and A6.6, film particles enjoy tame variational
bounds while staying particles in the film. The bounds are first
proved in the coordinates of the film chart, then transferred to
physical space using only first-derivative costs at the ends.

Here is the predicate used for the transfer in Witness.
-/

section
variable [Scale]

/-- Stable flow of `v` on particles in `S`; cost `C` for its linear
propagator (in norm). Invariance is two-sided. -/
def Carries (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (S : 𝓡 → Set AsymptoticVector3) (C : ℝ) : Prop :=
  ∀ ⦃s t⦄, uIcc s t ⊆ I → ∀ ⦃x⦄, x ∈ S s →
    ∃ y, CTraj v y (uIcc s t) ∧ y s = x ∧ (∀ r ∈ uIcc s t, y r ∈ S r) ∧
      LinStable (clin v y) s t C

end

/-!
## Restoring slot units at the Eulerian-to-label seam

Terminal coordinates are laboratory (not in the translating aperture frame).
The weight is dimensionless, force per unit coefficient dimensionless.
-/

open Slot

namespace Trial

variable [Scale] [Params]

def earlier (p : 𝓡 × 𝓡) : 𝓡 × 𝓡 :=
  (term p.1, p.2)

def label (s : Spot) : Spot :=
  (earlier s.1, s.2)

def lab (s : Spot) : Spot :=
  (earlier s.1, rStar⁻¹ • s.2)

/-- Promote from terminal to slot units. -/
def promote (T : Trial) : Trial where
  top := T.top
  levels := T.levels
  period := T.period
  base := earlier ⁻¹' T.base
  Y s := rStar • T.Y (label s)
  H s := vStar • T.H (lab s)
  bVac s := vStar • T.bVac (lab s)
  coeff p := vStar / hStar * T.coeff (earlier p)
  v s := hStar⁻¹ • T.v (label s)
  p s := vStar ^ 2 * T.p (label s)
  w s := T.w (label s)
  a := T.a
  cut := T.cut

end Trial

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
