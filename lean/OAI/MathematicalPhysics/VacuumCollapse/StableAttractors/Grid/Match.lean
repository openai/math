module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Decor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControl

/-!
# Compatibility of a PDO plan and tile decomposition in powers

Here the tile resolution is frequency-independent, and no larger than
the spatial derivative scale of the plan. The PDO calculus thus
controls the windows themselves. We test symbol support by a whole box
over the tile frequency. We can freeze symbols with little variation
over that box.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open Torus PDO

variable {d : ℕ}

/-- Regime for tile PDO compatibility. The frequency floor is polynomial
of positive exponent. -/
structure Matches (K : Scale) (g : ℋ (Grid d)) (P : Plan d) : Prop where
  gauge : P.g = K.g
  growth : ∃ r : ℝ, 0 < r ∧ K.Mag r P.R
  fine (i : Fin d) : K.g.Dom (g.res i) (P.R ^ P.δ i)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small spatial variation. For freezing to error size `K^p` we assume the
absolute variation has this size, along with a condition on the PDO gain.
No hypotheses about e.g. cancellation, nor special variation conditions
on derivatives, beyond the PDO estimates. -/
def Still (K : Scale) (g : ℋ (Grid d)) (a : ℋ (Symb d E)) (p : ℝ) : Prop :=
  ∀ (c : ℋ g.Cell) (x ξ : ℋ (X d)), Ev (x ∈ g.box (g.center c) 1) →
    K.Bd p (a (x, ξ) - a (g.center c, ξ))

/-- A set of quiet tiles for a symbol: it is flat (PDO sense) at
tile frequency, in a spatial box of radius two cell widths. -/
def Quiet (g : ℋ (Grid d)) (P : Plan d) (a : ℋ (Symb d E)) (A : ℋ (Set g.Idx)) : Prop :=
  ∀ (t : ℋ g.Idx), Ev (t ∈ A) → ∀ x : ℋ (X d), Ev (x ∈ g.box (g.center t.1) 2) →
    P.Flat a (x, lat t.2)

end

variable {ι κ : Type}

/-- Packed operator. -/
def sandwich (g : Grid d) [Fintype κ] (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) :=
  g.packV ∘ opM τ a ∘ g.unpackV

/-- Tile projection. -/
def project (g : Grid d) (v : ι → g.Coeff) : ι → g.Coeff :=
  g.packV (g.unpackV v)

variable [Fintype ι] [Fintype κ]

/-- Tile operator has negligible leakage from or to a set.
Negligible operator to all orders (frequency tails included). -/
structure Leak (K : Scale) (g : ℋ (Grid d)) (A : ℋ (Set g.Idx))
    (f : ℋ ((κ → g.Coeff) → ι → g.Coeff)) : Prop where
  left (s t : ℝ) : K.NeglOp (g.scale.pi κ) s (g.scale.pi ι) t (g.maskV A ∘ f)
  right (s t : ℝ) : K.NeglOp (g.scale.pi κ) s (g.scale.pi ι) t (f ∘ g.maskV A)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
