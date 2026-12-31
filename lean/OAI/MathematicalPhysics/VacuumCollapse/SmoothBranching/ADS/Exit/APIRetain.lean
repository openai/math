module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece

/-!
# Exactness on retained sets

Interface for using approximate core solutions (ADd, ADS exit) to
build actual reflecting pieces. The calibration step only asks for
a negligible defect (see `Blend`). That's because an exterior approximation
may have had to be chopped off the far side of a tiny conformal-factor
threshold to set up the compact evolution.

On the kept part we need exactly vacuum. The hypothesis `Retain` says this
is available conditionally, on any retained compact set, above such a threshold,
that is past-complete down to the bottom in a pointwise short-path sense.
Note there is *no* condition on the boundary geometry of this compactum. We'll
be able to check the hypothesis e.g. by constraint propagation if the
artificial sources are gated off as soon as the conformal factor rises above
a threshold.

This way the position and regularity of the retained geometry needn't enter
the evolution or calibration hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Ultra
open scoped Topology

/-- Core vacuum equation in `μ` units, valid on a neighborhood. -/
def Rig.Vac (f : Rig) (μ : ℝ) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, Coord.ricci f.phys q = (-3 * μ^2) • f.phys q

/-- Hypothesis on a blend: vacuum after retention.
The conformal-factor threshold for this is negligible on the exit-depth scale. -/
def Retain (m : Model) (ρ : ℝ) (z : Depth) (f : Hy Rig) (μ : Hy ℝ) : Prop :=
  ∃ a : Hy ℝ, a ≺[z.large] 1 ∧
    Ev (0 < μ ∧ 0 < a ∧
      ∀ L : Set (V 4), IsCompact L →
        (∀ p ∈ L, p ∈ m.Room ρ ∧ 0 ≤ p 0 ∧ a ≤ f.Ω p) →
        (∀ p ∈ L, 0 < p 0 → ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice f.g).Causal U q p → q ∈ L) →
        ∀ p ∈ L, f.Vac μ p)

/-- Core wall convention. Used at strictly positive conformal factor, so the mark
field won't matter. -/
def Rig.wall (f : Rig) (μ : ℝ) : Wall (flat 4) where
  h := Lor.ofSlice f.g
  Ω p := f.Ω p / μ
  mark := Function.invFun cylMap

/-- Core piece, with all the bottom as entry. -/
def Rig.piece (f : Rig) (μ : ℝ) (L : Set (V 4)) : Piece where
  M := flat 4
  W := f.wall μ
  K := L
  E := {p ∈ L | p 0 = 0}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
