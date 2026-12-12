module

public import OAI.AlgebraicGeometry.ZilberPink.PinkDatum

/-!
# LegendreExistence targets: absolute irreducibility and instability

Two representation-theoretic tools for the domain arguments.
Work with rational matrix groups as in the statements.

Credits throughout the development as repository. In particular,
uses the OAI.NumberTheory.Transcendence.Groups library. See subsequent proof modules.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink

/-- Spanning and torus property of a linear representation. -/
structure FaithfulTensor (G : QGrp) : Prop where
  span : Submodule.span ℂ (Set.range fun g : G => g.val.val) = ⊤
  nonempty : Nonempty G.n
  fixed (T : Subgroup (GL G.n ℂ)) (le : T ≤ G.sub) (tor : IsTorus T) :
    ∃ v : G.n → ℂ, v ≠ 0 ∧ ∀ t ∈ T, t.val *ᵥ v = v

/-- Adjoint groups admit absolutely irreducible faithful representations
over the rationals with torus fixed vectors. -/
def FaithfulTensorExists : Prop :=
  ∀ G : QGrp, G.Conn → Reductive G.sub → Subgroup.center G.sub = ⊥ →
    ∃ (H : QGrp) (f : G.Hom H), Function.Bijective f ∧ FaithfulTensor H

/-- A rational parabolic cocharacter capturing all line stabilizers
on a given unstable rational line. Instability is input in the form of
an element scaling by a scalar of infinite order. -/
def InstabilityBound : Prop :=
  ∀ (G : QGrp), Reductive G.sub →
    ∀ {n : Type} [DecidableEq n] [Fintype n]
      (ρ : G →* GL n ℂ), Regular ρ → (∀ σ g, ρ (G.gal σ g) = twist σ (ρ g)) →
    ∀ v : n → ℂ, IsRationalPoint ℚ v → v ≠ 0 →
    (∃ (g : G) (a : ℂ), ¬ IsOfFinOrder a ∧ (ρ g).val *ᵥ v = a • v) →
      ∃ u : ℂˣ →* G,
        u ≠ 1 ∧ Regular u ∧ (∀ σ t, u (twist σ t) = G.gal σ (u t)) ∧
        ∀ h, (∃ b : ℂ, (ρ h).val *ᵥ v = b • v) →
          ∃ f : ℂ → G, Regular f ∧ ∀ t : ℂˣ, f t = u t * h * (u t)⁻¹

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
