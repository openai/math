module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RestrictedWeights

/-!
# PointedDomain representations and mixed Hodge structures

Interface. We will use this construction under a rational-weight
hypothesis, including for Jacobi atoms. Assume the weight cocharacter
at some point is rational, stronger than requiring rationality mod W.
Note the inversion to match conventions.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MHS API. -/
class HodgeRealization : Prop where
  mhs {m : PointedDomain} {n : Type} [Fintype n] [DecidableEq n]
      (ρ : m.P.Rep n) (x₀ : m.dom)
      (hw : ∀ σ t, m.h x₀ (twist σ t, twist σ t) = m.P.gal σ (m.h x₀ (t,t))) :
    ∃ M : m.dom → MHS n,
      (∀ x t, (M x).action t = ρ.rep (m.h x t⁻¹)) ∧
      (∀ x, (M x).F = ((m.h x).map ρ).F) ∧
      (∀ x, (M x).W = ((m.h x₀).map ρ).hue.W) ∧
      (∀ x, ∃ a, Tendsto (fun t => ρ.rep (m.h x₀ (t,t)) * (M x).action (t,t))
        (comap Units.val (𝓝 0)) (𝓝 a))
