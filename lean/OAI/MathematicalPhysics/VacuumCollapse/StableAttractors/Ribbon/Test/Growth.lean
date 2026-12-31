module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Channels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Inputs for ribbon transport estimates

These separate the scalar focusing estimate from damping of the
constraint and pure gauge transports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

@[expose] public noncomputable section

open ER

variable {ι : Type} (T : Test ι)

/-- Axial hypotheses through the whole segment (and damping in the past tail).

`μ` is the integrating factor removing real scalar growth. `N` is the
pair of norms used in the damping estimate, in ambient coordinates. -/
structure Damping (g : ℋ Tube) (μ : ℋ (ℝ × ℝ → ℝ)) (N : ℋ (X 4 → Norms))
    (t₀ : ℝ) : Prop where
  rate : Ev (T.s.m * T.s.κ ≤ 2)
  future : ∃ t₁ : ℝ, Ev (T.hi ≤ t₁)
  scalar (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) : Ev
    (0 < μ z ∧ HasDerivAt (fun t => μ (z.1, t))
      (μ z * (g.focus T.s z - ((Quad.mkOf (g.A T.s)).L z).tr / 2)) z.2)
  growth (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    T.K.g.Dom (μ z * T.s.dt z.2) 1 ∧ T.K.g.Dom (1 : ℋ ℝ) (μ z * T.s.dt z.2)
  bounded (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    let x : ℋ (X 4) := axisPt z
    ordinary.Dom (g.host x) 1 ∧ ordinary.Dom (g.inv x) 1 ∧
    ordinary.Dom (g.base.a (g.emb x)) 1 ∧
    ordinary.Dom (g.base.frozen.C g.base.G (g.emb x)) 1 ∧
    ordinary.Dom (g.dj T.s x 0) 1 ∧
    ordinary.Dom (g.A T.s x 3 0)⁻¹ 1 ∧
    T.K.g.Dom (g.djFrame T.s x 0 0)⁻¹ 1 ∧ T.K.g.Dom (g.frm x) 1
  damp (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) (ht : Ev (z.2 ≤ t₀)) :
    Ev (let y := g.emb (axisPt z)
        CAt 1 N y ∧ g.base.frozen.Damped g.base.G N y ∧
        1/2 ≤ deriv (fun t => g.emb (axisPt (z.1, t)) 0) z.2)
  coercive (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) (ht : Ev (z.2 ≤ t₀)) (v : ℋ (X 4)) :
    let n : ℋ Norms := N (g.emb (axisPt z))
    T.K.g.Dom n 1 ∧
    T.K.g.Dom (‖v‖ ^ 2) (Raw.quad n.1 v) ∧ T.K.g.Dom (‖v‖ ^ 2) (Raw.quad n.2 v)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
