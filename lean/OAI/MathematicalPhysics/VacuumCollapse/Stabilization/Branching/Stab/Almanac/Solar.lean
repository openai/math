module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Giant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac

open scoped Names

open_stabilization_methods

/-!
# Renewal checks and pricing for laser trials

Application of He (wave-packet renewal) and the laser low-norm estimates
(Hm). We start from a standard warm reference and have a whole possible
family of trials with critical geometry (`Weather`, shock and parametrix
hypotheses). We supply uniform renewal parameters within budget, and
price the machines at each trial.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Set Branching.Gear SmoothBranching.Gear Branching.Ha SmoothBranching.Ha SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {θ : Turf}

/-- Actual trial where we can run estimates. -/
structure Hot [Cusp.Engine] [Climate] (ω : Laser.Scale) (r : Rack)
    (τ : Take θ) (γ : ℕ) (s : Hy (Take θ)) : Prop where
  fix : Ev (s.P = τ.P ∧ s.scene = τ.scene ∧ s.damp = τ.damp ∧ s.k = 0)
  live : Ev (s.Live ⊤)
  ready : Ev (Ready γ ki s.u)
  iso : s.u ≲g[ω.poly, Iso 500001 univ] 1
  values (t : Hy ℝ) (x : Hy (V 3)) : ‖s.u t x‖ ≲ 1
  sensor (z : Hy (V 4)) : Ev (z ∈ τ.setup.locus) → ‖s.u.j1.uncurry z‖ ≲ 1
  weather : Weather θ τ.P τ.rates.κ τ.red τ.I r 0 s.I
  shock : Laser.ShockB ω univ ((clip γ).lc τ.scene τ.u).uncurry
    ((clip γ).lc s.scene s.u).uncurry
  core (p : V 4) : p 0 ∈ Icc 0 τ.P → sp p ∈ ki →
    Laser.Giant.Local ω p {x | rad (sp x) < 0.133}
      ((τ.scene.lc τ.u).uncurry p).a (s.scene.lc s.u).uncurry

/-- Use tiny `δ` for tolerance in describing the family `A`. -/
class SolarAPI [Cusp.Engine] [Climate] : Prop where
  reports {θ : Turf} {τ : Take θ} {r : Rack} {γ : ℕ}
      (h : τ.Tuned r) (hr : Ready γ ki τ.u)
      {ω : Laser.Scale} (A : Hy (ℝ → Set (Take θ)))
      (hA : ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[ω.poly] 1 →
        Ev (s ∈ A δ) → Hot ω r τ γ s) :
    ∃ p : Hy Props, Ev (p.γ = γ) ∧ Props.Slow ω.poly p ∧
      ∃ C : Hy ℝ, C ≲[ω.poly] 1 ∧
      ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[ω.poly] 1 → Ev (s ∈ A δ) →
        Ev (CheckB p s C) ∧ Report ω.poly p s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac
