module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.ShootAPI

/-!
Interface for chamber I: shooting a timelike emitter arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Emitter SmoothBranching.Slope Set Filter Topology

/-- Emitter track starting at cylinder time `a`. After scaling out the
period-by-period exponential decay, its physical clock per window
tends to that of the red ray times the constant `D`. -/
structure Strong (p : Profile) (s : Station p) (g : MatField)
    (a : ℝ) (massive : Bool) (D : ℝ) (T : Track) : Prop
    extends Tracks p s g massive T where
  start : T.t₀ = a
  inside : ∀ t ∈ T.dom, (T.η t).1 ∈ interior p.D
  tends : ∀ u ∈ uIcc 0 p.P,
    Tendsto (fun x : ℕ × ℝ =>
      (T.speed (p.a x.1 + x.2) / s.θ ^ x.1,
       (T.param (p.a x.1 + x.2) - T.param (p.a x.1)) / s.θ ^ x.1))
      (atTop ×ˢ 𝓝 u)
      (𝓝 (D * theta s.g 0 s.z u, D * aff s.g 0 s.z u))

def launch (T : Track) : V 4 × V 4 :=
  (T.pos T.t₀, T.vel T.t₀)

class ArcAPI : Prop where
  /-- Given the normalization `D` of the null emitter's affine clock,
  also get an arc whose asymptotic clock rates differ from its rate by
  the factor `exp(-z)`. In particular we can use `0 ≤ z ≤ log 2`. -/
  shoot {ρ : ℝ} {p : Profile} {s : Station p} {g : MatField}
      (h : Refined ρ p s g) {D : ℝ} (hD : 0 < D) (t : ℝ) :
    ∃ a ≥ t, ∃ (N : Track) (arc : ℝ → Track),
      Strong p s g a false D N ∧
      (∀ z ∈ Ioo (-1) 2, Strong p s g a true (D * Real.exp (-z)) (arc z)) ∧
      InjOn (launch ∘ arc) (Ioo (-1) 2) ∧
      (∀ z ∈ Ioo (-1) 2, ContDiffAt ℝ 1 (launch ∘ arc) z ∧ deriv (launch ∘ arc) z ≠ 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
