module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear

/-!
# Off-shell tests for uniqueness and linearization

See TangencyAPI for results. Tests need only low regularity in the
hierarchy; we measure defects in the *true* (rather than
paradifferential) equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

variable {c : Config} (p : Play c)

/-- Residual measured in aligned coordinates; 'free' uses frozen
feedback settings from p, otherwise read from the actual field. -/
def defect (free : Bool) (q : Play c) : Tensor ℝ :=
  ((if free then p.frozen.F q.g else q.law.F q.g) - q.force) ∘ q.phi

/-- Corresponding linearized residual in lab coordinates. -/
def linDefect (free : Bool) (u : Feed ℝ) (x : Run c ℝ) :=
  (if free then p.frozen.linF p.g x.g else p.law.linF p.g x.g) - u.force

/-- A one-parameter family with slots exact; no wave assumption.
Used for linearization. -/
structure Test (I : Set ℝ) (u : Feed ℝ) (q : ℝ → Play c) : Prop where
  stage : ∀ᶠ r in 𝓝 0, (q r).toStage = p.toStage
  feed : ∀ᶠ r in 𝓝 0, (q r).feed = p.feed + r • u
  base : p.Same I p.path (q 0).path
  slots (t) : t ∈ I → CAt (6*c.W : ℕ) (fun a => (q a.1).slots a.2) (0, t)
  field (y) : y ∈ p.lab I → CAt (6*c.W : ℕ) (fun a => (q a.1).g a.2) (0, y)
  exact : ∀ᶠ r in 𝓝 0, ∀ t ∈ I, HasDerivAt (q r).slots ((q r).velocity t) t

/-- Candidate tangent vector, metric variation taken in lab coordinates. -/
def dot (q : ℝ → Play c) : Run c ℝ :=
  (fun y => deriv (fun r => (q r).g y) 0, fun t => deriv (fun r => (q r).slots t) 0)

/-- What we require of tangents. Derivatives apply to named variables,
without any assumptions on regularity as maps into function spaces. -/
structure Tangency (free : Bool) (I : Set ℝ) (u : Feed ℝ) (q : ℝ → Play c) : Prop where
  reg : p.Reg I (5*c.W) (dot q)
  slots (t) : t ∈ I → HasDerivAt (dot q).slots (p.linVelocity u (dot q) t) t
  defect (y) : y ∈ p.slab I → HasDerivAt (fun r => p.defect free (q r) y)
      (p.linDefect free u (dot q) (p.phi y)) 0
  field (y) : y ∈ p.slab I → HasDerivAt (fun r => (q r).G y) (p.linG (dot q) y) 0
  snap (t) : t ∈ I → ∀ x ∈ p.slice t,
      HasDerivAt (fun r => ((q r).snap t).pair x) ((p.linSnap u (dot q) t).pair x) 0
  zd (t) : t ∈ I → HasDerivAt (fun r => (q r).slots t) ((dot q).slots t) 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
