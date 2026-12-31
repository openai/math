module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleMean
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far

/-!
# Regular profiles, away from the red and the interaction events

Here is the unscaled WKB information produced by both expansions (interior
and exterior). All profile fields are **absolute** and in ambient coordinates;
a single profile `r` can certify a field on an entire region. The phase of the
profile is only used inside ray lanes. On approach to an interaction or to
the red, scaled information is needed instead.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next GlobalK
open scoped Real
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

def rays (K : Key) (w : ℝ) : Set (V 4) :=
  {x | x ∈ K.fleet.lanes ∧ K.fleet.size (K.fleet.label x) < w}

def spine (K : Key) : Set (V 4) :=
  {x | x ∈ K.fleet.lanes ∧ K.fleet.label x = 0}

def Circular (A : ℝ → Ten ℝ) : Prop :=
  Function.Periodic A (2 * π) ∧ circleMean A = 0

/-- Negligible to every jet order. -/
def FadesAt {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ω : Scale) (f : Hy (X → E)) (x : Hy X) : Prop :=
  ∀ n : ℕ, Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺[ω.poly] 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular-site profile estimates in the halo of `y`. -/
structure At (K : Key) (F : WJ.QForm E SymIx) (p : Hy (V 4 → E)) (u : Hy TenField)
    (r : Hy Rep) (y : V 4) (x : Hy (V 4)) : Prop where
  slow : AllJetAt K.ω.sub (K.ω.a ^ 2) (r.g - K.base) x
  phase : y ∈ rays K 9 → AllJetAt K.ω.sub K.ω.a (r.φ - K.fleet.phase) x
  amp : ∀ t : Hy ℝ, AllJetAt K.ω.sub K.ω.a r.amp (x, t)
  circular : Ev (∀ᶠ x' in 𝓝 x, Circular (fun t => r.amp (x', t)))
  support : y ∉ spine K → Ev (∀ᶠ x' in 𝓝 x, ∀ t : ℝ, r.amp (x', t) = 0)
  del : ∀ t : Hy ℝ, FadesAt K.ω (r.defect F K.ω.K p).1 (x, t)
  eik : y ∈ rays K 9 → FadesAt K.ω (r.defect F K.ω.K p).2 x
  eval : FadesAt K.ω (u - r.eval K.ω.K) x

def Regular (K : Key) (F : WJ.QForm E SymIx) (p : Hy (V 4 → E)) (u : Hy TenField)
    (r : Hy Rep) (y : V 4) : Prop :=
  ∀ x : Hy (V 4), Near (𝓝 y) x → At K F p u r y x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
