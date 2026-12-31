module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps

/-!
# Properties of the slab solution

* `Active`: scaled Sobolev bounds.
* `Profile`: also dyadwise pointwise bounds.
* `Solution`: a trajectory satisfying the exact analytic equation and profile.
* `Moments`: stability of short straight segment averages of normalized
  readings and products thereof (Rf9.1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Set

variable {I : Type} {X : Indices}

section

variable [Freq]
local notation "N" => Freq.N

/-- Frequency upper bound in scaled Sobolev norms. -/
def Active (w : Hy (FSeq 3 I)) : Prop :=
  ∀ j : ℕ, OBall subpow (vsob j) w (N ^ j)

structure Profile (w : Hy (FSeq 3 I)) : Prop where
  active : Active w
  peak (p : Hy ℝ) : Dyad p → Peak subpow (lpBand p w) (p / N)

structure Solution (s : Hy (Sys I X)) (u : Hy (ℝ → FSeq 3 I)) : Prop where
  real : Ev (∀ t ∈ Icc 0 1, vflipConj (u t) = u t)
  profile (t : Hy ℝ) : Ev (t ∈ Icc 0 1) → Profile (u t)
  deriv : Ev (PathDerivOn (Icc 0 1) u (fun t => s.F t (u t)))

end

namespace Short

local notation "Z" => V 4

def domain : Set Z := { z | z 0 ∈ Icc (0 : ℝ) 1 }

def legal (z v : Z) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, z + t • v ∈ domain

def avg (f : Z → ℝ) (z v : Z) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (z + t • v)

section

variable [Freq]
local notation "N" => Freq.N

/-- Compare two short segments, the second a translate of the first.
`d` is a relative offset for measuring the second factor in an average. -/
structure Test (σ : Hy ℝ) (z z' v d : Hy Z) : Prop where
  long : 1 ≺ₛ N * ‖v‖
  len : Ev (N * ‖v‖ ≤ σ)
  offset : Ev (N * ‖d‖ ≤ σ)
  near : Ev (‖z' - z‖ ≤ N ^ (-0.05 : ℝ))
  here : Ev (legal z v)
  there : Ev (legal z' v)
  here' : Ev (legal (z + d) v)
  there' : Ev (legal (z' + d) v)

structure Signal (f : Hy (Z → ℝ)) : Prop where
  cont : Ev (ContinuousOn f domain)
  bound (z : Hy Z) : Ev (z ∈ domain) → f z ≲ₛ 1

def Stable (σ : Hy ℝ) (f : Hy (Z → ℝ)) : Prop :=
  ∀ ⦃z z' v : Hy Z⦄, Test σ z z' v 0 → avg f z' v - avg f z v ≺ₛ 1

def Pair (σ : Hy ℝ) (f g : Hy (Z → ℝ)) : Prop :=
  ∀ ⦃z z' v d : Hy Z⦄, Test σ z z' v d →
    avg (fun x => f x * g (x + d)) z' v - avg (fun x => f x * g (x + d)) z v ≺ₛ 1

structure Quality {J : Type} (σ : Hy ℝ) (f : Hy (J → Z → ℝ)) : Prop where
  signal (j : J) : Signal (f j)
  single (j : J) : Stable σ (f j)
  pair (i j : J) : Pair σ (f i) (f j)

end
end Short

/-- Read the low and order-zero slots, rescaling the former. -/
def Sys.readout (s : Sys I X) (N : ℝ) (u : ℝ → FSeq 3 I) : X.L ⊕ X.U₀ → V 4 → ℝ
  | .inl i, x => N * (s.L.read (x 0) (u (x 0)) (sp x) i).re
  | .inr i, x => (s.U₀.read (x 0) (u (x 0)) (sp x) i).re

def Moments [Freq] (s : Hy (Sys I X)) (u : Hy (ℝ → FSeq 3 I)) : Prop :=
  ∃ σ : Hy ℝ, Ev (0 < σ) ∧ 1 ≺ₛ σ ∧ Short.Quality σ (s.readout Freq.N u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
