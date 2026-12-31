module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Paneitz

/-!
# Matching TT parameter at spatial infinity

Cf. II (npmatch). The parameter is computed in a rest sky:
the frame where the angular integrated flux has zero dipole.
We certify **zero** TT parameter there. We spell out the frame,
the monopole and dipole conditions, the match equation,
and vanishing for *any* smooth potential solving that equation.

For `RestSky`, `F` sends outward sky directions N (in the rest frame)
to outward sky directions F(N) (in the marking). Thus for time u
(negative advanced time) in the rest frame, `K` the conformal
factor: marked time t = K(N)u. In the rest frame the memory is
therefore F*memory/K, energy K³(energy ∘ F).
This convention permits orthogonal changes of spatial axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open SmoothBranching.NP.Alt SmoothBranching.NP.Alt.Sphere
open scoped Matrix

structure RestSky where
  F : V 3 → V 3
  K : V 3 → ℝ
  α : V 3 → ℝ

namespace RestSky
variable (R : RestSky)

def Uses (G : Mat 4 4) : Prop :=
  ∀ N ∈ News.sky, G *ᵥ ray N = (R.K N)⁻¹ • ray (R.F N)

structure Good : Prop where
  diffeo : News.SkyDiffeo R.F
  pos (N) : N ∈ News.sky → 0 < R.K N
  frame : ∃ A : Mat 4 4, pull (eta 4) A = eta 4 ∧ R.Uses A
  smooth : Sm R.α

def jac (N : V 3) : Mat 3 3 :=
  jacmat R.F N * (1 - Matrix.vecMulVec N N)

def memory (f : News) (N : V 3) : Mat 3 3 :=
  (R.K N)⁻¹ • ((R.jac N)ᵀ * f.memory (R.F N) * R.jac N)

def energy (f : News) (N : V 3) : ℝ :=
  R.K N ^ 3 * f.energy (R.F N)

def Equation (f : News) (m : ℝ) (β : V 3 → ℝ) : Prop :=
  ∀ N ∈ News.sky, R.energy f N + 1/4 * dd (HH β) N = m

structure Matches (f : News) (m : ℝ) : Prop where
  good : R.Good
  /-- Zero dipole and average m (on continuous functions `Sphere.M` is average). -/
  moments : ContinuousOn (R.energy f) News.sky ∧ mom (R.energy f) = tx m 0
  equation : R.Equation f m R.α
  zero (β) : Sm β → R.Equation f m β → ∀ N ∈ News.sky, R.memory f N = HH β N

/-- At a fixed marking direction the energy varies exactly as a positive
multiple of the mass. -/
theorem Matches.change {R : RestSky} {f g : News} {m m' : ℝ}
    (h : R.Matches f m) (h' : R.Matches g m') {N} (hN : N ∈ News.sky) :
    R.K N ^ 3 * (f.energy (R.F N) - g.energy (R.F N)) = m - m' := by
  rw [← h.equation N hN, ← h'.equation N hN, add_sub_add_right_eq_sub, mul_sub]
  rfl

end RestSky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
