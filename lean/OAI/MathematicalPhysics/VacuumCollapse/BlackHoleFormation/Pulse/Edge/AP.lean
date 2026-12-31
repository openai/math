module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Front propagation on AP slabs

Explicit speed Hamiltonian in terms of the AP fields in (possibly stretched)
affine-polar gauge. Radial variable for fronts: the affine parameter r=1/w
(increasing outwards). Time variable: v.

For a front with local angular differential p, H is the outgoing speed, i.e.
the time derivative that makes dr − p·dn − H dv null. At e=1 this is a
statement about a nondegenerate conformal metric. The expression is designed
also to pass to the limit of an infinitely short pulse, with v the stretched
variable through the pulse and angular scale e=0.

The speed can be computed using any spin lift of the angle, under the spin
equivariance assumptions. For stability under perturbations, we actually
blend two such local formulas smoothly: this way, smoothness properties
go through independently of the assumptions (e.g., we may need to evaluate
at nearby parameters to obtain convergence, without assuming equivariance
there).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped ComplexConjugate
open AP

/-- Row for the graph conormal. -/
def cov (e r : ℝ) (u : Q) (p : V 3) (h : ℝ) : Row :=
  quad (-h) (-e * conj (dyad u p)) (-e * dyad u p) (- (r ^ 2))

/-- Expression solving nullity of the conormal. -/
def speed (e L : ℝ) (s : State) (r : ℝ) (u : Q) (p : V 3) : ℝ :=
  let α := cov e r u p 0
  L * ((pair α (s.Y r⁻¹ L)).re + r⁻¹ ^ 2 * Complex.normSq (pair α (s.Z r⁻¹)))

/-- Smooth average over two angular lifts. On each support the corresponding
lift represents that angle. They are kept nonzero elsewhere as well. -/
def mix (n : V 3) (f : Q → ℝ) : ℝ :=
  let bump (x : ℝ) := Real.smoothTransition (-2*x-1)
  let χ := Real.smoothTransition (n 0 + 1/2)
  let z : ℂ := ⟨n 1, n 2⟩
  χ * f ((1 + n 0 + bump (n 0) : ℝ), z) +
    (1-χ) * f (conj z, (1 - n 0 + bump (-n 0) : ℝ))

def tang (n p : V 3) : V 3 := p - (hat n ⬝ᵥ p) • hat n

theorem tang_add (n p : V 3) (c : ℝ) : tang n (p + c • n) = tang n p := by
  have h : hat n ⬝ᵥ n = rad n :=
    calc
      _ = hat n ⬝ᵥ (rad n • hat n) := by rw [rad_smul_hat]
      _ = rad n := by rw [dotProduct_smul, rad_eq_one.mp (rad_hat n), smul_eq_mul, mul_one]
  unfold tang
  rw [dotProduct_add, dotProduct_smul, h, add_smul, smul_assoc, rad_smul_hat]
  abel

/-- AP speed Hamiltonian. -/
def engine (e : ℝ) (L : Pt → ℝ) (s : Pt → State) : Ham where
  val
    | (v,n,r,p) =>
      mix (hat n) fun u =>
        let z := ((v,r⁻¹),u)
        speed e (L z) (s z) r u (tang n p)
  invariant := by
    intro v n r p c
    dsimp only
    rw [tang_add]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
