module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# A null cylinder up to its end

For the horizon assertion in Theorem A (see Am2). We ask for an actual
product parametrization, including the cut on Scri. As usual in this
project the surfaces live in an ambient four-manifold that can include
points at infinity. The sphere labels are transported: fixing the label
gives a generator. Here "generator" refers simply to a curve ruling the
hypersurface in its null direction. One label is distinguished.

The immersion, causal and orthogonality fields together say that the
tangent hyperplane is null and that the longitudinal velocity spans its
null line. In particular, in Lorentz signature, the transverse spherical
sections are spacelike. This condition is phrased using the metric which
extends to the cut; on the physical part the physical metric is conformal
to it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Topology
open scoped Matrix ContDiff

/-- Parametrization data, with parameter `t ≤ 1` longitudinal and sphere
transverse; `t = 1` for the final cut. -/
structure Cylinder (N : Mfd 4) where
  e : ℝ × sph 2 → N
  star : sph 2

namespace Cylinder

def domain : Set (ℝ × sph 2) := {p | p.1 ≤ 1}

variable {N : Mfd 4} (c : Cylinder N)

/-- The cylinder including its final cut (no affine completeness is meant here). -/
def complete : Set N := c.e '' domain

/-- The physical part. -/
def image : Set N := c.e '' {p | p.1 < 1}

/-- The physical part, omitting one entire generator. -/
def good : Set N := c.e '' {p | p.1 < 1 ∧ p.2 ≠ c.star}

/-- Generator velocity. -/
def vel (t : ℝ) (θ : sph 2) : V 4 := SmoothBranching.vel N (fun s => c.e (s, θ)) t

/-- The cylinder (including the cut) is embedded and null with ruling
`t ↦ e (t, θ)`. Its (nonvanishing, by immersion) velocity
is future causal and orthogonal to the cylinder.
Higher regularity in the physical part.
-/
structure IsNull (h : Lor N) (k : ℕ) : Prop where
  embedding : IsEmbedding (domain.domRestrict c.e)
  cd : ∀ p ∈ domain, CdAt (line ×ᵐ sph 2) N 1 c.e p
  regular : ∀ p, p.1 < 1 → CdAt (line ×ᵐ sph 2) N k c.e p
  smooth : ∀ p, p.1 < 1 → p.2 ≠ c.star → CdAt (line ×ᵐ sph 2) N ∞ c.e p
  immersion : ∀ p ∈ domain, Function.Injective (jac (line ×ᵐ sph 2) N c.e p).mulVec
  causal : ∀ p ∈ domain, h.causal (c.e p) (c.vel p.1 p.2)
  orthogonal : ∀ p ∈ domain, ∀ v,
    bil (h.mat (c.e p)) (c.vel p.1 p.2) (jac (line ×ᵐ sph 2) N c.e p *ᵥ v) = 0

/-- Meets a final cut transversely in the completion `D` with defining
function `Ω`. Also records exactly what is added to the physical cylinder
by taking closure in `D`. -/
structure NullEnd (Ω : N → ℝ) (D cut : Set N) : Prop where
  end_eq : range (fun θ => c.e (1, θ)) = cut
  closure_eq : D ∩ closure c.image = c.complete
  transverse : ∀ θ, (jac N line Ω (c.e (1, θ)) *ᵥ c.vel 1 θ) 0 < 0

end Cylinder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
