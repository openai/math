module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Characteristic wave evolution on a truncated cone

A smooth-level realization theorem for prepared jets of quasilinear systems.
We only need to check an interior a priori bound (first derivatives in a
buffered nonlinear zone). Outside the cone the solved field can be locked to
the prepared one by allowing a forcing flat at scri; there is no smallness
condition on the prepared higher jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- Wave law and preparation. `B` principal, `G` lower source,
`c` buffer, `v` formal solution near scri. -/
structure ConeWave (E : Type) where
  B : V 4 → E → Mat 4 4
  G : V 4 → E → (Fin 4 → E) → E
  c : V 4 → ℝ
  v : V 4 → E

namespace ConeWave

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : ConeWave E)

def residual (u : V 4 → E) (z : V 4) : E :=
  wavePrincipal (W.B z (u z)) u z - W.G z (u z) (grad u z)

/-- Law globally smooth-sliced; preparation to infinite order; characteristic scri. -/
structure Good : Prop where
  sm_B (z : V 4) (hz : z 0 < topTime) (w) :
    ContDiffAt ℝ ∞ (fun p : V 4 × E => W.B p.1 p.2) (z, w)
  sm_G (z : V 4) (hz : z 0 < topTime) (w k) :
    ContDiffAt ℝ ∞ (fun p : V 4 × E × (Fin 4 → E) => W.G p.1 p.2.1 p.2.2) (z, w, k)
  sm_c (z : V 4) (hz : z 0 < topTime) : ContDiffAt ℝ ∞ W.c z
  sliced (z : V 4) (hz : z 0 < topTime) (w) : Sliced (W.B z w)⁻¹
  inactive (z : V 4) (hz : z 0 < topTime) (hc : W.c z ≠ 1) :
    (∀ w, W.B z w = W.B z 0) ∧
    (∀ w k w' k' (a : ℝ), W.G z (w + a • w') (k + a • k') = W.G z w k + a • W.G z w' k')
  sm_v (z) (hz : z ∈ scri) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ W.v y
  prep (z) (hz : z ∈ scri) (l) : pds l (W.residual W.v) z = 0
  null (z) (hz : z ∈ scri) :
    bil (W.B z (W.v z)) (eta 4 *ᵥ z) (eta 4 *ᵥ z) = 0

/-- Smooth solution through time `b` with prepared jets on the cone boundary. -/
structure Short (b : ℝ) (u : V 4 → E) : Prop where
  sm (z) (hz : z ∈ cone) (ht : z 0 ≤ b) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y
  eqn (z) (hz : z ∈ cone) (ht : z 0 ≤ b) (l) : pds l (W.residual u) z = 0
  trace (z) (hz : z ∈ scri) (ht : z 0 ≤ b) (l) : pds l u z = pds l W.v z

/-- The interior continuation criterion. -/
def Bound : Prop :=
  ∀ b ∈ Ioo 0 topTime, ∃ C : ℝ, ∀ b' ∈ Ioc 0 b, ∀ u, W.Short b' u →
    ∀ z ∈ cone, z 0 ≤ b' → W.c z ≠ 0 → ‖u z‖ ≤ C ∧ ‖grad u z‖ ≤ C

end ConeWave

class ConeWaveAPI : Prop where
  solve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : ConeWave E) (good : W.Good) (bound : W.Bound) :
    ∃ u, ∀ b ∈ Ioo 0 topTime, W.Short b u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
