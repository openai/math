module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry

/-!
# Local inputs for the far construction

This file is a cutset in proving `FarAPI`. It asks for a candidate on an angular
patch. We need not furnish propagation all the way from gate to Scri in a patch;
it suffices here to give strictly local propagation across a suitably spacelike
cut. We also ask for two local identities in DN gauge, for trace transport and
evolution along Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

open scoped ContDiff

structure LocalVac (k : ℕ) (K : V 4 → Mat 4 4) (z : V 4) : Prop where
  cd : ContDiffAt ℝ k K z
  shape : ∀ᶠ z' in 𝓝 z, Shape (K z') (z' 0)
  vacuum : ∀ᶠ z' in 𝓝 z, Coord.ricci (physLoc K) z' = 0

structure RefPatch (k : ℕ) (K : V 4 → Mat 4 4) (Ymax T : ℝ) : Prop where
  cd : ∀ z : V 4, z 0 ∈ Ico 0 Ymax → z 1 < T → ‖sp (sp z)‖ < 8 → ContDiffAt ℝ k K z
  shape : ∀ z : V 4, z 0 ∈ Ico 0 Ymax → z 1 < T → ‖sp (sp z)‖ < 8 → Shape (K z) (z 0)
  vacuum : ∀ z : V 4, z 0 ∈ Ioo 0 Ymax → z 1 < T → ‖sp (sp z)‖ < 8 →
    Coord.ricci (physLoc K) z = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ z : V 4, z 0 ∈ Ico 0 Ymax → z 1 < T →
    ‖sp (sp z)‖ < 8 → RefBoundsAt k K z C

structure GatePatch (k : ℕ) (d : Bool) (K₀ K : V 4 → Mat 4 4) (G T δ : ℝ) : Prop where
  vac : ∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 → LocalVac k K z
  error : ∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
    jnorm k (K - K₀) z ≤ δ * wt d (z 1)

structure PatchError (k : ℕ) (d : Bool) (K₀ K : V 4 → Mat 4 4) (z : V 4) (e : ℝ) : Prop
    extends FarError k K₀ K z e where
  strong : d = true → √(z 0) * ‖pd 0 (pd 0 K) z - pd 0 (pd 0 K₀) z‖ ≤ e

def patch (G T : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Ioc 0 G ∧ z 1 < T ∧ ‖sp (sp z)‖ < 6}

def angGrad (H : V 4 → ℝ) (z : V 4) : V 2 := fun i => pd i.succ.succ H z

/-- A margin condition on a level surface. With `R` large enough and
a priori bounds on the metric, this condition is sufficient for
spacelikeness (and for positivity of principal symbol). -/
structure CutMargin (R : ℝ) (m : Mat 4 4) (H : V 4 → ℝ) (z : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ H z
  out : R * √(z 0) * ‖angGrad H z‖ < -(z 0) * pd 0 H z
  inc : R * √(z 0) * ‖angGrad H z‖ < fderiv ℝ H z (nvec (z 0) (bsh m))

/-- Candidate solution in an angular patch. `S` here is a fixed compact set
of metrics for the application of the local propagation lemma.
The point predicate `good` records physicality of an underlying system solution.
It holds initially, propagates forward, and implies the key estimates. -/
structure Candidate (S : Set (Mat 4 4)) (R : ℝ) (k : ℕ) (d : Bool)
    (K₀ Kg K : V 4 → Mat 4 4) (G T ε : ℝ) (good : V 4 → Prop) : Prop where
  close : ∀ z ∈ patch G T, ‖K z - K₀ z‖ ≤ ε * wt d (z 1)
  shift : ∀ z ∈ patch G T, ‖bsh (K z) - bsh (K₀ z)‖ ≤ ε * wt d (z 1)
  isOpen : IsOpen {z | good z}
  initial : ∀ z ∈ patch G T, z 0 = G → good z ∧ K =ᶠ[𝓝 z] Kg
  vac : ∀ z ∈ patch G T, good z → LocalVac (k + 5) K z
  error : ∀ z ∈ patch G T, good z → PatchError k d K₀ K z (ε * wt d (z 1))
  propagate : ∀ z ∈ patch G T, K z ∈ S → ∀ H, CutMargin R (K z) H z →
    (∀ᶠ w in 𝓝 z, H w < H z → good w) → good z

structure PatchStep (S : Set (Mat 4 4)) (R : ℝ) : Prop where
  unique {K K' : V 4 → Mat 4 4} {z : V 4} {H : V 4 → ℝ} :
    z 0 ∈ Ioc 0 1 → LocalVac 100 K z → LocalVac 100 K' z →
    K z ∈ S → CutMargin R (K z) H z →
    (∀ᶠ w in 𝓝 z, H w < H z → K w = K' w) → K =ᶠ[𝓝 z] K'
  candidate {k : ℕ} (d : Bool) {K₀ : V 4 → Mat 4 4} {G Ymax T T' ε : ℝ} :
    100 ≤ k → 0 < G → G ≤ 1 → G < Ymax → T' < T → 0 < ε →
    RefPatch (k + 100) K₀ Ymax T →
    ∃ δ : ℝ, 0 < δ ∧ ∀ Kg, GatePatch (k + 100) d K₀ Kg G T δ →
      ∃ K good, Candidate S R k d K₀ Kg K G T' ε good

class PatchAPI : Prop where
  speed {S : Set (Mat 4 4)} :
    IsCompact S → (∀ m ∈ S, 0 < (σ m).det ∧ 0 < f m) →
    ∃ R : ℝ, 0 < R ∧ PatchStep S R

class TransportAPI : Prop where
  lie_eq {K : V 4 → Mat 4 4} {z : V 4} :
    0 < z 0 → LocalVac 10 K z → ∀ v w,
    lie K z v w = z 0 * (bil (σ (pd 0 K z)) v w - 2 * f (K z) * bil (Saa K z) v w)
  trace_eq {K : V 4 → Mat 4 4} {z : V 4} :
    0 < z 0 → LocalVac 10 K z →
    fderiv ℝ (trS K) z (nvec (z 0) (bsh (K z))) =
      z 0 * f (K z) * (((σ (K z))⁻¹ * Saa K z) ^ 2).trace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
