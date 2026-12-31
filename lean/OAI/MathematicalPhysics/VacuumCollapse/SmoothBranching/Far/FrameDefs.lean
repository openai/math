module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Profile
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# The far strip: local frame and packing conventions

A packing turns a DN solution with a parallel screen frame into a solution
of the profile PDE; the DN solution can be read off from the state by a
pointwise calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-- Orthonormal frame in screen. `E a i` is the ith component of frame vector a. -/
def Ortho (m : Mat 4 4) (E : Mat 2 2) := E * σ m * Eᵀ = 1

/-- Frame parallel for projected connection. -/
def Parallel (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) :=
  pd 0 E z = (-1/2 : ℝ) • (E z * pd 0 (σ ∘ K) z * (σ (K z))⁻¹)

/-- DN solution with frame. -/
structure Framed (k : ℕ) (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) : Prop
    extends LocalVac k K z where
  cd_frame : ContDiffAt ℝ k E z
  ortho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)
  parallel : ∀ᶠ w in 𝓝 z, Parallel K E w

namespace Ortho
open Matrix

variable {m : Mat 4 4} {e : Mat 2 2}

theorem det_ne (h : Ortho m e) : e.det ≠ 0 := by
  intro hh
  have := congrArg Matrix.det h
  simp [det_mul, hh] at this

theorem mul_one (h : Ortho m e) : eᵀ * e * σ m = 1 := by
  rw [mul_assoc]
  exact mul_eq_one_comm.mp h

theorem sigma (h : Ortho m e) : σ m = (eᵀ * e)⁻¹ :=
  (Matrix.inv_eq_right_inv h.mul_one).symm

theorem inv_sigma (h : Ortho m e) : (σ m)⁻¹ = eᵀ * e :=
  Matrix.inv_eq_left_inv h.mul_one

end Ortho

abbrev Packing (ι : Type) :=
  (V 4 → Mat 4 4) → (V 4 → Mat 2 2) → (V 4 → ι → ℝ)

namespace Profile

variable {ι : Type} (P : Profile ι)

/-- The state records enough slots to determine metric and frame pointwise. -/
structure Records (x : ι → ℝ) (m : Mat 4 4) (E : Mat 2 2) : Prop where
  frame (a i : Fin 2) : x (P.EIx a i) = E a i
  shift (i : Fin 2) : x (P.bIx i) = bsh m i
  lapse : x P.FIx = Real.log (f m)

variable [Fintype ι]

/-- Interface for the passage to the profile PDE. -/
structure Supports (pack : Packing ι) : Prop where
  congr {K K' : V 4 → Mat 4 4} {E E' : V 4 → Mat 2 2} {z : V 4} :
    K =ᶠ[𝓝 z] K' → E =ᶠ[𝓝 z] E' → pack K E z = pack K' E' z
  physical {K : V 4 → Mat 4 4} {E : V 4 → Mat 2 2} {z : V 4} :
    0 < z 0 → Framed 5 K E z →
    ContDiffAt ℝ 1 (pack K E) z ∧ P.At (pack K E) z ∧ P.Records (pack K E z) (K z) (E z)

end Profile

variable {k j : ℕ} {K : V 4 → Mat 4 4} {E : V 4 → Mat 2 2} {z : V 4}

theorem LocalVac.of_le (h : LocalVac k K z) (hj : j ≤ k) : LocalVac j K z :=
  ⟨h.cd.of_le (by exact_mod_cast hj), h.shape, h.vacuum⟩

theorem LocalVac.eventually (h : LocalVac k K z) : ∀ᶠ w in 𝓝 z, LocalVac k K w := by
  filter_upwards [h.cd.eventually (by simp), h.shape.eventually_nhds,
    h.vacuum.eventually_nhds] with w h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem Framed.of_le (h : Framed k K E z) (hj : j ≤ k) : Framed j K E z :=
  ⟨h.toLocalVac.of_le hj, h.cd_frame.of_le (by exact_mod_cast hj), h.ortho, h.parallel⟩

theorem Framed.eventually (h : Framed k K E z) : ∀ᶠ w in 𝓝 z, Framed k K E w := by
  filter_upwards [h.toLocalVac.eventually, h.cd_frame.eventually (by simp),
    h.ortho.eventually_nhds, h.parallel.eventually_nhds] with w h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
