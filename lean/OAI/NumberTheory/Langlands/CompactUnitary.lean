module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Unitary matrix representations
-/

open Matrix

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A continuous finite dimensional unitary representation, as matrices.
Use `X.act` for the action on `X.Space` (Euclidean space indexed by `Fin X.dim`). -/
structure URep (G : Type*) [Group G] [TopologicalSpace G] where
  dim : ℕ
  ρ : G →* Matrix (Fin dim) (Fin dim) ℂ
  continuous_ρ : Continuous ρ
  unitary : ∀ g, ρ g ∈ unitary (Matrix (Fin dim) (Fin dim) ℂ)

namespace URep

variable {G : Type*} [Group G] [TopologicalSpace G] (X : URep G)

/-- Matrix coefficients. -/
def coeff (i j : Fin X.dim) : C(G, ℂ) :=
  ⟨fun g ↦ X.ρ g i j, X.continuous_ρ.matrix_elem i j⟩

@[simp] lemma coeff_apply (i j : Fin X.dim) (g : G) : X.coeff i j g = X.ρ g i j := rfl

/-- Character. -/
def char (g : G) : ℂ :=
  (X.ρ g).trace

lemma continuous_char : Continuous X.char := X.continuous_ρ.matrix_trace

lemma ρ_inv (g : G) : X.ρ g⁻¹ = (X.ρ g)ᴴ :=
  left_inv_eq_right_inv ((X.ρ.map_mul g⁻¹ g).symm.trans (by simp)) (X.unitary g).2

/-- The representation space. -/
abbrev Space := EuclideanSpace ℂ (Fin X.dim)

/-- Action. -/
def act : G →* Module.End ℂ X.Space :=
  (toLpLinAlgEquiv 2).toMonoidHom.comp X.ρ

lemma act_apply (g : G) : X.act g = toEuclideanLin (X.ρ g) := rfl

lemma act_inv (g : G) : X.act g⁻¹ = (X.act g).adjoint := by
  rw [act_apply, act_apply, X.ρ_inv, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

@[simp] lemma act_inv_apply_act (g : G) (x : X.Space) : X.act g⁻¹ (X.act g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

@[simp] lemma act_apply_act_inv (g : G) (x : X.Space) : X.act g (X.act g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

open scoped InnerProductSpace

lemma inner_act (g : G) (x y : X.Space) :
    ⟪X.act g x, y⟫_ℂ = ⟪x, X.act g⁻¹ y⟫_ℂ := by
  rw [X.act_inv, LinearMap.adjoint_inner_right]

@[simp] lemma inner_act_act (g : G) (x y : X.Space) :
    ⟪X.act g x, X.act g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_act, act_inv_apply_act]

@[simp] lemma norm_act (g : G) (x : X.Space) : ‖X.act g x‖ = ‖x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_act_act]

/-- Isometric action. -/
def isom : G →* (X.Space ≃ₗᵢ[ℂ] X.Space) where
  toFun g :=
    { toLinearMap := X.act g
      invFun := X.act g⁻¹
      left_inv := X.act_inv_apply_act g
      right_inv := X.act_apply_act_inv g
      norm_map' := X.norm_act g }
  map_one' := LinearIsometryEquiv.ext fun x ↦ congrArg (· x) X.act.map_one
  map_mul' g h := LinearIsometryEquiv.ext fun x ↦ congrArg (· x) (X.act.map_mul g h)

@[simp] lemma isom_apply (g : G) (x : X.Space) : X.isom g x = X.act g x := rfl

lemma continuous_act (x : X.Space) : Continuous (fun g ↦ X.act g x) :=
  show Continuous (fun g ↦ WithLp.toLp _ (X.ρ g *ᵥ x.ofLp)) from
    (PiLp.continuous_toLp _ _).comp (X.continuous_ρ.matrix_mulVec continuous_const)

end URep

/-- Trigonometric polynomials. -/
def trig (G : Type*) [Group G] [TopologicalSpace G] : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ {f | ∃ (X : URep G) (i j : Fin X.dim), f = X.coeff i j}

end OAI.NumberTheory.Langlands
