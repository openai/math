module

public import OAI.NumberTheory.Langlands.ED.Poly

/-!
# First and second coefficients at a point

We record the linearity properties needed for rectangular polynomials.
This is formal, using univariate coefficients, so as not to require
norms or topologies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Coefficient on a ray. -/
def rayCoeff (f : E → ℂ) (x : E) (n : ℕ) (v : E) : ℂ :=
  (pathPoly (fun z : ℂ => f (x + z • v))).coeff n

/-- Polarized second coefficient, i.e. Hessian. -/
def rayHess (f : E → ℂ) (x v w : E) : ℂ :=
  rayCoeff f x 2 (v + w) - rayCoeff f x 2 v - rayCoeff f x 2 w

theorem rayHess_symm (f : E → ℂ) (x v w : E) : rayHess f x v w = rayHess f x w v := by
  unfold rayHess
  rw [add_comm v w]
  ring

namespace Poly

variable {f g : E → ℂ}

theorem rayCoeff_eq {x v : E} (n : ℕ) (p : ℂ[X])
    (h : ∀ z, p.eval z = f (x + z • v)) :
    rayCoeff f x n v = p.coeff n := by
  rw [rayCoeff, pathPoly_eq h]

theorem rayCoeff_zero (hf : Poly f) (x v : E) : rayCoeff f x 0 v = f x := by
  rw [rayCoeff, coeff_zero_eq_eval_zero, (hf.line x v).path]
  simp

theorem rayCoeff_add (hf : Poly f) (hg : Poly g) (x : E) (n : ℕ) (v : E) :
    rayCoeff (fun x => f x + g x) x n v = rayCoeff f x n v + rayCoeff g x n v := by
  rw [rayCoeff, (hf.line x v).path_add (hg.line x v), coeff_add]
  rfl

theorem rayCoeff_mul (hf : Poly f) (hg : Poly g) (x : E) (n : ℕ) (v : E) :
    rayCoeff (fun x => f x * g x) x n v =
      ∑ ij ∈ Finset.antidiagonal n, rayCoeff f x ij.1 v * rayCoeff g x ij.2 v := by
  rw [rayCoeff, (hf.line x v).path_mul (hg.line x v), coeff_mul]
  rfl

theorem rayCoeff_mul_one (hf : Poly f) (hg : Poly g) (x v : E) :
    rayCoeff (fun x => f x * g x) x 1 v =
      f x * rayCoeff g x 1 v + rayCoeff f x 1 v * g x := by
  rw [hf.rayCoeff_mul hg]
  simp [Finset.Nat.antidiagonal_succ, hf.rayCoeff_zero, hg.rayCoeff_zero]

theorem rayCoeff_mul_two (hf : Poly f) (hg : Poly g) (x v : E) :
    rayCoeff (fun x => f x * g x) x 2 v =
      f x * rayCoeff g x 2 v + rayCoeff f x 1 v * rayCoeff g x 1 v + rayCoeff f x 2 v * g x := by
  rw [hf.rayCoeff_mul hg]
  simp [Finset.Nat.antidiagonal_succ, hf.rayCoeff_zero, hg.rayCoeff_zero]
  rw [add_assoc]

private theorem coeffs (hf : Poly f) (x : E) :
    ∃ (L : E →ₗ[ℂ] ℂ) (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ),
      (∀ v, rayCoeff f x 1 v = L v) ∧ (∀ v, rayCoeff f x 2 v = B v v) := by
  induction hf with
  | const c =>
    refine ⟨0,0,fun v => ?_,fun v => ?_⟩ <;>
      rw [rayCoeff_eq _ (C c) (by simp)] <;> simp
  | linear l =>
    refine ⟨l,0,fun v => ?_,fun v => ?_⟩ <;>
      rw [rayCoeff_eq _ (C (l x) + C (l v) * X) (by intro z; simp; ring)] <;> simp
  | add hf hg ih ik =>
    obtain ⟨l,b,h1,h2⟩ := ih
    obtain ⟨m,c,g1,g2⟩ := ik
    exact ⟨l+m,b+c,fun v => by rw [hf.rayCoeff_add hg, h1, g1]; rfl,
      fun v => by rw [hf.rayCoeff_add hg, h2, g2]; rfl⟩
  | @mul f g hf hg ih ik =>
    obtain ⟨l,b,h1,h2⟩ := ih
    obtain ⟨m,c,g1,g2⟩ := ik
    refine ⟨f x • m + g x • l, f x • c + l.smulRight m + g x • b,
      fun v => ?_, fun v => ?_⟩
    · rw [hf.rayCoeff_mul_one hg, h1, g1]
      simp [mul_comm]
    · rw [hf.rayCoeff_mul_two hg, h1, g1, h2, g2]
      simp [mul_comm]

theorem exists_linearization (hf : Poly f) (x : E) :
    ∃ L : E →ₗ[ℂ] ℂ, ∀ v, rayCoeff f x 1 v = L v := by
  obtain ⟨l,_,h,_⟩ := hf.coeffs x
  exact ⟨l,h⟩

theorem exists_hessian (hf : Poly f) (x : E) :
    ∃ H : E →ₗ[ℂ] E →ₗ[ℂ] ℂ, ∀ v w, rayHess f x v w = H v w := by
  obtain ⟨_,b,_,h⟩ := hf.coeffs x
  exact ⟨b+b.flip, fun v w => by simp [rayHess, h]; ring⟩

theorem rayHess_diag (hf : Poly f) (x v : E) :
    rayHess f x v v = 2 * rayCoeff f x 2 v := by
  obtain ⟨_,b,_,h⟩ := hf.coeffs x
  simp [rayHess, h]
  ring

/-- First coefficient as linear map. -/
def diff (hf : Poly f) (x : E) : E →ₗ[ℂ] ℂ :=
  (hf.exists_linearization x).choose

/-- Hessian as bilinear map. -/
def hess (hf : Poly f) (x : E) : E →ₗ[ℂ] E →ₗ[ℂ] ℂ :=
  (hf.exists_hessian x).choose

theorem diff_apply (hf : Poly f) (x v : E) :
    hf.diff x v = rayCoeff f x 1 v :=
  ((hf.exists_linearization x).choose_spec v).symm

theorem hess_apply (hf : Poly f) (x v w : E) :
    hf.hess x v w = rayHess f x v w :=
  ((hf.exists_hessian x).choose_spec v w).symm

theorem rayCoeff_of_quadratic {x v : E} {a b c : ℂ}
    (h : ∀ z : ℂ, f (x + z • v) = a + z * b + z^2 * c) :
    rayCoeff f x 1 v = b ∧ rayCoeff f x 2 v = c := by
  constructor <;>
    rw [rayCoeff_eq _ (C a + C b * X + C c * X^2) (by intro; simp [h]; ring)] <;>
    simp [coeff_C_mul, coeff_X_pow]

theorem rayCoeff_of_affine {x v : E} {a b : ℂ}
    (h : ∀ z : ℂ, f (x + z • v) = a + z * b) :
    rayCoeff f x 1 v = b ∧ rayCoeff f x 2 v = 0 :=
  rayCoeff_of_quadratic (a := a) (by simp [h])

end Poly
end OAI.NumberTheory.Langlands.ED
