module

public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Trace.Basic
import OAI.NumberTheory.Langlands.ArchRS.Raise.Row

/-!
# Raising equal-rank integrals: extracting one component after complexification

We want the σ piece of the infinitesimal action. For a real-linear map f,
define extract f(X) = ∑ᵢ σ(cᵢ) f(bᵢ X) for trace-dual ℝ-bases b,c. Then:

* It is σ-semilinear.
* It sends the test law (z ↦ trace z) to (z ↦ σ z). This matters in
  differentiating the Whittaker character.

Use this for operators to which `raise` applies, so we need only supply a real
Lie algebra action and differentiation rule for the Whittaker character.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS.Raise

variable {F E V : Type} [Field F] [Algebra ℝ F] [FiniteDimensional ℝ F]
variable (σ : F →ₐ[ℝ] ℂ)

section

variable [AddCommGroup E] [Module ℝ E] [Module F E] [IsScalarTower ℝ F E]
variable [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

open Module

private lemma sigma_trace (x : F) :
    ∑ i, σ ((finBasis ℝ F).traceDual i) * Algebra.trace ℝ F (x * finBasis ℝ F i) =
      σ x := by
  simpa only [map_sum, Basis.traceDual_repr_apply, Algebra.traceForm_apply, map_smul,
    Complex.real_smul, mul_comm] using congrArg σ ((finBasis ℝ F).traceDual.sum_repr x)

/-- σ-component of an ℝ-linear map. -/
private def extract (f : E →ₗ[ℝ] V) : E →ₛₗ[σ.toRingHom] V where
  toFun X := ∑ i, σ ((finBasis ℝ F).traceDual i) • f (finBasis ℝ F i • X)
  map_add' := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' z X := by
    let b := finBasis ℝ F
    let c := b.traceDual
    change ∑ i, σ (c i) • f (b i • z • X) = σ z • ∑ j, σ (c j) • f (b j • X)
    have e (i) : b i * z = ∑ j, Algebra.trace ℝ F (z * c j * b i) • b j := by
      symm
      have h := b.traceDual.traceDual.sum_repr (b i * z)
      simp only [Basis.traceDual_repr_apply] at h
      simpa only [Algebra.traceForm_apply, mul_assoc, mul_left_comm, mul_comm,
        Basis.traceDual_traceDual, c] using h
    simp_rw [← mul_smul, e, Finset.sum_smul, smul_assoc, map_sum, map_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    have h (a : ℝ) (v : V) : a • v = (a : ℂ) • v := (algebraMap_smul ℂ a v).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [h, ← mul_smul, ← Finset.sum_smul]
    rw [sigma_trace σ _, map_mul]

private lemma extract_apply (f : E →ₗ[ℝ] V) (X : E) :
    extract σ f X = ∑ i, σ ((finBasis ℝ F).traceDual i) • f (finBasis ℝ F i • X) := rfl

end

open Matrix

omit [Algebra ℝ F] [FiniteDimensional ℝ F] in
private lemma transport {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι F) (i j : ι) :
    (∑ p, g p j • single p i (1 : F)) * g = g * (∑ t, g i t • single j t (1 : F)) := by
  ext r c
  trans g r j * g i c
  · simp [mul_apply, Matrix.sum_apply, single_apply, ite_and, ite_mul]
  · simp [mul_apply, Matrix.sum_apply, single_apply, ite_and, Finset.sum_ite_irrel, mul_ite]

variable [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
variable [TopologicalSpace V] [IsTopologicalAddGroup V]
variable [ContinuousConstSMul ℝ V] [ContinuousConstSMul ℂ V]
variable {G : Type} {n : ℕ}
local notation "ι" => Fin (n + 1)

/-- Raising by σ(det), given a real Lie action D with

* `pres`: preservation of P;
* `cov`: compatibility of Lie and group actions;
* `diff`: derivative law along each root subgroup, when we have a coefficient
  agreeing with a Whittaker function there.

As in `Row`, allow a common factor `a` so that the step can be iterated. -/
public lemma component (M : G → Matrix ι ι F) (P : Submodule ℂ V)
    (ρ : G → V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ)
    (D : Matrix ι ι F →ₗ[ℝ] V →L[ℂ] V) (c : ℂ) (hc : c ≠ 0)
    (pres : ∀ X v, v ∈ P → D X v ∈ P)
    (cov : ∀ g v X Y, X * M g = M g * Y → D X (ρ g v) = ρ g (D Y v))
    (diff : ∀ i j : ι, j < i → ∀ (L : V →L[ℂ] ℂ) (v w : V),
      (∀ g (x : F), M g = 1 + single j i x → L (ρ g v) = ℓ (ρ g w)) →
      ∀ x : F, L (D (single j i x) v) =
        if j.val + 1 = i.val then c * Algebra.trace ℝ F x * L v else 0)
    (u : Submodule ℂ (G → ℂ)) (a : G → ℂ)
    (hz : ∀ k (f : G → ℂ), f ∈ u → (fun g ↦ σ (M g (Fin.last n) k) * f g) ∈ u)
    (h : ∀ v ∈ P, (fun g ↦ a g * ℓ (ρ g v)) ∈ u) :
    ∀ v ∈ P, (fun g ↦ σ (M g).det * (a g * ℓ (ρ g v))) ∈ u := by
  let T := c⁻¹ • extract σ D
  simp_rw [σ.map_det]
  refine raise (fun g ↦ σ.mapMatrix (M g)) P ρ ℓ
    (fun i j ↦ T (single j i 1)) ?_ ?_ ?_ u a hz h
  · intro i j v hv
    simp only [T, LinearMap.smul_apply, _root_.smul_apply, extract_apply,
      _root_.sum_apply]
    exact P.smul_mem _ (P.sum_mem (fun _ _ ↦ P.smul_mem _ (pres _ _ hv)))
  · intro g v i j
    -- Lie compatibility passes to T; semilinearity then turns this into the sum form.
    have ht (X Y) (e : X * M g = M g * Y) : T X (ρ g v) = ρ g (T Y v) := by
      simp only [T, LinearMap.smul_apply, _root_.smul_apply, extract_apply,
        _root_.sum_apply, map_sum, map_smul]
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      congr 1
      exact cov _ _ _ _ (by rw [smul_mul_assoc, mul_smul_comm, e])
    simpa only [map_sum, map_smulₛₗ, _root_.sum_apply, _root_.smul_apply,
      map_smul] using! ht _ _ (transport (M g) i j)
  · intro i j hij L v w he
    have d := diff _ _ hij L v w (fun g x e ↦ he g (σ x) (by
      rw [e, map_add, map_one]
      congr 1
      exact Matrix.map_single _ _ _ σ))
    simp only [T, LinearMap.smul_apply, _root_.smul_apply, extract_apply,
      _root_.sum_apply, map_sum, map_smul, smul_eq_mul, smul_single, mul_one, d]
    split
    · have s := sigma_trace σ 1
      simp only [one_mul, map_one] at s
      simp_rw [mul_assoc, mul_left_comm _ c, ← Finset.mul_sum, inv_mul_cancel_left₀ hc,
        ← mul_assoc, ← Finset.sum_mul, s, one_mul]
    · simp

end OAI.NumberTheory.Langlands.ArchRS.Raise
