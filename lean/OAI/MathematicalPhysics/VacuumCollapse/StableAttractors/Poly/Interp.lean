module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Nodes
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite interpolation

Ordinary Vandermonde inversion and tensor grid.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly

set_option autoImplicit false
public section
noncomputable section

variable {n : ℕ}

/-- Vandermonde inverse (zero if singular). -/
def dual (z : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (Matrix.vandermonde z)⁻¹ i j

private theorem unit {z : Fin n → ℝ} (hz : Function.Injective z) :
    IsUnit (Matrix.vandermonde z).det :=
  isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)

theorem dual_mono {z : Fin n → ℝ} (hz : Function.Injective z) (i j : Fin n) :
    ∑ k, dual z i k * z k ^ j.val = if i = j then 1 else 0 := by
  change ((Matrix.vandermonde z)⁻¹ * Matrix.vandermonde z) i j = _
  rw [Matrix.nonsing_inv_mul _ (unit hz), Matrix.one_apply]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem dual_extract {z : Fin n → ℝ} (hz : Function.Injective z)
    (c : Fin n → E) (i : Fin n) :
    ∑ k, dual z i k • ∑ j, z k ^ j.val • c j = c i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, dual_mono hz, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]

/-- Lagrange weight. -/
@[expose] def weight (z : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  ∑ i, t ^ i.val * dual z i j

theorem weight_node {z : Fin n → ℝ} (hz : Function.Injective z) (i j : Fin n) :
    weight z (z i) j = if i = j then 1 else 0 := by
  change (Matrix.vandermonde z * (Matrix.vandermonde z)⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ (unit hz), Matrix.one_apply]

variable {d : ℕ} {z : Fin (d + 1) → ℝ}

theorem weight_poly (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    Uni d (fun t => weight z t j) :=
  ⟨(fun i => dual z i j), fun _ => rfl⟩

theorem Uni.interp {f : ℝ → E} (hf : Uni d f) (hz : Function.Injective z)
    (t : ℝ) : f t = ∑ j, weight z t j • f (z j) := by
  obtain ⟨c, hc⟩ := hf
  simp only [weight, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hc, dual_extract hz]

theorem Uni.ext {f g : ℝ → E} (hf : Uni d f) (hg : Uni d g)
    (hz : Function.Injective z) (h : ∀ j, f (z j) = g (z j)) : f = g := by
  funext t
  rw [hf.interp hz t, hg.interp hz t]
  simp only [h]

/-- Degree bound separately in each coordinate. -/
@[expose] def Sep {ι : Type*} [DecidableEq ι] (d : ℕ) (f : (ι → ℝ) → E) : Prop :=
  ∀ x i, Uni d (fun t => f (Function.update x i t))

variable {ι : Type*} [DecidableEq ι]

theorem Map.sep {f : (ι → ℝ) → E} (hf : Map d f) : Sep d f := by
  intro x i
  have h : Uni 1 (fun t => Function.update x i t) := by
    refine Uni.pi fun j => ?_
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact Uni.id
    · simp only [Function.update_of_ne he]
      exact Uni.const _
  simpa only [Nat.one_mul] using hf h

variable [Fintype ι]

/-- Propagate from a grid in finitely many coordinates by one-coordinate tests. -/
theorem grid_induction {α β : Type*} (z : α → β) {p : (ι → β) → Prop}
    (base : ∀ j : ι → α, p (z ∘ j))
    (step : ∀ x i, (∀ a, p (Function.update x i (z a))) → p x) : ∀ x, p x := by
  suffices h : ∀ s : Finset ι, ∀ x, (∀ i ∉ s, x i ∈ Set.range z) → p x from
    fun x => h Finset.univ x fun _ hn => False.elim (hn (Finset.mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    have : ∀ i, ∃ j, z j = x i := fun i => hx i (Finset.notMem_empty _)
    choose j hj using this
    exact (show z ∘ j = x from funext hj) ▸ base j
  | @insert i s _ ih =>
    intro x hx
    refine step x i fun a => ih _ fun k hk => ?_
    by_cases he : k = i
    · subst k; rw [Function.update_self]; exact ⟨a, rfl⟩
    · rw [Function.update_of_ne he]
      exact hx k fun hk' => (Finset.mem_insert.mp hk').elim he hk

theorem Sep.ext {f g : (ι → ℝ) → E} (hf : Sep d f) (hg : Sep d g)
    (hz : Function.Injective z)
    (h : ∀ j : ι → Fin (d + 1), f (z ∘ j) = g (z ∘ j)) : f = g := by
  refine funext (grid_induction z h ?_)
  intro x i hi
  simpa only [Function.update_eq_self] using congrFun ((hf x i).ext (hg x i) hz hi) (x i)

/-- Weight in tensor interpolation. -/
@[expose] def gridWeight (z : Fin n → ℝ) (x : ι → ℝ) (j : ι → Fin n) : ℝ :=
  ∏ i, weight z (x i) (j i)

omit [DecidableEq ι] in
theorem gridWeight_node {z : Fin n → ℝ} (hz : Function.Injective z)
    (i j : ι → Fin n) : gridWeight z (z ∘ i) j = if i = j then 1 else 0 := by
  simp only [gridWeight, Function.comp_apply, weight_node hz]
  split
  · subst j
    simp only [↓reduceIte, Finset.prod_const_one]
  · rename_i h
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem gridWeight_sep (z : Fin (d + 1) → ℝ) (j : ι → Fin (d + 1)) :
    Sep d (fun x => gridWeight z x j) := by
  intro x i
  -- erase i
  simp only [gridWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  let C := ∏ k ∈ Finset.univ.erase i, weight z (x k) (j k)
  refine ((weight_poly z (j i)).smul_const C).congr fun t => ?_
  refine congrArg (weight z t (j i) * ·) ?_
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- Interpolates data on the tensor grid. -/
@[expose] def gridInterp (z : Fin (d + 1) → ℝ) (c : (ι → Fin (d + 1)) → E)
    (x : ι → ℝ) : E :=
  ∑ j, gridWeight z x j • c j

theorem gridInterp_node (hz : Function.Injective z) (c : (ι → Fin (d + 1)) → E)
    (i : ι → Fin (d + 1)) : gridInterp z c (z ∘ i) = c i := by
  simp only [gridInterp, gridWeight_node hz, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]

theorem gridInterp_sep (z : Fin (d + 1) → ℝ) (c : (ι → Fin (d + 1)) → E) :
    Sep d (gridInterp z c) :=
  fun x i => Uni.sum _ fun j _ => (gridWeight_sep z j x i).smul_const _

theorem Sep.interp {f : (ι → ℝ) → E} (hf : Sep d f)
    (hz : Function.Injective z) (x : ι → ℝ) :
    f x = gridInterp z (fun j => f (z ∘ j)) x :=
  congrFun (hf.ext (gridInterp_sep z (fun j => f (z ∘ j))) hz
    (fun i => (gridInterp_node hz (fun j => f (z ∘ j)) i).symm)) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly
