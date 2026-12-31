module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Prolonging the gate equation

Notation and interface for the classical commutation calculation used in gate smoothing
(Aj2.1, Ic2.3). To access high orders, our version estimates *smooth finite-slab approximants*
before taking the ancient limit. Thus instead of paralinearizing, we can differentiate the
equation classically. As in the manuscript the key input is damping of transport for the
linearized system at the neutral ray.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Elementwise

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Words of coordinate derivatives; all orderings retained. -/
abbrev Word (m : ℕ) := Fin m → Fin 4

/-- Prolonged component (partial derivative). -/
def prolong (I : Word m) (u : V 4 → E) : V 4 → E :=
  pds (List.ofFn I) u

/-- Symmetry between the wave gradient index and each commuted derivative index. -/
def Stencil (H : Word m → Fin 4 → E) : Prop :=
  ∀ I a j, H I a = H (Function.update I j a) (I j)

/-- Top commutator from the metric: one derivative hits `g`; each differentiated
slot contributes. -/
def slot (dg : Fin 4 → Mat 4 4) (H : Word m → Fin 4 → E) (I : Word m) : E :=
  ∑ j, ∑ a, ∑ b, dg (I j) a b • H (Function.update I j b) a

/-- Drift in the linearized equation: derivative of RHS `F` in the gradient variable. -/
def drift (F : V 4 × E × (Fin 4 → E) → E) (y : V 4 × E × (Fin 4 → E)) :
    (Fin 4 → E) →L[ℝ] E :=
  (fderiv ℝ F y).comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))

/-- Commuted error. For `g(x) ∂∂u = F(x,u,∂u)` with `g(x)=q(x,u)`, `A` the drift,
this is what remains after removing the top-order terms corresponding to drift and slots,
hence involves derivatives of `u` through order `m` only (for positive `m`). -/
def commError (g : V 4 → Mat 4 4) (A : (Fin 4 → E) →L[ℝ] E) (u : V 4 → E)
    (x : V 4) (I : Word m) : E :=
  wavePrincipal (g x) (prolong I u) x - A (grad (prolong I u) x)
    + slot (grad g x) (fun J => grad (prolong J u) x) I

open Function Finset

lemma continuous_slot {X : Type} [TopologicalSpace X] {g : X → Fin 4 → Mat 4 4}
    {H : X → Word m → Fin 4 → E} (hg : Continuous g) (hH : Continuous H) :
    Continuous (fun x => slot (g x) (H x)) := by
  refine continuous_pi fun I => ?_
  unfold slot
  fun_prop

lemma slot_smul (dg : Fin 4 → Mat 4 4) (H : Word m → Fin 4 → E) (c : ℝ) :
    slot dg (c • H) = c • slot dg H := by
  funext I
  simp only [slot, Pi.smul_apply, Finset.smul_sum]
  simp_rw [smul_comm c]

omit [NormedSpace ℝ E] in
lemma isClosed_stencil : IsClosed {H : Word m → Fin 4 → E | Stencil H} := by
  simp only [Stencil, Set.ofPred_forall]
  exact isClosed_iInter fun I => isClosed_iInter fun a => isClosed_iInter fun j =>
    isClosed_eq (by fun_prop) (by fun_prop)

lemma Stencil.smul {H : Word m → Fin 4 → E} (hs : Stencil H) (c : ℝ) :
    Stencil (c • H) := fun I a j => congrArg (c • ·) (hs I a j)

private lemma sum_update_swap (j : Fin m) (f : Word m → Fin 4 → ℝ) :
    ∑ I : Word m, ∑ c, f (update I j c) (I j) = ∑ I, ∑ c, f I c := by
  let σ : Word m × Fin 4 → Word m × Fin 4 := fun p => (update p.1 j p.2, p.1 j)
  have hs : Function.Involutive σ := by rintro ⟨I, c⟩; simp [σ]
  have := Equiv.sum_comp hs.toPerm (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  exact this

variable {H : Word m → Fin 4 → E} {k : V 4} {v : Word m → E}

private def singleSlot (dg : Fin 4 → Mat 4 4) (H : Word m → Fin 4 → E)
    (I : Word m) (j : Fin m) : E :=
  ∑ a, ∑ b, dg (I j) a b • H (update I j b) a

private lemma singleSlot_mul (hs : Stencil H) (hp : ∀ I a, H I a = k a • v I)
    (dg : Fin 4 → Mat 4 4) (I : Word m) (j : Fin m) (c : Fin 4) :
    k c • singleSlot dg H I j =
      (∑ a, ∑ b, dg (I j) a b * k a * k b) • v (update I j c) := by
  simp only [singleSlot, Finset.smul_sum, sum_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [hp, smul_comm (k c), smul_comm (k c), ← hp, hs _ c j,
    update_self, update_idem, hp, smul_smul, smul_smul]

variable {dg : Fin 4 → Mat 4 4}

private lemma singleSlot_sum (hs : Stencil H) (hp : ∀ I a, H I a = k a • v I)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (j : Fin m)
    {r : V 4} (hg : ∀ i, (∑ a, ∑ b, dg i a b * k a * k b) = r i) :
    (k ⬝ᵥ k) * ∑ I, B (v I) (singleSlot dg H I j)
      = (k ⬝ᵥ r) * ∑ I, B (v I) (v I) := by
  simp only [dotProduct, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [← sum_update_swap j (fun I c => k c * r c * B (v I) (v I))]
  refine sum_congr rfl fun I _ => sum_congr rfl fun c _ => ?_
  calc
    _ = B (k c • v I) (k c • singleSlot dg H I j) := by
      rw [map_smul B, smul_apply, map_smul]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [singleSlot_mul hs hp, hg, ← hp I c, hs I c j, hp,
        map_smul B, smul_apply, map_smul]
      exact (mul_assoc _ _ _).symm

/-- Top commutator contraction on a pure null gradient. In application at the pin,
`k` is the affine covector and `c • d = -2 • ∂_{k♯} k`. The right side is what allows a
single scalar correction to the energy density for arbitrarily many derivative slots:
multiplication by `(k ⬝ᵥ k)^(-m)`.

For each slot we sum over its value and an auxiliary index. Swapping the two using
gradient symmetry leaves the derivative contracted with `k` at that auxiliary index. -/
theorem Stencil.slot_sum (hs : Stencil H) (hp : ∀ I a, H I a = k a • v I)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    {c : ℝ} {d : V 4} (hg : ∀ i, k ⬝ᵥ (dg i *ᵥ k) = c * d i) :
    (k ⬝ᵥ k) * ∑ I, B (v I) (slot dg H I)
      = m * c * (k ⬝ᵥ d) * ∑ I, B (v I) (v I) := by
  have hg' (i) : (∑ a, ∑ b, dg i a b * k a * k b) = (c • d) i := by
    refine Eq.trans ?_ (hg i)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_comm (dg i a b), mul_assoc]
  change _ * ∑ I, B (v I) (∑ j, singleSlot dg H I j) = _
  simp_rw [map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [fun j => singleSlot_sum hs hp B j hg']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc]

end

/-!
## Tame prolongation estimate interface

The proof prolongs (`m` coordinate derivatives) the quasilinear wave system
`q(x,u) ∂∂u = F(x,u,∂u)`. On the right, subtract the derivative of `F` applied
to the prolonged gradient. On the left, subtract the principal operator on the
prolonged field, and slot terms (one derivative on `q`). This leaves order `m`.
By the chain rule, each remaining term has at most one expensive derivative on `u`
(one of order strictly above `m−3`, for large enough `m`). The tame pointwise
estimate follows, cf. source remainder estimates in Aj2.1, Ic2.3; here `u` need
not have uniformly bounded derivatives at high orders.
-/

open Filter Topology
open scoped ContDiff

/-- Consequences of the equation for commuted estimates at one point.
The constant and polynomial degree are uniform (depending only on order and target space). -/
structure ProlongBounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (C : ℝ) (d : ℕ)
    (q : V 4 × E → Mat 4 4) (F : V 4 × E × (Fin 4 → E) → E)
    (u : V 4 → E) (x : V 4) : Prop where
  smooth (I : Word m) : ContDiffAt ℝ ∞ (prolong I u) x
  stencil : Stencil (fun I : Word m => grad (prolong I u) x)
  norm_le : ‖fun I : Word m => (prolong I u x, grad (prolong I u) x)‖ ≤ jnorm (m + 1) u x
  jnorm_le : jnorm (m + 1) u x ≤
    C * (jnorm m u x + ‖fun I : Word m => (prolong I u x, grad (prolong I u) x)‖)
  err : ‖commError (m := m) (fun y => q (y, u y)) (drift F (x, u x, grad u x)) u x‖ ≤
      C * (2 + jnorm m q (x, u x) + jnorm m F (x, u x, grad u x)
        + jnorm (m - 3) u x) ^ d * (1 + jnorm m u x)

class CommAPI : Prop where
  bounds (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      {m : ℕ} (hm : 12 ≤ m) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ {q : V 4 × E → Mat 4 4} {F : V 4 × E × (Fin 4 → E) → E}
        {u : V 4 → E} {x : V 4},
        ContDiffAt ℝ ∞ u x →
        ContDiffAt ℝ ∞ q (x, u x) →
        ContDiffAt ℝ ∞ F (x, u x, grad u x) →
        (∀ᶠ y in 𝓝 x, wavePrincipal (q (y, u y)) u y = F (y, u y, grad u y)) →
        ProlongBounds m C d q F u x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
