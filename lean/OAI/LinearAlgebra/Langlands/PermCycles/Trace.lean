module

public import OAI.LinearAlgebra.Langlands.PermutationCycles
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Permutation-twisted trace on tensor powers

Trace of the endomorphism permuting slots by `σ` after acting slotwise
is the product over cycles of traces of full-turn transport.
Direct calculation in a basis, by matrix multiplication.
-/

namespace OAI.LinearAlgebra.Langlands.PermCycles
open Equiv Module PiTensorProduct

variable {k : Type*} [Field k]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Matrix path expansion. -/
private lemma path (A M : ℕ → Matrix S S k) (z : M 0 = 1)
    (h : ∀ n, M (n + 1) = A n * M n) (n : ℕ) (t s : S) :
    M n t s = ∑ q : Fin n → S,
      if Fin.snoc (α := fun _ ↦ S) q t 0 = s then
        ∏ w : Fin n, A w (Fin.snoc (α := fun _ ↦ S) q t w.succ) (q w)
      else 0 := by
  induction n generalizing t with
  | zero =>
    rw [Fintype.sum_unique, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, z,
      Matrix.one_apply]; simp
  | succ n ih =>
    rw [h, Matrix.mul_apply]
    conv_rhs => rw [← Equiv.sum_comp (Fin.snocEquiv _), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [show ∀ x : Fin n, x.castSucc.succ = x.succ.castSucc from fun _ ↦ rfl,
      Fin.snoc_castSucc]
    simp [Fin.snocEquiv, mul_comm]

private abbrev closePath {n : ℕ} (h : 0 < n) (q : Fin n → S) : Fin (n + 1) → S :=
  Fin.snoc q (q ⟨0, h⟩)

/-- Trace sums over closed paths. -/
private lemma loop (A M : ℕ → Matrix S S k) (z : M 0 = 1)
    (h : ∀ n, M (n + 1) = A n * M n) (n : ℕ) (hn : 0 < n) :
    (M n).trace = ∑ q : Fin n → S, ∏ w : Fin n,
      A w (closePath hn q w.succ) (q w) := by
  simp only [Matrix.trace, Matrix.diag_apply, path A M z h n]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [show (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, closePath]

variable {ι J : Type*} {σ : Perm ι} {d : J → ℕ} {x : J → ι}
variable (c : PermCycles σ d x)
include c

private lemma factor [Fintype ι] [DecidableEq ι] [Fintype J]
    (A : ι → Matrix S S k) (M : J → ℕ → Matrix S S k) (z : ∀ j, M j 0 = 1)
    (h : ∀ j n, M j (n + 1) = A ((σ ^ n) (x j)) * M j n) :
    ∑ p : ι → S, ∏ i, A i (p (σ i)) (p i) = ∏ j, (M j (d j)).trace := by
  classical
  simp only [fun j ↦ loop _ _ (z j) (h j) _ (c.pos j), Fintype.prod_sum]
  let e := ofBijective _ c.bijective
  refine Fintype.sum_equiv ((arrowCongr e.symm (Equiv.refl S)).trans
    (piCurry fun _ _ ↦ S)) _ _ fun p ↦ ?_
  rw [← e.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
  have key (t : Fin (d j + 1)) :
      p ((σ ^ t.val) (x j)) = closePath (c.pos j) (fun v ↦ p ((σ ^ v.val) (x j))) t := by
    cases t using Fin.lastCases <;> simp [closePath, c.turn]
  change A _ (p (σ ((σ ^ w.val) (x j)))) _ = _
  rw [← Perm.mul_apply, ← pow_succ', ← Fin.val_succ, key]
  rfl

public section

variable [Finite ι] [Fintype J]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Trace of a slotwise endomorphism followed by permutation of slots.
`M j n` is cumulative transport through `n` steps from the representative. -/
theorem trace (T : ι → Module.End k V) (M : J → ℕ → Module.End k V)
    (z : ∀ j, M j 0 = 1) (h : ∀ j n, M j (n + 1) = T ((σ ^ n) (x j)) * M j n) :
    LinearMap.trace k _ ((reindex k (fun _ ↦ V) σ).toLinearMap.comp (map T)) =
      ∏ j, LinearMap.trace k _ (M j (d j)) := by
  classical
  let := Fintype.ofFinite ι
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace _ (Basis.piTensorProduct fun _ ↦ b)]
  simp only [LinearMap.trace_eq_matrix_trace _ b]
  have eq := c.factor (fun i ↦ LinearMap.toMatrix b b (T i))
    (fun j n ↦ LinearMap.toMatrix b b (M j n))
    (fun j ↦ by simp [z]) (fun j n ↦ by rw [h, LinearMap.toMatrix_mul])
  rw [← eq, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    LinearMap.comp_apply, map_tprod, LinearEquiv.coe_coe, reindex_tprod,
    Basis.piTensorProduct_repr_tprod_apply, ← Equiv.prod_comp σ]
  simp [LinearMap.toMatrix_apply]

theorem trace_const (T : Module.End k V) :
    LinearMap.trace k _ ((reindex k (fun _ ↦ V) σ).toLinearMap.comp (map fun _ ↦ T)) =
      ∏ j, LinearMap.trace k _ (T ^ d j) :=
  c.trace _ (fun _ n ↦ T ^ n) (fun _ ↦ pow_zero _) fun _ n ↦ pow_succ' T n

end

end OAI.LinearAlgebra.Langlands.PermCycles
