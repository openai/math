module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import Mathlib.Algebra.Polynomial.Expand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Induction of Euler products

Regroup an Euler product over a number field `F` as a product over places of a
subfield `K`; the L-function is unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler

open Polynomial

variable (K : Type) [Field K] [NumberField K] [Places K]
variable {F : Type} [Field F] [NumberField F] [Places F] [Algebra K F]

def induce (E : Euler (FPlace F)) : Euler (FPlace K) :=
  fun v => ∏ w : {w : FPlace F // w.below K = v},
    expand ℂ (w.val.inertiaDeg K) (E w.val)

private theorem reverse_eval_expand (p : ℂ[X]) (n : ℕ) (x : ℂ) (hx : x ≠ 0) :
    (expand ℂ n p).reverse.eval x = p.reverse.eval (x ^ n) := by
  have h (q : ℂ[X]) (y : ℂ) (hy : y ≠ 0) :
      q.reverse.eval y * y⁻¹ ^ q.natDegree = q.eval y⁻¹ := by
    let := invertibleOfNonzero (inv_ne_zero hy)
    simpa only [invOf_eq_inv, inv_inv, eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ q
  apply mul_right_cancel₀ (pow_ne_zero (expand ℂ n p).natDegree (inv_ne_zero hx))
  rw [h _ _ hx, natDegree_expand, mul_comm p.natDegree, pow_mul, inv_pow,
    h _ _ (pow_ne_zero n hx), expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, inv_pow]

theorem D_induce (E : Euler (FPlace F)) (v : FPlace K) (z : ℂ) :
    (E.induce K).D v z = ∏ w : {w : FPlace F // w.below K = v}, E.D w.val z := by
  have hx : (v.q : ℂ) ^ (-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast v.q_pos.ne')]
    exact Complex.exp_ne_zero _
  unfold D induce
  generalize (Finset.univ : Finset {w : FPlace F // w.below K = v}) = S
  classical
  induction S using Finset.induction_on with
  | empty => simp [reverse_one]
  | @insert w S hw ih =>
    rw [Finset.prod_insert hw, Finset.prod_insert hw, reverse_mul_of_domain,
      eval_mul, ih, q_fPlace, q_fPlace,
      reverse_eval_expand _ _ _ hx,
      w.val.q_eq_pow K, w.prop, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      mul_comm _ (-z), Complex.cpow_mul_nat]

variable {E : Euler (FPlace F)} {σ : ℝ}

theorem Good.L_induce (hE : E.Good σ) {z : ℂ} (hz : σ + 1 < z.re) :
    (E.induce K).L z = E.L z := by
  apply HasProd.tprod_eq
  have h := (Equiv.sigmaFiberEquiv (FPlace.below K)).hasProd_iff.mpr (hE.hasProd_L hz)
  apply h.sigma; intro v
  rw [D_induce, ← Finset.prod_inv_distrib]
  exact hasProd_fintype _

theorem natDegree_induce_le {d : ℕ} (hd : ∀ w, (E w).natDegree ≤ d) (v : FPlace K) :
    (E.induce K v).natDegree ≤ d * Module.finrank K F := by
  rw [induce, ← v.sum_ramification_inertia F, Finset.mul_sum]
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
  rw [natDegree_expand]
  exact Nat.mul_le_mul (hd _) (Nat.le_mul_of_pos_left _ (w.val.ramificationIdx_pos K))

theorem Good.induce (hE : E.Good σ) : (E.induce K).Good σ where
  monic v := monic_prod_of_monic _ _ fun w _ =>
    (hE.monic w.val).expand (w.val.inertiaDeg_pos K)
  degree_bdd := hE.degree_bdd.elim fun _ hd => ⟨_,natDegree_induce_le K hd⟩
  root_le v x hx := by
    have h := (mem_roots'.mp hx).2
    rw [IsRoot.def, Euler.induce, eval_prod, Finset.prod_eq_zero_iff] at h
    obtain ⟨w, _, hw⟩ := h
    rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X] at hw
    have hr := hE.root_le w.val _ ((mem_roots (hE.monic _).ne_zero).mpr hw)
    rw [norm_pow, q_fPlace, w.val.q_eq_pow K, w.prop, Nat.cast_pow,
      ← Real.rpow_natCast_mul (by positivity), mul_comm _ σ,
      Real.rpow_mul_natCast (by positivity)] at hr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
      (w.val.inertiaDeg_pos K).ne').mp hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler
