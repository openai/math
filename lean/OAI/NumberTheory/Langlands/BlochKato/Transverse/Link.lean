module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Play
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Coupling two frames and a triangle bound for the bill
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open scoped RealInnerProductSpace

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
variable {W T K J : Type} [Fintype W] [Fintype T] [Fintype K] [Fintype J]

variable {B : CellFrame E W} {C : CellFrame E T} {w : W → K} {t : T → K}

structure Linked (B : CellFrame E W) (C : CellFrame E T) (w : W → K) (t : T → K)
    (μ : W × T → ℝ) : Prop where
  nn : 0 ≤ μ
  eq (p) : μ p ≠ 0 → w p.1 = t p.2
  west (f : W → ℝ) : ∑ p, μ p * f p.1 = ∑ i, rk (B.cell i) * f i
  east (f : T → ℝ) : ∑ p, μ p * f p.2 = ∑ i, rk (C.cell i) * f i

open scoped Classical in
private lemma link_row (h : B.push w = C.push t) (i : W) :
    ∑ j, (if w i = t j then
      rk (B.cell i) * rk (C.cell j) / rk ((B.push w).cell (w i))
        else (0 : ℝ)) = rk (B.cell i) := by
  let f (k : K) : ℝ := if w i = k then 1 else 0
  have ei : ∑ k, rk ((B.push w).cell k) * f k = rk ((B.push w).cell (w i)) := by
    simp [f]
  have small : rk (B.cell i) ≤ rk ((B.push w).cell (w i)) := by
    rw [← ei, B.sum_push]
    have h := Finset.single_le_sum (f := fun j => rk (B.cell j) * f (w j))
      (fun j _ => mul_nonneg (rk_nonneg _) (by unfold f; split <;> simp))
      (Finset.mem_univ i)
    simpa [f] using h
  by_cases z : rk (B.cell i) = 0
  · simp [z]
  have nz := ((rk_nonneg _).lt_of_ne (Ne.symm z)).trans_le small
  calc
    _ = rk (B.cell i) * (∑ j, rk (C.cell j) * f (t j)) /
        rk ((B.push w).cell (w i)) := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _
          by_cases e : w i = t j <;> simp [e,f]
    _ = _ := by rw [← C.sum_push, ← h, ei, mul_div_cancel_right₀ _ nz.ne']

lemma link_frames (h : B.push w = C.push t) : ∃ μ, Linked B C w t μ := by
  classical
  let μ (p : W × T) := if w p.1 = t p.2 then
      rk (B.cell p.1) * rk (C.cell p.2) / rk ((B.push w).cell (w p.1)) else 0
  refine ⟨μ,?_,fun p hp => Classical.byContradiction fun hn => hp (ite_eq_right hn),?_,?_⟩
  · intro p
    show 0 ≤ μ p
    unfold μ; split
    · exact div_nonneg (mul_nonneg (rk_nonneg _) (rk_nonneg _)) (rk_nonneg _)
    · exact le_rfl
  · intro f
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    dsimp only
    rw [← Finset.sum_mul]
    exact congrArg (· * f i) (link_row h i)
  · intro f
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro j _
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    refine Eq.trans ?_ (link_row h.symm j)
    apply Finset.sum_congr rfl; intro i _
    by_cases e : w i = t j
    · simp [μ,e,h,mul_comm]
    · simp [μ,e,Ne.symm e]

lemma root_bill {μ : W → ℝ} (hμ : 0 ≤ μ) (x y : W → Curve m)
    (D : J → W → Curve m) (h : ∀ i, x i = y i + ∑ j, D j i) :
    √(bill μ x) ≤ √(bill μ y) + ∑ j, √(bill μ (D j)) := by
  let A : (W → Curve m) →+ PiLp 2 (fun _ : W => Curve m) := {
    toFun := fun b => WithLp.toLp _ (fun i => √(μ i) • b i)
    map_zero' := by ext1; simp
    map_add' := by intros; ext1; simp }
  have sqrt (z) : √(bill μ z) = ‖A z‖ := by
    rw [PiLp.norm_eq_of_L2]; apply congrArg
    apply Finset.sum_congr rfl; intro i _
    show _ = ‖√(μ i) • z i‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hμ i)]
  have he : x = y + ∑ j, D j := by funext i; simp [h,Finset.sum_apply]
  simp only [sqrt, he, map_add, map_sum]
  exact (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))

omit [Fintype K] in
lemma Linked.surcharge {μ} (h : Linked B C w t μ) (y z : J → W → ℝ) (a : J → Curve m)
    (x x' : W × T → Curve m)
    (hx : ∀ p, x p = x' p + ∑ j, (y j p.1 - z j p.1) • a j) :
    √(bill μ x) ≤ √(bill μ x') +
      ∑ j, ‖a j‖ * dist (B.point (y j)) (B.point (z j)) := by
  refine (root_bill h.nn _ _ (fun j p => (y j p.1 - z j p.1) • a j) hx).trans_eq ?_
  apply congrArg
  apply Finset.sum_congr rfl; intro j _
  conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖a j‖ * _)]
  apply congrArg
  rw [mul_pow, B.dist_sq_point, ← h.west (fun i => (y j i - z j i)^2), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

end OAI.NumberTheory.Langlands.BlochKato.Transverse
