module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem
public import OAI.AlgebraicGeometry.ZilberPink.Period.Size
public import OAI.AlgebraicGeometry.ZilberPink.Period.RankBound
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# AffineSystem budget through expressions
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

lemma lieAction_induction {R : Type*} [AddCommGroup R] {A : Matrix n n R}
    (P : ℕ → R → Prop)
    (mono : ∀ {i j}, i ≤ j → ∀ {x}, P i x → P j x)
    (zero : ∀ i, P i 0)
    (neg : ∀ {i x}, P i x → P (i+1) (-x))
    (add : ∀ {i j x y}, P i x → P j y → P (i+j+1) (x+y))
    (h : ∀ i j, P 1 (A i j)) (e : TensorExpr) :
    ∀ i j, P (stock e) (lieAction e A i j) := by
  induction e with
  | x => exact h
  | one => exact fun _ _ => zero _
  | plus e f ih jh =>
    rw [stock, lieAction_plus]
    rintro (i|i) (j|j)
    · exact mono (by omega) (ih i j)
    · exact zero _
    · exact zero _
    · exact mono (by omega) (jh i j)
  | tens e f ih jh =>
    rw [stock, lieAction_tens]
    intro i j
    simp only [cross, of_apply]
    apply add
    · split
      · exact ih ..
      · exact zero _
    · split
      · exact jh ..
      · exact zero _
  | dual e ih => exact fun i j => neg (ih j i)

open Arith

lemma lieAction_height {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Matrix n n K} {m : ℕ} (h : ∀ i j, height (A i j) ≤ m)
    (e : TensorExpr) :
    ∀ i j, height (lieAction e A i j) ≤ stock e * ((m : ℝ) + 1) := by
  refine lieAction_induction (fun d x => height x ≤ d * ((m : ℝ)+1)) ?_ ?_ ?_ ?_ ?_ e
  · intro i j hij x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity))
  · intro i; rw [height_zero]; positivity
  · intro i x hx
    rw [height_neg, Nat.cast_add, Nat.cast_one]
    linarith
  · intro i j x y hx hy
    push_cast
    linarith [height_add_le x y, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · intro i j
    push_cast; linarith [h i j]

lemma lieAction_cost {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {A : Matrix n n ℂ} {m : ℕ} (he : Module.finrank ℚ E ≤ m)
    (ha : ∀ i j, A i j ∈ E) (h : ∀ i j, height (A i j) ≤ m)
    (e : TensorExpr) (i j) :
    ReturnEstimates.Cost m (stock e * ((m : ℝ)+1)) (lieAction e A i j) := by
  let B : Matrix n n E := of fun i j => ⟨A i j, ha i j⟩
  change ReturnEstimates.Cost _ _ (lieAction e (B.map E.val) i j)
  rw [← lieAction_map, Matrix.map_apply]
  refine ⟨le_algebraicClosure ℚ ℂ E ((lieAction e B i j).property), ?_, ?_⟩
  · rw [minpoly.algHom_eq _ E.val.injective]
    exact_mod_cast (minpoly.natDegree_le (lieAction e B i j)).trans he
  rw [height_map]
  apply lieAction_height
  intro i j
  rw [← height_map E.val]
  exact h i j

lemma lieAction_totalDegree {i : Type} {A : Matrix n n (MvPolynomial i ℂ)}
    {m : ℕ} (h : ∀ r c, (A r c).totalDegree ≤ m) (e : TensorExpr) :
    ∀ r c, (lieAction e A r c).totalDegree ≤ m := by
  refine lieAction_induction (fun _ p => MvPolynomial.totalDegree p ≤ m) (by intros; assumption)
    (by simp) (by simp) ?_ h e
  intro _ _ p q hp hq
  exact (MvPolynomial.totalDegree_add ..).trans (max_le hp hq)

lemma AffineSystem.Size.tensorSystem {i : FI} {X : AffineSystem i} {m : ℕ}
    (h : X.Size m) (g : X.Good) (e : TensorExpr) :
    (X.tensorSystem e).Size (stock e * (m+1) + (m+2)^stock e) := by
  let l := stock e * (m+1) + (m+2)^stock e
  have h1 : stock e * (m+1) ≤ l := Nat.le_add_right ..
  have hl : m ≤ l := (Nat.le_succ m).trans ((Nat.le_mul_of_pos_left _ (stock_pos e)).trans h1)
  have h' := h.mono hl
  refine ⟨h'.index, ?_, ?_, h'.finrank, h'.zero, ?_, h'.tip⟩
  · exact (card_idx_le X.n e).trans
      ((Nat.pow_le_pow_left (Nat.add_le_add_right h.rank 2) _).trans (Nat.le_add_left ..))
  · exact (Nat.mul_le_mul (cost_le_stock e) (h.bud.trans (Nat.le_succ m))).trans h1
  intro a r c
  change PSize l (lieAction e (X.ω a) r c)
  refine ⟨lieAction_totalDegree (fun _ _ => (h'.form a ..).degree) e r c, fun d => ?_⟩
  change ReturnEstimates.Cost _ _ (((lieAction e (X.ω a)).map (MvPolynomial.lcoeff ℂ d)) r c)
  rw [lieAction_map]
  exact (lieAction_cost h.finrank (fun _ _ => g.coeff ..)
    (fun _ _ => ((h.form a ..).cost d).height) e r c).mono
      (by exact_mod_cast hl) (by exact_mod_cast h1)

end OAI.AlgebraicGeometry.ZilberPink.Period
