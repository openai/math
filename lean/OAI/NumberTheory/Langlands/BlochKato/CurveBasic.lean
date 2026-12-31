module

public import OAI.NumberTheory.Langlands.BlochKato.Curve
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete curve Hilbert space

Basic algebra on curves and their Dirichlet pairing (positive definite via removing
the first vertex). They form a finite-dimensional real Hilbert space; either curvatures
or values can serve as coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Curve

open Finset
open scoped RealInnerProductSpace

variable {M : Mesh}

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Mesh.Index.pos (i : M.Index) : 0 < i.val := M.pos _ i.property

section
variable (x y : Curve M) (t : ℝ)

@[simp] lemma curv_zero : (0 : Curve M).curv = 0 := rfl
@[simp] lemma curv_add : (x + y).curv = x.curv + y.curv := rfl
@[simp] lemma curv_neg : (-x).curv = -x.curv := rfl
@[simp] lemma curv_sub : (x - y).curv = x.curv - y.curv := rfl
@[simp] lemma curv_smul : (t • x).curv = t • x.curv := rfl

@[simp] lemma eval_zero : (0 : Curve M).eval t = 0 := by simp [eval]
@[simp] lemma eval_add : (x + y).eval t = x.eval t + y.eval t := by
  simp [eval, add_mul, sum_add_distrib]
@[simp] lemma eval_neg : (-x).eval t = -x.eval t := by
  simp [eval, neg_mul, sum_neg_distrib]
@[simp] lemma eval_sub : (x - y).eval t = x.eval t - y.eval t := by
  simp [sub_eq_add_neg]

@[simp] lemma eval_smul (r : ℝ) : (r • x).eval t = r * x.eval t := by
  simp [eval, mul_sum, mul_assoc]

@[simp] lemma eval_tent (i : M.Index) : (tent i).eval t = min i.val t := by
  simp [eval, tent]

@[simp] lemma tent_pair (i : M.Index) : (tent i).pair x = x.eval i.val := by
  simp [pair, tent]

lemma pair_comm : x.pair y = y.pair x := by
  simp only [pair, eval, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [min_comm, mul_left_comm]

end

private def tail (x : Curve M) (s : Finset M.Index) (u : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, x.curv i * (x.curv j * (min j.val i.val - u))

private lemma tail_shift (x : Curve M) (s : Finset M.Index) (u v : ℝ) :
    x.tail s u = x.tail s v + (∑ i ∈ s, x.curv i) ^ 2 * (v - u) := by
  unfold tail
  rw [pow_two, mul_assoc, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma tail_pos (x : Curve M) (s : Finset M.Index) (u : ℝ) (h : ∀ i ∈ s, u < i.val) :
    0 ≤ x.tail s u ∧ (x.tail s u = 0 → ∀ i ∈ s, x.curv i = 0) := by
  induction s using Finset.induction_on_min generalizing u with
  | empty => simp [tail]
  | insert i s hs ih =>
    obtain ⟨pos, defn⟩ := ih i.val hs
    have hi : 0 < i.val - u := sub_pos.mpr (h i (mem_insert_self ..))
    have hnot : i ∉ s := fun hh => lt_irrefl i (hs i hh)
    have hit : x.tail (insert i s) i.val = x.tail s i.val := by
      unfold tail
      rw [sum_insert hnot]
      rw [sum_eq_zero, zero_add]
      · refine sum_congr rfl fun j hj => ?_
        have hij : i.val ≤ j.val := (hs j hj).le
        rw [sum_insert hnot, min_eq_left hij, sub_self, mul_zero, mul_zero, zero_add]
      · intro j hj
        have hij : i.val ≤ j.val := by
          rcases mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact (hs j hj).le
        rw [min_eq_right hij, sub_self, mul_zero, mul_zero]
    rw [tail_shift x _ u i.val, hit, sum_insert hnot]
    have rr : 0 ≤ (x.curv i + ∑ j ∈ s, x.curv j) ^ 2 * (i.val - u) :=
      mul_nonneg (sq_nonneg _) hi.le
    refine ⟨add_nonneg pos rr, fun hz j hj => ?_⟩
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg pos rr).mp hz
    rcases mem_insert.mp hj with rfl | hj
    · simpa [hi.ne', sum_eq_zero (defn h1)] using h2
    exact defn h1 j hj

lemma pair_pos (x : Curve M) :
    0 ≤ x.pair x ∧ (x.pair x = 0 → x = 0) := by
  have he : x.pair x = x.tail univ 0 := by simp [tail, pair, eval, mul_sum]
  rw [he]
  have h := x.tail_pos univ 0 (fun i _ => i.pos)
  exact ⟨h.1, fun hz => Curve.ext <| funext fun i => h.2 hz i (mem_univ _)⟩

@[instance_reducible] def core : InnerProductSpace.Core ℝ (Curve M) where
  inner := pair
  conj_inner_symm x y := pair_comm y x
  add_left x y z := by simp [pair, add_mul, sum_add_distrib]
  smul_left x y r := by simp [pair, mul_assoc, mul_sum]
  re_inner_nonneg x := x.pair_pos.1
  definite x := x.pair_pos.2

instance : NormedAddCommGroup (Curve M) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ core

instance : InnerProductSpace ℝ (Curve M) :=
  InnerProductSpace.ofCore core.toCore

instance : FiniteDimensional ℝ (Curve M) := linearEquiv.symm.finiteDimensional
instance : CompleteSpace (Curve M) := FiniteDimensional.complete ℝ _

lemma pair_eq_inner (x y : Curve M) : x.pair y = ⟪x, y⟫ := rfl

lemma pair_self (x : Curve M) : x.pair x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

@[simp] lemma inner_tent_left (i : M.Index) (x : Curve M) : ⟪tent i, x⟫ = x.eval i.val :=
  x.tent_pair i

lemma inner_tent_right (x : Curve M) (i : M.Index) : ⟪x, tent i⟫ = x.eval i.val := by
  rw [real_inner_comm, inner_tent_left]

lemma norm_tent_sq (i : M.Index) : ‖tent i‖ ^ 2 = i.val := by
  simp [← pair_self]

lemma norm_tent (i : M.Index) : ‖tent i‖ = Real.sqrt i.val :=
  (Real.sqrt_sq (norm_nonneg _)).symm.trans <| by rw [norm_tent_sq]

lemma eval_le (x : Curve M) (i : M.Index) : |x.eval i.val| ≤ Real.sqrt i.val * ‖x‖ := by
  rw [← inner_tent_left, ← norm_tent]
  exact abs_real_inner_le_norm _ _

lemma eval_ext {x y : Curve M} (h : ∀ i : M.Index, x.eval i.val = y.eval i.val) : x = y := by
  have : (x - y).pair (x - y) = 0 := by simp [pair, h]
  exact sub_eq_zero.mp ((x - y).pair_pos.2 this)

def valueEquiv : Curve M ≃ₗ[ℝ] (M.Index → ℝ) :=
  LinearMap.linearEquivOfInjective
    { toFun := fun x i => x.eval i.val
      map_add' := fun _ _ => funext fun _ => eval_add ..
      map_smul' := fun _ _ => funext fun _ => eval_smul .. }
    (fun _ _ h => eval_ext (congrFun h)) linearEquiv.finrank_eq

@[simp] lemma valueEquiv_apply (x : Curve M) (i : M.Index) :
    valueEquiv x i = x.eval i.val := rfl

@[simp] lemma eval_valueEquiv_symm (f : M.Index → ℝ) (i : M.Index) :
    (valueEquiv.symm f).eval i.val = f i :=
  congrFun (valueEquiv.apply_symm_apply f) i

section
variable {X : Type*} [TopologicalSpace X] {f : X → Curve M} {s : X → ℝ}

@[fun_prop]
lemma continuous_curv (hf : Continuous f) :
    Continuous (fun x => (f x).curv) :=
  linearEquiv.toContinuousLinearEquiv.continuous.comp hf

@[fun_prop]
lemma continuous_eval (hf : Continuous f) (hs : Continuous s) :
    Continuous (fun x => (f x).eval (s x)) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_curv hf)).mul (continuous_const.min hs)

end

end OAI.NumberTheory.Langlands.BlochKato.Curve
