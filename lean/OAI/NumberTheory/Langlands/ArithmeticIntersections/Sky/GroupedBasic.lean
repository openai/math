module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EntropySplit

/-! # Weighted product metric -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K : LabelKit} {R : Arith}
  (N : Sky K R) [N.Grouped]
  {A B : Lab K} {v w : R.Place} {ι : Type} {f : ι → R.Place}

theorem dist_le_mul_of_parts (hg : v.Groups f) (x y a b : State (N.loc v) A)
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, dist (N.res (f i) x) (N.res (f i) y) ≤
      t * dist (N.res (f i) a) (N.res (f i) b)) :
    dist x y ≤ t * dist a b := by
  have := hg.finite
  let := Fintype.ofFinite ι
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ v.weight_pos
  rw [Grouped.dist_sq hg, mul_pow, mul_left_comm, Grouped.dist_sq hg, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (t^2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h i) _) (f i).weight_pos.le

theorem dist_le_of_parts (hg : v.Groups f) {x y a b : State (N.loc v) A}
    (h : ∀ i, dist (N.res (f i) x) (N.res (f i) y) ≤
      dist (N.res (f i) a) (N.res (f i) b)) :
    dist x y ≤ dist a b := by
  simpa using N.dist_le_mul_of_parts hg x y a b zero_le_one (by simpa)

theorem eq_of_parts (hg : v.Groups f) {x y : State (N.loc v) A}
    (h : ∀ i, N.res (f i) x = N.res (f i) y) : x = y := by
  have : dist x y ≤ dist y y := N.dist_le_of_parts hg (by simp [h])
  simpa using this

theorem res_interp (hw : w.SectorOf v) (x y : State (N.loc v) A) (t : ℝ) :
    N.res w (interp x y t) = interp (N.res w x) (N.res w y) t := by
  rcases le_total t 0 with ht|ht
  · rw [interp_of_nonpos _ _ ht, interp_of_nonpos _ _ ht]
  rcases le_total 1 t with ht'|ht'
  · rw [interp_of_one_le _ _ ht', interp_of_one_le _ _ ht']
  obtain ⟨ι,f,hg,i,rfl⟩ := hw
  obtain ⟨z,hz⟩ := Grouped.exists_state hg
    (fun i => interp (N.res (f i) x) (N.res (f i) y) t)
  have : z = interp x y t := by
    refine eq_interp ht ht' (N.dist_le_mul_of_parts hg _ _ _ _ ht ?_)
      (N.dist_le_mul_of_parts hg _ _ _ _ (sub_nonneg.mpr ht') ?_)
    · intro i; rw [hz, dist_interp_left _ _ ht ht']
    · intro i; rw [hz, dist_interp_right _ _ ht ht']
  exact this ▸ hz i

theorem split_res (hw : w.SectorOf v) (x : State (N.loc v) (A.prod B)) :
    split (N.res w x) = (N.res w (split x).1, N.res w (split x).2) := by
  obtain ⟨ι,f,hg,i,rfl⟩ := hw
  obtain ⟨a,ha⟩ := Grouped.exists_state hg (fun i => (split (N.res (f i) x)).1)
  obtain ⟨b,hb⟩ := Grouped.exists_state hg (fun i => (split (N.res (f i) x)).2)
  have : split x = (a,b) := by
    refine split_eq_of_min _ _ _ fun _ _ => N.dist_le_of_parts hg (fun i => ?_)
    have h := N.restricts (hg.sector i)
    rw [h.tens, h.tens, ha, hb]
    exact splitProj_min ..
  rw [this, ha, hb]

theorem dist_res_sq_le (hw : w.SectorOf v) (x y : State (N.loc v) A) :
    w.weight * dist (N.res w x) (N.res w y) ^ 2 ≤ v.weight * dist x y ^ 2 := by
  obtain ⟨ι,f,hg,i,rfl⟩ := hw
  have := hg.finite
  let := Fintype.ofFinite ι
  rw [Grouped.dist_sq hg]
  exact Finset.single_le_sum (f := fun i => (f i).weight * dist (N.res (f i) x) (N.res (f i) y) ^ 2)
    (fun j _ => mul_nonneg (f j).weight_pos.le (sq_nonneg _)) (Finset.mem_univ i)

theorem continuous_res (hw : w.SectorOf v) (A) :
    Continuous (N.res w : State (N.loc v) A → _) := by
  let k : NNReal := ⟨Real.sqrt (v.weight / w.weight),Real.sqrt_nonneg _⟩
  apply LipschitzWith.continuous (K := k)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  apply le_of_sq_le_sq _ (mul_nonneg k.property dist_nonneg)
  rw [mul_pow, show k.val = Real.sqrt _ from rfl,
    Real.sq_sqrt (div_nonneg v.weight_pos.le w.weight_pos.le),
    div_mul_eq_mul_div, le_div_iff₀' w.weight_pos]
  exact N.dist_res_sq_le hw x y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
