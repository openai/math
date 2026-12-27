module
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper triangular reduction by shear operations

The hypothesis on the ring inclusion holds e.g. for the inclusion of
a valuation ring into its fraction field; also for simple functions
valued in such rings.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Matrix

variable {R S I : Type*} [CommRing R] [CommRing S] (f : R →+* S)
variable [LinearOrder I] [Fintype I] [DecidableEq I]

/-- If any pair `(a,b)` can be made to end in zero by two shears over
the smaller ring, one can upper triangularize any matrix via column
operations over that ring. -/
lemma shear_upper
    (h : ∀ a b, ∃ x y, b + f y * (a + f x * b) = 0)
    (A : Matrix I I S) :
    ∃ H : Matrix I I R, H.det = 1 ∧ (A * H.map f).BlockTriangular id := by
  let good (s : Finset I) (H : Matrix I I R) :=
    H.det = 1 ∧ ∀ i ∈ s, ∀ j, j < i → (A * H.map f) i j = 0
  suffices hs : ∀ s, ∃ H, good s H by
    obtain ⟨H,d,g⟩ := hs Finset.univ
    exact ⟨H,d,fun i j => g i (Finset.mem_univ i) j⟩
  intro s
  refine Finset.induction_on_min_value id (motive := fun s => ∃ H, good s H) s
    ⟨1,det_one,by simp⟩ ?_
  intro i s hi hmin ih
  have map_tr (k l : I) (x) :
      (transvection k l x).map f = transvection k l (f x) := by
    rw [transvection, Matrix.map_add, Matrix.map_single, Matrix.map_one]
    rfl
    all_goals simp
  suffices hrow : ∀ t : Finset I, (∀ j ∈ t, j < i) →
      ∃ H, good s H ∧ ∀ j ∈ t, (A * H.map f) i j = 0 by
    obtain ⟨H,hH,hj⟩ := hrow (Finset.univ.filter (· < i)) (by simp)
    refine ⟨H,hH.1,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact fun j jl => hj j (by simp [jl])
    · exact hH.2 k hk
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨H,hH⟩ := ih
    exact fun _ => ⟨H,hH,by simp⟩
  | @insert j t hj jt =>
    intro ht
    have ht' := fun k h => ht k (Finset.mem_insert_of_mem h)
    obtain ⟨H,⟨det,hs⟩,row⟩ := jt ht'
    have ji := ht j (Finset.mem_insert_self ..)
    obtain ⟨x,y,hxy⟩ := h ((A * H.map f) i i) ((A * H.map f) i j)
    refine ⟨H * transvection j i x * transvection i j y, ⟨?_,?_⟩,?_⟩
    · rw [det_mul, det_mul, det, det_transvection_of_ne _ _ ji.ne,
        det_transvection_of_ne _ _ ji.ne', one_mul, one_mul]
    all_goals simp only [Matrix.map_mul, map_tr, ← Matrix.mul_assoc]
    · intro k hk l lk
      have ik : i < k := lt_of_le_of_ne (hmin k hk) (by exact fun e => hi (e ▸ hk))
      by_cases lj : l = j
      · subst l
        rw [mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ ji.ne,
          mul_transvection_apply_same, hs k hk j lk, hs k hk i ik, mul_zero, add_zero,
          mul_zero, add_zero]
      rw [mul_transvection_apply_of_ne _ _ _ _ lj]
      by_cases li : l = i
      · subst l
        rw [mul_transvection_apply_same, hs k hk i ik, hs k hk j (ji.trans ik),
          mul_zero, add_zero]
      rw [mul_transvection_apply_of_ne _ _ _ _ li, hs k hk l lk]
    · intro k hk
      rcases Finset.mem_insert.mp hk with kj|h
      · subst k
        rw [mul_transvection_apply_same, mul_transvection_apply_of_ne _ _ _ _ ji.ne,
          mul_transvection_apply_same, hxy]
      have kj : k ≠ j := fun e => hj (e ▸ h)
      rw [mul_transvection_apply_of_ne _ _ _ _ kj, mul_transvection_apply_of_ne _ _ _ _
        (ht' k h).ne, row k h]

lemma upper_inverse (A : (Matrix I I S)ˣ) (h : A.val.BlockTriangular id) :
    (A⁻¹).val.BlockTriangular id := by
  rw [Matrix.coe_units_inv]
  let := A.isUnit.invertible
  exact blockTriangular_inv_of_blockTriangular h

lemma upper_mul_inverse (A : (Matrix I I S)ˣ) (h : A.val.BlockTriangular id) (i : I) :
    A.val i i * (A⁻¹).val i i = 1 := by
  have e : (A.val * (A⁻¹).val) i i = 1 := by rw [Units.mul_inv,one_apply_eq]
  rw [mul_apply, Fintype.sum_eq_single i] at e
  · exact e
  · intro j hj
    rcases lt_or_gt_of_ne hj with hji|hij
    · rw [h hji, zero_mul]
    · rw [upper_inverse A h hij, mul_zero]

lemma upper_det (A : Matrix I I S) (h : A.BlockTriangular id) :
    A.det = ∏ i, A i i :=
  _root_.Matrix.det_of_isUpperTriangular h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
