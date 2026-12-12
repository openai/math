module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Column skeletons from generalized inverses

A generalized inverse supported on selected rows identifies a basis of the
column space and a complementary basis of the kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.LinearAlgebra.Matrix

open _root_.Matrix

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- A generalized inverse with rows supported on the selected column indices.
The inverse sends each selected column to its coordinate vector. -/
structure IsColumnSkeleton (A : Matrix m n K) (s : Finset n) (X : Matrix n m K) : Prop where
  axa : A * X * A = A
  support (i) (h : i ∉ s) (j) : X i j = 0
  pivot [DecidableEq n] (j) (h : j ∈ s) (i) : (X * A) i j = if i = j then 1 else 0

namespace IsColumnSkeleton
variable {A : Matrix m n K} {s : Finset n} {X : Matrix n m K}

theorem map (h : IsColumnSkeleton A s X) {L : Type*} [Field L] (f : K →+* L) :
    IsColumnSkeleton (A.map f) s (X.map f) where
  axa := by rw [← Matrix.map_mul, ← Matrix.map_mul, h.axa]
  support i hi j := by rw [map_apply, h.support i hi, map_zero]
  pivot j hj i := by rw [← Matrix.map_mul, map_apply, h.pivot j hj]; split <;> simp

theorem solve_iff (h : IsColumnSkeleton A s X) (b : m → K) :
    (∃ x, A *ᵥ x = b) ↔ A *ᵥ X *ᵥ b = b :=
  ⟨by rintro ⟨x, rfl⟩; rw [mulVec_mulVec, mulVec_mulVec, h.axa], fun ha => ⟨_, ha⟩⟩

theorem linearIndependent_cols (h : IsColumnSkeleton A s X) : LinearIndependent K (fun i : s => A.col i) := by
  classical
  apply LinearIndependent.of_comp X.mulVecLin
  convert! (Pi.basisFun K n).linearIndependent.comp (fun i : s => (i : n)) Subtype.val_injective using 1
  ext j i
  change (X * A) i j = Pi.basisFun K n j i
  rw [h.pivot _ j.prop, Pi.basisFun_apply, Pi.single_apply]

theorem span (h : IsColumnSkeleton A s X) :
    Submodule.span K (Set.range fun i : s => A.col i) =
      Submodule.span K (Set.range A.col) := by
  refine le_antisymm (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  rw [← A.range_mulVecLin]
  intro b hb
  rw [← (h.solve_iff b).mp hb, ← vecMul_transpose A, vecMul_eq_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · have : (X *ᵥ b) i = 0 := by simp [mulVec, dotProduct, h.support i hi]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

theorem rank (h : IsColumnSkeleton A s X) : A.rank = s.card := by
  rw [A.rank_eq_finrank_span_cols, ← h.span, finrank_span_eq_card h.linearIndependent_cols, Fintype.card_coe]

theorem range_kernel [DecidableEq n] (h : IsColumnSkeleton A s X) :
    LinearMap.range (1 - X * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change A *ᵥ (1 - X * A) *ᵥ x = 0
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.axa,
      sub_self, zero_mulVec]
  · intro x (hx : A *ᵥ x = 0)
    use x
    change (1 - X * A) *ᵥ x = x
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]

theorem dual [DecidableEq n] (h : IsColumnSkeleton A s X) :
    IsColumnSkeleton (1 - X * A) sᶜ (diagonal (fun i => if i ∈ s then 0 else 1)) := by
  let B := 1 - X * A
  let D : Matrix n n K := diagonal (fun i => if i ∈ s then 0 else 1)
  have e : D * B = D := by
    ext i j
    rw [show D = diagonal _ from rfl, diagonal_mul, diagonal_apply]
    by_cases hi : i ∈ s
    · simp [hi]
    · have z : (X * A) i j = 0 := by simp [mul_apply, h.support i hi]
      simp [B, z, hi, one_apply]
  change IsColumnSkeleton B _ D
  constructor
  · rw [Matrix.mul_assoc, e]
    ext i j
    rw [show D = diagonal _ from rfl, mul_diagonal]
    by_cases hj : j ∈ s
    · simp [hj, B, h.pivot j hj, one_apply]
    · simp [hj]
  · intro i hi j
    simp at hi
    simp [D, diagonal_apply, hi]
  · intro _ j hj i
    rw [e]
    by_cases hi : i = j
    · simp at hj; simp [D, hi, hj]
    · simp [D, hi]

theorem kernel [DecidableEq n] (h : IsColumnSkeleton A s X) :
    let v := fun j : (sᶜ : Finset n) => (1 - X * A).col j
    LinearIndependent K v ∧ Submodule.span K (Set.range v) = LinearMap.ker A.mulVecLin :=
  ⟨h.dual.linearIndependent_cols, h.dual.span.trans ((1-X*A).range_mulVecLin.symm.trans h.range_kernel)⟩

end IsColumnSkeleton

/-! ## Extending a partial column selection -/

namespace ColumnSelection

variable [DecidableEq m] [dec : DecidableEq n]

def square (A : Matrix m n K) (e : m → Option n) : Matrix m m K :=
  of fun i j => (e j).elim ((1 : Matrix m m K) i j) fun c => A i c

def pick (e : m → Option n) : Matrix n m K :=
  of fun i j => if e j = some i then 1 else 0

def selected (e : m → Option n) : Finset n :=
  Finset.univ.filter fun j => ∃ k, e k = some j

def Full (A : Matrix m n K) (e : m → Option n) : Prop :=
  ∀ i, e i = none → ∀ j,
    (square A (Function.update e i (some j))).det = 0

variable {A : Matrix m n K} {e : m → Option n}

omit [DecidableEq n] [Fintype n] in
lemma Full.out (h : Full A e) (hne : (square A e).det ≠ 0) (i) (hi : e i = none) (j) :
    ((square A e)⁻¹ * A) i j = 0 := by
  let B := square A e
  let R := B⁻¹ * A
  have br : B * R = A := by
    rw [show R = B⁻¹ * A from rfl, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne), Matrix.one_mul]
  have hm := B.det_updateCol_sum i (fun k => R k j)
  have eq : B.updateCol i (fun k => ∑ p, R p j • B k p) =
      square A (Function.update e i (some j)) := by
    ext k p
    by_cases he : p = i
    · simp only [he, updateCol_apply, ite_true, square, of_apply, Function.update_self, Option.elim_some]
      calc
        _ = (B * R) k j := by simp [mul_apply, mul_comm]
        _ = _ := by rw [br]
    · simp [he, square, B]
  rw [eq, h i hi j, smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_right hne

theorem Full.skeleton (h : Full A e) (hne : (square A e).det ≠ 0) :
    IsColumnSkeleton A (selected e) (pick e * (square A e)⁻¹) := by
  let B := square A e
  have hb : IsUnit B.det := isUnit_iff_ne_zero.mpr hne
  let X := pick e * B⁻¹
  change IsColumnSkeleton _ _ X
  constructor
  · calc
      _ = (A * pick e) * (B⁻¹ * A) := by simp only [X, Matrix.mul_assoc]
      _ = B * (B⁻¹ * A) := by
        ext i j
        conv_lhs => rw [Matrix.mul_apply]
        conv_rhs => rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        cases hk : e k
        · have he : (B⁻¹ * A) k j = 0 := h.out hne k hk j
          rw [he, mul_zero, mul_zero]
        · have he : (A * pick (K := K) e) i k = B i k := by
            simp [mul_apply, B, square, pick, hk]
          rw [he]
      _ = _ := by rw [← Matrix.mul_assoc, B.mul_nonsing_inv hb, Matrix.one_mul]
  · intro i hi j
    simp [selected] at hi
    simp [X, pick, mul_apply, hi]
  · intro d
    obtain rfl : dec = d := Subsingleton.elim _ _
    intro j hj i
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    have xb : X * B = pick e := by
      simp [X, Matrix.mul_assoc, B.nonsing_inv_mul hb]
    calc
      _ = (X * B) i k := by simp [mul_apply, B, square, hk]
      _ = _ := by rw [xb]; simp [pick, hk, eq_comm]

omit [DecidableEq n] [Fintype n] in
section

/-- Iterate for card m + 1 steps. -/
def Active (A : Matrix m n K) (t : ℕ) (e : m → Option n) : Prop :=
  (square A e).det ≠ 0 ∧
    (Full A e ∨ t ≤ (Finset.univ.filter fun i => (e i).isSome).card)

lemma start (A : Matrix m n K) : Active A 0 (fun _ => none) :=
  ⟨by change (1 : Matrix m m K).det ≠ 0; simp, .inr (Nat.zero_le _)⟩

lemma Active.step {t} (ha : Active A t e) (i : m) (j : n) (hi : e i = none)
    (hj : (square A (Function.update e i (some j))).det ≠ 0) :
    Active A (t+1) (Function.update e i (some j)) := by
  refine ⟨hj, .inr ?_⟩
  rcases ha.2 with h|h
  · exact (hj (h i hi j)).elim
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_lt h
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro k hk
    by_cases hki : k = i
    · simp [hki]
    simpa [hki] using hk
  · intro hs
    have := hs (x := i) (by simp)
    simp [hi] at this

lemma Active.done (ha : Active A (Fintype.card m + 1) e) : Full A e :=
  ha.2.resolve_right fun h => (Nat.not_succ_le_self _ (h.trans (Finset.card_le_univ _)))

end

end ColumnSelection

theorem IsColumnSkeleton.reindex {A : Matrix m n K} {s : Finset n} {X : Matrix n m K}
    (h : IsColumnSkeleton A s X)
    {m' n' : Type*} [Fintype m'] [Fintype n'] (e : m' ≃ m) (f : n' ≃ n) :
    IsColumnSkeleton (A.submatrix e f) (s.map f.symm.toEmbedding) (X.submatrix f e) where
  axa := by rw [submatrix_mul_equiv, submatrix_mul_equiv, h.axa]
  support i hi j := by
    rw [submatrix_apply]
    apply h.support
    exact fun hc => hi (Finset.mem_map.mpr ⟨_, hc, f.symm_apply_apply _⟩)
  pivot j hj i := by
    classical
    have : f j ∈ s := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj
      simpa using hj
    rw [submatrix_mul_equiv, submatrix_apply, h.pivot _ this]
    simp

end OAI.LinearAlgebra.Matrix
