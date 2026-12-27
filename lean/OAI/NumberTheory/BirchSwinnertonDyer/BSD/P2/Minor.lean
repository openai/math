module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Principal minors and sparse expansions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Matrix

variable {I J R : Type*} [CommRing R]

open scoped Classical in
/-- Principal minor. -/
def principalDet (M : Matrix I I R) (s : Finset I) : R :=
  (M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det

namespace principalDet

variable {M N : Matrix I I R} {s t : Finset I} {i j : I}

private lemma det_congr {d d' : DecidableEq I} {e e' : Fintype I} (M : Matrix I I R) :
    @det _ d e _ _ M = @det _ d' e' _ _ M := by
  rw [Subsingleton.elim d d', Subsingleton.elim e e']

lemma eq_submatrix (M : Matrix I I R) (s : Finset I) [Fintype s] [DecidableEq s] :
    principalDet M s = (M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  exact det_congr _


lemma equiv [Fintype J] [DecidableEq J] (M : Matrix I I R) (e : J ≃ s) :
    principalDet M s = (M.submatrix (fun j => e j) (fun j => e j)).det := by
  classical
  rw [eq_submatrix, ← det_submatrix_equiv_self e]
  rfl

lemma congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = N i j) :
    principalDet M s = principalDet N s := by
  classical
  unfold principalDet
  exact congrArg det (Matrix.ext fun i j => h _ i.2 _ j.2)

lemma reindex {t : Finset J} {N : Matrix J J R}
    (e : s ≃ t) (h : ∀ i j : s, M i j = N (e i) (e j)) :
    principalDet M s = principalDet N t := by
  classical
  rw [equiv _ e]
  exact congrArg det (Matrix.ext h)

lemma univ [Fintype I] [DecidableEq I] (M : Matrix I I R) :
    principalDet M Finset.univ = M.det := by
  let e : I ≃ (Finset.univ : Finset I) :=
    ⟨fun i => ⟨i,Finset.mem_univ _⟩, fun i => i, fun _ => rfl, fun _ => rfl⟩
  exact equiv M e

@[simp] lemma transpose (M : Matrix I I R) (s) :
    principalDet Mᵀ s = principalDet M s := by
  classical
  unfold principalDet
  rw [← transpose_submatrix, det_transpose]

@[simp] lemma empty (M : Matrix I I R) : principalDet M ∅ = 1 := by
  rw [eq_submatrix,det_isEmpty]

@[simp] lemma singleton (M : Matrix I I R) (i : I) : principalDet M {i} = M i i := by
  unfold principalDet
  simp


lemma union [DecidableEq I] (hd : Disjoint s t)
    (h : ∀ i ∈ s, ∀ j ∈ t, M i j = 0) :
    principalDet M (s ∪ t) = principalDet M s * principalDet M t := by
  let e : s ⊕ t ≃ (s ∪ t : Finset I) :=
    (Equiv.Set.union (Finset.disjoint_coe.mpr hd)).symm.trans
      (Set.equivOfEq (Finset.coe_union ..).symm)
  rw [equiv _ e, eq_submatrix, eq_submatrix, ← det_fromBlocks_zero₁₂ _
      (M.submatrix (fun i : t => i.val) (fun j : s => j.val))]
  apply congrArg det
  ext (i|i) (j|j) <;> try rfl
  exact h _ i.2 _ j.2

lemma diagonal (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → M i j = 0) :
    principalDet M s = ∏ i ∈ s, M i i := by
  classical
  rw [eq_submatrix, ← Finset.prod_attach]
  change _ = ∏ i : s, M i i
  rw [← det_diagonal]
  apply congrArg det
  ext i j
  by_cases hj : j = i
  · subst j; simp
  · rw [diagonal_apply_ne _ (Ne.symm hj)]
    exact h _ i.2 _ j.2 (fun e => hj (Subtype.ext e))

variable [DecidableEq I]

lemma row (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → M i j = 0) :
    principalDet M s = M i i * principalDet M (s.erase i) := by
  have hd : Disjoint ({i} : Finset I) (s.erase i) := by simp
  have hz : ∀ x ∈ ({i} : Finset I), ∀ y ∈ s.erase i, M x y = 0 := by
    simp only [Finset.mem_singleton, Finset.mem_erase]
    rintro _ rfl y ⟨ne,hy⟩
    exact h y hy ne
  simpa [hi] using union hd hz

lemma col (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → M j i = 0) :
    principalDet M s = M i i * principalDet M (s.erase i) := by
  simpa using row (M := M.transpose) hi h

lemma updateRow_add (M : Matrix I I R) (hi : i ∈ s) (v w : I → R) :
    principalDet (M.updateRow i (v+w)) s =
      principalDet (M.updateRow i v) s + principalDet (M.updateRow i w) s := by
  let c := fun x : s => x.val
  have h (v : I → R) :
      (M.updateRow i v).submatrix c c =
      (M.submatrix c c).updateRow ⟨i,hi⟩ (v ∘ c) := by
    ext ⟨x,hx⟩ y
    simp [c,updateRow_apply]
  rw [eq_submatrix, eq_submatrix, eq_submatrix, h, h, h]
  exact det_updateRow_add _ _ (v ∘ c) (w ∘ c)

lemma change_diag (hi : i ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, (x ≠ i ∨ y ≠ i) → M x y = N x y) :
    principalDet M s = principalDet N s + (M i i - N i i) * principalDet N (s.erase i) := by
  have he : principalDet M s = principalDet (N.updateRow i (N i + (M i - N i))) s := by
    apply congr
    intro x hx y hy
    rw [updateRow_apply]
    split
    · subst x
      simp
    · exact h x hx y hy (.inl ‹_›)
  rw [he, updateRow_add _ hi, updateRow_eq_self]
  let K := N.updateRow i (M i - N i)
  have hz (y) (hy : y ∈ s) (ne : y ≠ i) : K i y = 0 := by
    simp [K,h i hi y hy (.inr ne)]
  have hk : principalDet K (s.erase i) = principalDet N (s.erase i) :=
    congr (fun x hx y _ => by simp [K,(Finset.mem_erase.mp hx).1])
  rw [row hi hz, hk]
  simp [K]

lemma swap_cols (M : Matrix I I R) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    principalDet (M.submatrix id (Equiv.swap i j)) s = -principalDet M s := by
  let a : s := ⟨i,hi⟩
  let b : s := ⟨j,hj⟩
  have hab : a ≠ b := fun e => ne (congrArg Subtype.val e)
  let c := fun x : s => x.val
  have he : (M.submatrix id (Equiv.swap i j)).submatrix c c =
      (M.submatrix c c).submatrix id (Equiv.swap a b) := by
    ext x y
    by_cases ha : y = a
    · subst y; simp [c,a,b]
    by_cases hb : y = b
    · subst y; simp [c,a,b]
    have ha' : c y ≠ i := fun e => ha (Subtype.ext e)
    have hb' : c y ≠ j := fun e => hb (Subtype.ext e)
    simp [Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne ha' hb']
  rw [eq_submatrix,eq_submatrix,he,det_permute',Equiv.Perm.sign_swap hab]
  simp [c]

/-- Paired deletion of a leaf. -/
lemma leaf_zero (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (h : ∀ k ∈ s, k ≠ j → M i k = 0 ∧ M k i = 0) :
    principalDet M s = -(M i j * M j i * principalDet M ((s.erase i).erase j)) := by
  let N := M.submatrix id (Equiv.swap i j)
  have hz (k) (hk : k ∈ s) (hi' : k ≠ i) : N i k = 0 := by
    by_cases hj' : k = j
    · subst k
      simpa [N] using (h i hi ne).1
    · simpa [N,Equiv.swap_apply_of_ne_of_ne hi' hj'] using (h k hk hj').1
  have hz' (k) (hk : k ∈ s.erase i) (hne : k ≠ j) : N k j = 0 := by
    simpa [N] using (h k (Finset.mem_of_mem_erase hk) hne).2
  have he : principalDet N ((s.erase i).erase j) = principalDet M ((s.erase i).erase j) := by
    apply congr
    simp only [Finset.mem_erase]
    rintro x _ y ⟨hj',hi',-⟩
    simp [N,Equiv.swap_apply_of_ne_of_ne hi' hj']
  rw [← neg_inj, neg_neg, ← swap_cols M hi hj ne, row hi hz,
      col (Finset.mem_erase.mpr ⟨ne.symm,hj⟩) hz', he]
  simp [N,mul_assoc]

lemma leaf (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (h : ∀ k ∈ s, k ≠ i → k ≠ j → M i k = 0 ∧ M k i = 0) :
    principalDet M s =
      M i i * principalDet M (s.erase i) -
        M i j * M j i * principalDet M ((s.erase i).erase j) := by
  let N := M.updateRow i (fun k => if k = i then 0 else M i k)
  have hd (x) (_ : x ∈ s) (y) (_ : y ∈ s) (hne : x ≠ i ∨ y ≠ i) : M x y = N x y := by
    by_cases hx : x = i
    · subst x
      have hy : y ≠ i := hne.resolve_left (not_not.mpr rfl)
      simp [N,hy]
    · simp [N,hx]
  have hz (k) (hk : k ∈ s) (hne : k ≠ j) : N i k = 0 ∧ N k i = 0 := by
    by_cases hk' : k = i
    · subst k; simp [N]
    · simpa [N,hk'] using h k hk hk' hne
  have he {t} (h : i ∉ t) : principalDet N t = principalDet M t := by
    apply congr
    intro x hx y _
    have hx' : x ≠ i := by rintro rfl; exact h hx
    simp [N,hx']
  rw [change_diag hi hd, leaf_zero hi hj ne hz, he (by simp), he (by simp)]
  simp [N,ne.symm,sub_eq_add_neg,add_comm]

end principalDet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
