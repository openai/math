module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Minor

/-!
# Riemann–Roch determinant calculations

Laplace calculations, including the leaf recurrence (in forests this
computes the determinant, equivalently one could expand over matchings).
We also give the explicit star formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [RREnergy S] [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
variable {D E : Twist I P S} {s t : Finset I} {i j : I}

lemma rrDet_principal (D : Twist I P S) (s) : D.rrDet s = principalDet D.rrMatrix s := rfl

lemma rrDet_eq_submatrix (D : Twist I P S) (s : Finset I) [Fintype s] [DecidableEq s] :
    D.rrDet s = (D.rrMatrix.submatrix (fun i : s => i.val) (fun i : s => i.val)).det :=
  principalDet.eq_submatrix _ _

lemma rrDet_univ [Fintype I] [DecidableEq I] (D : Twist I P S) :
    D.rrDet Finset.univ = D.rrMatrix.det := principalDet.univ _

lemma rrMatrix_off_null (ne : i ≠ j) (hn : D.seam i j ∈ nulls S) :
    D.rrMatrix i j = 0 := by rw [rrMatrix_off D ne, RREnergy.eq_zero.mpr hn, Real.sqrt_zero]

lemma rrDet_reindex {I' P' S' : Type*} [AddCommGroup S'] [PartialOrder S']
    [SeamFlip S'] [Nulls S'] [RREnergy S'] [AddCommGroup P'] [PartialOrder P']
    [Mass P' ℝ] [Mass S' ℝ] {E : Twist I' P' S'} {t : Finset I'}
    (e : s ≃ t) (hw : ∀ i : s, D.width i = E.width (e i))
    (he : ∀ i j : s, rrEnergy (D.seam i j) = rrEnergy (E.seam (e i) (e j))) :
    D.rrDet s = E.rrDet t := by
  apply principalDet.reindex e
  intro i j
  by_cases h : i = j
  · subst j; rw [rrMatrix_diag, rrMatrix_diag, hw]
  · rw [rrMatrix_off D (Subtype.coe_injective.ne h),
      rrMatrix_off E (Subtype.coe_injective.ne (e.injective.ne h)), he]

lemma rrDet_congr (hw : ∀ i ∈ s, D.width i = E.width i)
    (he : ∀ i ∈ s, ∀ j ∈ s, rrEnergy (D.seam i j) = rrEnergy (E.seam i j)) :
    D.rrDet s = E.rrDet s :=
  rrDet_reindex (.refl _) (fun i => hw i i.2) (fun i j => he i i.2 j j.2)

lemma rrDet_null (hn : D.seam.NullOn s) : D.rrDet s = ∏ i ∈ s, D.width i := by
  rw [rrDet_principal, principalDet.diagonal
    (fun i hi j hj ne => rrMatrix_off_null (Ne.symm ne) (hn i hi j hj))]
  simp

@[simp] lemma rrDet_empty (D : Twist I P S) : D.rrDet ∅ = 1 := principalDet.empty _

@[simp] lemma rrDet_singleton (D : Twist I P S) (i) : D.rrDet {i} = D.width i := by
  rw [rrDet_principal, principalDet.singleton, rrMatrix_diag]

section

variable [DecidableEq I]

lemma rrDet_change (hi : i ∈ s)
    (hw : ∀ j ∈ s, j ≠ i → D.width j = E.width j)
    (he : ∀ j ∈ s, ∀ k ∈ s, rrEnergy (D.seam j k) = rrEnergy (E.seam j k)) :
    D.rrDet s = E.rrDet s + (D.width i - E.width i) * E.rrDet (s.erase i) := by
  rw [← rrMatrix_diag, ← rrMatrix_diag E]
  apply principalDet.change_diag hi
  intro j hj k hk hor
  by_cases ne : j = k
  · subst k
    rw [rrMatrix_diag, rrMatrix_diag, hw j hj (or_self_iff.mp hor)]
  · rw [rrMatrix_off D ne, rrMatrix_off E ne, he j hj k hk]

lemma rrDet_union (hd : Disjoint s t)
    (hz : ∀ i ∈ s, ∀ j ∈ t, D.seam i j ∈ nulls S) :
    D.rrDet (s ∪ t) = D.rrDet s * D.rrDet t :=
  principalDet.union hd fun i hi j hj =>
    rrMatrix_off_null (fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hj)) (hz i hi j hj)

lemma rrDet_isolated (hi : i ∈ s) (hz : ∀ j ∈ s, D.seam i j ∈ nulls S) :
    D.rrDet s = D.width i * D.rrDet (s.erase i) := by
  rw [← rrMatrix_diag]
  exact principalDet.row hi fun j hj ne => rrMatrix_off_null (Ne.symm ne) (hz j hj)

/-- Leaf recurrence. For forests, the RHS terms correspond to matchings
where `i` is left unmatched or is matched to `j`. -/
lemma rrDet_leaf (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (hl : ∀ k ∈ s, k ≠ j → D.seam i k ∈ nulls S) :
    D.rrDet s =
      D.width i * D.rrDet (s.erase i) -
        rrEnergy (D.seam i j) * D.rrDet ((s.erase i).erase j) := by
  have hz (k) (hk : k ∈ s) (h : k ≠ i) (hj' : k ≠ j) :
      D.rrMatrix i k = 0 ∧ D.rrMatrix k i = 0 := by
    have he := rrMatrix_off_null h.symm (hl k hk hj')
    refine ⟨he, ?_⟩
    rw [← rrMatrix_transpose, Matrix.transpose_apply, he]
  simp only [rrDet_principal]
  rw [principalDet.leaf hi hj ne hz, rrMatrix_diag, rrMatrix_off D ne, rrMatrix_off D ne.symm,
    D.seam.rrEnergy_symm j i, Real.mul_self_sqrt (RREnergy.nonneg _)]

lemma rrDet_pair (D : Twist I P S) (ne : i ≠ j) :
    D.rrDet {i, j} = D.width i * D.width j - rrEnergy (D.seam i j) := by
  rw [rrDet_leaf (by simp) (by simp) ne (by simp)]
  simp [ne]

lemma rrStar_eq (D : Twist I P S) (s : Finset I) (i) :
    D.rrStar s i = ∏ j ∈ s, D.width j -
      ∑ j ∈ s.erase i, rrEnergy (D.seam i j) * ∏ k ∈ (s.erase i).erase j, D.width k := by
  rename_i d
  rw [Subsingleton.elim d (Classical.typeDecidableEq I)]
  rfl

lemma rrStar_leaf (D : Twist I P S) (hj : j ∈ s) (ne : j ≠ i) :
    D.rrStar s i =
      D.width j * D.rrStar (s.erase j) i -
        rrEnergy (D.seam i j) * ∏ k ∈ (s.erase j).erase i, D.width k := by
  have hj' := Finset.mem_erase.mpr ⟨ne,hj⟩
  rw [rrStar_eq, rrStar_eq, Finset.erase_right_comm (a := j),
    ← Finset.sum_erase_add _ _ hj', mul_sub, Finset.mul_prod_erase _ _ hj, ← sub_sub,
    Finset.mul_sum]
  apply congrArg (fun x => (∏ k ∈ s, D.width k) - x - _)
  apply Finset.sum_congr rfl
  intro k hk
  have hj'' : j ∈ (s.erase i).erase k :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm,hj'⟩
  rw [mul_left_comm (D.width j), Finset.erase_right_comm (a := j),
    Finset.mul_prod_erase _ _ hj'']

end

lemma rrDet_star (hi : i ∈ s) (h : D.seam.StarOn s i) :
    D.rrDet s = D.rrStar s i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases (s.erase i).eq_empty_or_nonempty with he | ⟨j,hj⟩
    · rcases (Finset.erase_eq_empty_iff ..).mp he with rfl | rfl
      · simp at hi
      · simp [rrStar]
    · have ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
      have hi' := Finset.mem_erase.mpr ⟨ne.symm,hi⟩
      have h' : D.seam.StarOn ↑(s.erase j) i := h.mono (Finset.erase_subset ..)
      rw [rrDet_leaf hj' hi ne (SeamTuple.starOn_iff.mp h j hj' ne),
        ih _ (Finset.erase_ssubset hj') hi' h',
        rrDet_null (SeamTuple.starOn_iff_erase.mp h'),
        rrStar_leaf D hj' ne, D.seam.rrEnergy_symm j i]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
