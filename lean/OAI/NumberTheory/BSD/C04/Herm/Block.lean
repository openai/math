module
public import OAI.NumberTheory.BSD.C04.Herm.Pad

/-!
# Block diagonal Hermitian matrices

`Herm.block A B` is on axes `ι ⊕ κ`. Determinants, positive cone, clipped determinant,
inverse, quadratic form, span and padding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Function
open scoped Matrix

variable {ι κ ι' κ' R S : Type*}

theorem vecPad_inl [Zero R] (v : ι → R) :
    vecPad (.inl : ι ↪ ι ⊕ κ) v = Sum.elim v 0 := by
  symm
  refine eq_vecPad (fun _ => rfl) ?_
  rintro (i|j) h
  · exact False.elim (h ⟨i, rfl⟩)
  · rfl

theorem vecPad_inr [Zero R] (v : κ → R) :
    vecPad (.inr : κ ↪ ι ⊕ κ) v = Sum.elim (0 : ι → R) v := by
  symm
  refine eq_vecPad (fun _ => rfl) ?_
  rintro (i|j) h
  · rfl
  · exact False.elim (h ⟨j, rfl⟩)

namespace Herm

section Basic
variable [Ring R] [StarRing R]

theorem fromBlocks_zero (A : Herm ι R) (B : Herm κ R) :
    fromBlocks A 0 B = A.block B := by
  apply mat_injective
  rw [mat_fromBlocks, Matrix.conjTranspose_zero, mat_block]

theorem res_inl_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).res Sum.inl = A := rfl

theorem res_inr_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).res Sum.inr = B := rfl

theorem res_sumMap_block (A : Herm ι R) (B : Herm κ R)
    (f : ι' → ι) (g : κ' → κ) :
    (A.block B).res (Sum.map f g) = (A.res f).block (B.res g) := by
  ext (i|i) (j|j) <;> rfl

theorem reindex_sumCongr_block (A : Herm ι R) (B : Herm κ R)
    (f : ι ≃ ι') (g : κ ≃ κ') :
    (A.block B).reindex (Equiv.sumCongr f g) = (A.reindex f).block (B.reindex g) :=
  res_sumMap_block A B f.symm g.symm

theorem reindex_sumComm_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).reindex (Equiv.sumComm ι κ) = B.block A := by
  ext (i|i) (j|j) <;> rfl

theorem reindex_sumAssoc_block (A : Herm ι R) (B : Herm κ R) (C : Herm ι' R) :
    ((A.block B).block C).reindex (Equiv.sumAssoc ι κ ι') =
      A.block (B.block C) := by
  ext (i|i|i) (j|j|j) <;> rfl

theorem block_inj {A A' : Herm ι R} {B B' : Herm κ R} :
    A.block B = A'.block B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => ⟨congr_arg (res · Sum.inl) h, congr_arg (res · Sum.inr) h⟩,
    fun h => h.1 ▸ h.2 ▸ rfl⟩

theorem block_zero :
    (0 : Herm ι R).block (0 : Herm κ R) = 0 :=
  mat_injective Matrix.fromBlocks_zero

theorem block_one :
    (1 : Herm ι R).block (1 : Herm κ R) = 1 := by
  classical
  apply mat_injective
  rw [mat_block, mat_one, mat_one, mat_one, Matrix.fromBlocks_one]

theorem block_add_block (A A' : Herm ι R) (B B' : Herm κ R) :
    A.block B + A'.block B' = (A + A').block (B + B') := by
  apply mat_injective
  simp only [mat_add, mat_block, Matrix.fromBlocks_add, add_zero]

theorem pad_inl (A : Herm ι R) : A.pad .inl = A.block (0 : Herm κ R) := by
  refine (eq_pad (fun _ _ => rfl) ?_).symm
  rintro (i|i) h
  · exact False.elim (h ⟨i, rfl⟩)
  · rintro (j|j) <;> rfl

theorem pad_inr (B : Herm κ R) : B.pad .inr = (0 : Herm ι R).block B := by
  refine (eq_pad (fun _ _ => rfl) ?_).symm
  rintro (i|i) h
  · rintro (j|j) <;> rfl
  · exact False.elim (h ⟨i, rfl⟩)

theorem block_eq_pad_add_pad (A : Herm ι R) (B : Herm κ R) :
    A.block B = A.pad .inl + B.pad .inr := by
  rw [pad_inl, pad_inr, block_add_block, add_zero, zero_add]

theorem neg_block (A : Herm ι R) (B : Herm κ R) :
    -(A.block B) = (-A).block (-B) := by
  simp only [block_eq_pad_add_pad, pad_neg, neg_add]

theorem block_sub_block (A A' : Herm ι R) (B B' : Herm κ R) :
    A.block B - A'.block B' = (A - A').block (B - B') := by
  simp only [sub_eq_add_neg, neg_block, block_add_block]

theorem sum_block {I : Type*} (s : Finset I) (A : I → Herm ι R) (B : I → Herm κ R) :
    ∑ i ∈ s, (A i).block (B i) = (∑ i ∈ s, A i).block (∑ i ∈ s, B i) := by
  simp only [block_eq_pad_add_pad, pad_sum, Finset.sum_add_distrib]

theorem smul_block [Star S] [TrivialStar S] [SMulZeroClass S R] [StarModule S R]
    (s : S) (A : Herm ι R) (B : Herm κ R) :
    s • A.block B = (s • A).block (s • B) := by
  ext (i|i) (j|j) <;> simp

theorem pad_sumMap_block (A : Herm ι R) (B : Herm κ R)
    (f : ι ↪ ι') (g : κ ↪ κ') :
    (A.block B).pad (Embedding.sumMap f g) = (A.pad f).block (B.pad g) := by
  rw [block_eq_pad_add_pad, pad_add, block_eq_pad_add_pad]
  simp only [pad_pad]
  rfl

theorem reindex_sumEmpty_block [IsEmpty κ] (A : Herm ι R) (B : Herm κ R) :
    (A.block B).reindex (Equiv.sumEmpty ι κ) = A := rfl

theorem reindex_emptySum_block [IsEmpty ι] (A : Herm ι R) (B : Herm κ R) :
    (A.block B).reindex (Equiv.emptySum ι κ) = B := rfl

theorem map_block [Ring S] [StarRing S]
    (A : Herm ι R) (B : Herm κ R)
    (f : R → S) (hf : Semiconj f star star) (h0 : f 0 = 0) :
    (A.block B).map f hf = (A.map f hf).block (B.map f hf) := by
  ext (i|i) (j|j) <;> first | rfl | exact h0

theorem map_pad [Ring S] [StarRing S]
    (A : Herm ι R) (e : ι ↪ κ)
    (f : R → S) (hf : Semiconj f star star) (h0 : f 0 = 0) :
    (A.pad e).map f hf = (A.map f hf).pad e := by
  refine eq_pad (fun i j => ?_) (fun i hi j => ?_)
  · rw [map_apply, pad_in, map_apply]
  · rw [map_apply, pad_out_left _ _ hi, h0]

theorem push_block [Finite ι] [Finite κ]
    (A : Herm ι R) (B : Herm κ R) (M : Matrix ι' ι R) (N : Matrix κ' κ R) :
    (A.block B).push (Matrix.fromBlocks M 0 0 N) =
      (A.push M).block (B.push N) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply mat_injective
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

end Basic

section Cast
variable (S) [CommRing R] [StarRing R] [Ring S] [StarRing S] [Algebra R S] [StarModule R S]

theorem cast_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).cast S = (A.cast S).block (B.cast S) :=
  map_block A B _ _ (_root_.map_zero _)

theorem cast_pad (A : Herm ι R) (e : ι ↪ κ) :
    (A.pad e).cast S = (A.cast S).pad e :=
  map_pad A e _ _ (_root_.map_zero _)

end Cast

variable [Finite ι] [Finite κ]

section Ring
variable [Ring R] [StarRing R]

theorem trace_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).trace = A.trace + B.trace := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [trace_eq, trace_eq, trace_eq, Matrix.trace, Fintype.sum_sum_type]
  rfl

theorem quad_block (A : Herm ι R) (B : Herm κ R) (v : ι ⊕ κ → R) :
    (A.block B).quad v =
      A.quad (v ∘ Sum.inl) + B.quad (v ∘ Sum.inr) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [quad_eq, quad_eq, quad_eq, mat_block, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    dotProduct, Fintype.sum_sum_type]
  rfl

theorem quad_vecPad (A : Herm κ R) (e : ι ↪ κ) (v : ι → R) :
    A.quad (vecPad e v) = (A.res e).quad v := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hstar : star (vecPad e v) = vecPad e (star v) := by
    refine eq_vecPad (fun i => ?_) (fun i hi => ?_)
    · simp
    · simp [vecPad_of_notMem _ hi]
  rw [quad_eq, quad_eq, hstar, vecPad_dotProduct]
  congr 1
  funext i
  rw [Function.comp_apply, Matrix.mulVec, Matrix.mulVec, dotProduct_vecPad]
  rfl

theorem quad_block_inl (A : Herm ι R) (B : Herm κ R) (v : ι → R) :
    (A.block B).quad (vecPad .inl v) = A.quad v :=
  quad_vecPad _ _ _

theorem quad_block_inr (A : Herm ι R) (B : Herm κ R) (v : κ → R) :
    (A.block B).quad (vecPad .inr v) = B.quad v :=
  quad_vecPad _ _ _

variable [PartialOrder R] [IsOrderedAddMonoid R]

theorem block_nonneg_iff {A : Herm ι R} {B : Herm κ R} :
    0 ≤ A.block B ↔ 0 ≤ A ∧ 0 ≤ B := by
  refine ⟨fun h => ⟨res_nonneg h Sum.inl, res_nonneg h Sum.inr⟩, fun h => ?_⟩
  refine nonneg_iff_quad.mpr fun v => ?_
  rw [quad_block]
  exact add_nonneg (quad_nonneg h.1 _) (quad_nonneg h.2 _)

theorem block_le_block_iff {A A' : Herm ι R} {B B' : Herm κ R} :
    A.block B ≤ A'.block B' ↔ A ≤ A' ∧ B ≤ B' := by
  rw [← sub_nonneg, block_sub_block, block_nonneg_iff, sub_nonneg, sub_nonneg]

theorem PD.block {A : Herm ι R} {B : Herm κ R} (ha : A.PD) (hb : B.PD) :
    (A.block B).PD := by
  refine pd_iff_quad.mpr fun {v} hv => ?_
  rw [quad_block]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := by
      intro h
      apply hv
      funext i
      rcases i with i|i
      · exact congr_fun hl i
      · exact congr_fun h i
    exact add_pos_of_nonneg_of_pos (quad_nonneg ha.nonneg _) (hb.quad_pos hr)
  · exact add_pos_of_pos_of_nonneg (ha.quad_pos hl) (quad_nonneg hb.nonneg _)

theorem pd_block_iff {A : Herm ι R} {B : Herm κ R} :
    (A.block B).PD ↔ A.PD ∧ B.PD := by
  refine ⟨fun h => ?_, fun h => h.1.block h.2⟩
  rw [pd_iff] at h
  exact ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩

end Ring

section CommRing
variable [CommRing R] [StarRing R]

theorem det_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).det = A.det * B.det := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [det_eq, det_eq, det_eq, mat_block, Matrix.det_fromBlocks_zero₂₁]

theorem delta_block [PartialOrder R] [IsOrderedAddMonoid R]
    (A : Herm ι R) (B : Herm κ R) :
    (A.block B).delta = A.delta * B.delta := by
  by_cases ha : A.PD
  · by_cases hb : B.PD
    · rw [(ha.block hb).delta, ha.delta, hb.delta, det_block]
    · rw [delta_of_not hb, mul_zero]
      exact delta_of_not fun h => hb (pd_block_iff.mp h).2
  rw [delta_of_not ha, zero_mul]
  exact delta_of_not fun h => ha (pd_block_iff.mp h).1

theorem inv_block {A : Herm ι R} {B : Herm κ R}
    (ha : IsUnit A.det) (hb : IsUnit B.det) :
    (A.block B)⁻¹ = A⁻¹.block B⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [det_eq] at ha hb
  apply mat_injective
  rw [mat_inv, mat_block, mat_block, mat_inv, mat_inv]
  apply Matrix.inv_eq_right_inv
  simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ ha, Matrix.mul_nonsing_inv _ hb,
    Matrix.fromBlocks_one]

private theorem inv_zero_aux {A : Herm ι R} (ha : ¬ IsUnit A.det) :
    A⁻¹ = 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq] at ha
  apply mat_injective
  rw [mat_inv, mat_zero, Matrix.nonsing_inv_apply_not_isUnit _ ha]

theorem res_inl_inv_block (A : Herm ι R) {B : Herm κ R} (hb : IsUnit B.det) :
    (A.block B)⁻¹.res Sum.inl = A⁻¹ := by
  by_cases ha : IsUnit A.det
  · rw [inv_block ha hb, res_inl_block]
  have h : ¬ IsUnit (A.block B).det := by simp [det_block, ha]
  rw [inv_zero_aux ha, inv_zero_aux h]
  rfl

theorem res_inr_inv_block {A : Herm ι R} (B : Herm κ R) (ha : IsUnit A.det) :
    (A.block B)⁻¹.res Sum.inr = B⁻¹ := by
  by_cases hb : IsUnit B.det
  · rw [inv_block ha hb, res_inr_block]
  have h : ¬ IsUnit (A.block B).det := by simp [det_block, hb]
  rw [inv_zero_aux hb, inv_zero_aux h]
  rfl

end CommRing

section Field
variable [Field R] [StarRing R]

theorem span_block_inl (A : Herm ι R) {B : Herm κ R}
    (hb : IsUnit B.det) (v : ι → R) :
    (A.block B).span (vecPad .inl v) = A.span v := by
  rw [span, quad_vecPad]
  exact congrArg (fun C => (quad C v)⁻¹) (res_inl_inv_block A hb)

theorem span_block_inr {A : Herm ι R} (B : Herm κ R)
    (ha : IsUnit A.det) (v : κ → R) :
    (A.block B).span (vecPad .inr v) = B.span v := by
  rw [span, quad_vecPad]
  exact congrArg (fun C => (quad C v)⁻¹) (res_inr_inv_block B ha)

end Field
end Herm
end OAI.NumberTheory.BSD
