module
public import OAI.NumberTheory.BSD.C04.Herm.Block
public import OAI.NumberTheory.BSD.C04.Herm.Reindex

/-! # Hermitian matrix widths: padding by identity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Herm

variable {ι κ μ R : Type*}

section
variable [Ring R] [StarRing R]

/-- Pad by an identity block on unused axes. -/
def padI (A : Herm ι R) (e : ι ↪ κ) : Herm κ R :=
  (A - 1).pad e + 1

@[simp] theorem padI_in (A : Herm ι R) (e : ι ↪ κ) (i j : ι) :
    A.padI e (e i) (e j) = A i j := by
  classical
  rw [padI, add_apply, pad_in, sub_apply, one_apply, one_apply]
  simp

theorem padI_out_left [DecidableEq κ] (A : Herm ι R) (e : ι ↪ κ)
    {x : κ} (hx : x ∉ Set.range e) (y : κ) :
    A.padI e x y = if x = y then 1 else 0 := by
  rw [padI, add_apply, pad_out_left _ _ hx, zero_add, one_apply]

theorem padI_out_right [DecidableEq κ] (A : Herm ι R) (e : ι ↪ κ)
    (x : κ) {y : κ} (hy : y ∉ Set.range e) :
    A.padI e x y = if x = y then 1 else 0 := by
  rw [padI, add_apply, pad_out_right _ _ _ hy, zero_add, one_apply]

@[simp] theorem res_padI (A : Herm ι R) (e : ι ↪ κ) :
    (A.padI e).res e = A :=
  ext (padI_in A e)

@[simp] theorem padI_one (e : ι ↪ κ) : (1 : Herm ι R).padI e = 1 := by
  simp [padI]

@[simp] theorem padI_refl (A : Herm ι R) : A.padI (.refl _) = A := by
  simp [padI]

theorem padI_padI (A : Herm ι R) (e : ι ↪ κ) (f : κ ↪ μ) :
    (A.padI e).padI f = A.padI (e.trans f) := by
  simp [padI, pad_pad]

theorem padI_add (A B : Herm ι R) (e : ι ↪ κ) :
    (A + B).padI e = A.padI e + B.pad e := by
  rw [padI, add_sub_right_comm, pad_add, add_right_comm]
  rfl

theorem padI_sub (A B : Herm ι R) (e : ι ↪ κ) :
    (A - B).padI e = A.padI e - B.pad e := by
  rw [sub_eq_add_neg, padI_add, pad_neg]
  rw [sub_eq_add_neg]

theorem padI_equiv (A : Herm ι R) (e : ι ≃ κ) :
    A.padI e.toEmbedding = A.reindex e := by
  rw [padI, pad_equiv, reindex_sub, reindex_one, sub_add_cancel]

theorem padI_inl (A : Herm ι R) :
    A.padI .inl = A.block (1 : Herm κ R) := by
  rw [padI, pad_inl]
  rw [← block_one, block_add_block, sub_add_cancel, zero_add]

theorem padI_inr (A : Herm κ R) :
    A.padI .inr = (1 : Herm ι R).block A := by
  rw [padI, pad_inr]
  rw [← block_one, block_add_block, sub_add_cancel, zero_add]

theorem inl_trans_padEquiv (e : ι ↪ κ) :
    Function.Embedding.inl.trans (padEquiv e).toEmbedding = e :=
  Function.Embedding.ext (fun i => padEquiv_inl e i)

theorem padI_block (A : Herm ι R) (e : ι ↪ κ) :
    A.padI e = (A.block 1).reindex (padEquiv e) := by
  rw [← padI_inl, ← padI_equiv, padI_padI, inl_trans_padEquiv]

variable [Finite ι] [Finite κ]

@[simp] theorem quad_padI_vecPad (A : Herm ι R) (e : ι ↪ κ) (v : ι → R) :
    (A.padI e).quad (vecPad e v) = A.quad v := by
  rw [quad_vecPad, res_padI]

end

section
variable [Ring R] [StarRing R]

theorem map_padI {S : Type*} [Ring S] [StarRing S]
    (A : Herm ι R) (e : ι ↪ κ) (f : R → S)
    (hf : Function.Semiconj f star star) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    (A.padI e).map f hf = (A.map f hf).padI e := by
  classical
  rw [padI_block, map_reindex, map_block _ _ _ _ h0, padI_block]
  have h : (1 : Herm {x // x ∉ Set.range e} R).map f hf = 1 := by
    ext i j
    rw [map_apply, one_apply, one_apply]
    split <;> assumption
  rw [h]

theorem padI_sub_padI (A B : Herm ι R) (e : ι ↪ κ) :
    A.padI e - B.padI e = (A - B).pad e := by
  rw [← sub_add_cancel A B, add_comm (A - B), padI_add]
  simp

variable [Finite ι] [Finite κ] [PartialOrder R] [IsOrderedAddMonoid R]

theorem pad_le_pad_iff {A B : Herm ι R} {e : ι ↪ κ} :
    A.pad e ≤ B.pad e ↔ A ≤ B := by
  rw [pad, pad, reindex_le_reindex_iff, block_le_block_iff, and_iff_left le_rfl]

theorem pad_nonneg_iff {A : Herm ι R} {e : ι ↪ κ} :
    0 ≤ A.pad e ↔ 0 ≤ A := by
  rw [← pad_zero e, pad_le_pad_iff]

theorem padI_le_padI_iff {A B : Herm ι R} {e : ι ↪ κ} :
    A.padI e ≤ B.padI e ↔ A ≤ B := by
  rw [← sub_nonneg, padI_sub_padI, pad_nonneg_iff, sub_nonneg]

end

section
variable [CommRing R] [StarRing R]

theorem cast_padI (S : Type*) [Ring S] [StarRing S] [Algebra R S] [StarModule R S]
    (A : Herm ι R) (e : ι ↪ κ) :
    (A.padI e).cast S = (A.cast S).padI e :=
  map_padI _ _ _ _ (_root_.map_zero _) (_root_.map_one _)

variable [Finite ι] [Finite κ]

private theorem det_one_aux : (1 : Herm ι R).det = 1 := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq, mat_one, Matrix.det_one]

private theorem inv_one_aux : (1 : Herm ι R)⁻¹ = 1 := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  simp

theorem det_padI (A : Herm ι R) (e : ι ↪ κ) :
    (A.padI e).det = A.det := by
  rw [padI_block, det_reindex, det_block, det_one_aux, mul_one]

theorem inv_padI {A : Herm ι R} (ha : IsUnit A.det) (e : ι ↪ κ) :
    (A.padI e)⁻¹ = A⁻¹.padI e := by
  rw [padI_block, inv_reindex, inv_block ha (by simp [det_one_aux]), inv_one_aux, padI_block]

theorem res_inv_padI (A : Herm ι R) (e : ι ↪ κ) :
    (A.padI e)⁻¹.res e = A⁻¹ := by
  rw [padI_block, inv_reindex, res_reindex,
      show (padEquiv e).symm ∘ e = Sum.inl from funext (padEquiv_symm_in e),
      res_inl_inv_block _ (by simp [det_one_aux])]

end

theorem span_padI [Finite ι] [Finite κ] [Field R] [StarRing R]
    (A : Herm ι R) (e : ι ↪ κ) (v : ι → R) :
    (A.padI e).span (vecPad e v) = A.span v := by
  rw [span, span, quad_vecPad, res_inv_padI]

section
variable [Finite ι] [Finite κ]
variable [CommRing R] [StarRing R] [TrivialStar R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem pd_one_aux : (1 : Herm ι R).PD := by
  classical
  let := Fintype.ofFinite ι
  refine pd_iff_quad.mpr fun {v} hv => ?_
  rw [quad_eq, mat_one, Matrix.one_mulVec, star_trivial]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

theorem pd_padI_iff {A : Herm ι R} {e : ι ↪ κ} :
    (A.padI e).PD ↔ A.PD := by
  rw [padI_block, pd_reindex_iff, pd_block_iff, and_iff_left pd_one_aux]

theorem PD.padI {A : Herm ι R} (ha : A.PD) (e : ι ↪ κ) :
    (A.padI e).PD :=
  pd_padI_iff.mpr ha

theorem padI_nonneg_iff {A : Herm ι R} {e : ι ↪ κ} :
    0 ≤ A.padI e ↔ 0 ≤ A := by
  rw [padI_block, reindex_nonneg_iff, block_nonneg_iff, and_iff_left pd_one_aux.nonneg]

theorem delta_padI (A : Herm ι R) (e : ι ↪ κ) :
    (A.padI e).delta = A.delta := by
  classical
  exact if_congr pd_padI_iff (det_padI _ _) rfl

end
end OAI.NumberTheory.BSD.Herm
