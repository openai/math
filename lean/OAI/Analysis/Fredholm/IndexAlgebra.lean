module
public import OAI.Analysis.Fredholm.Index
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Algebra of Fredholm operators

Closure properties, two-out-of-three, index formulas; purely algebraic, no completeness hypotheses.
For composition we use Mathlib's `LinearMap.index_comp`.
-/

noncomputable section
public section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap

open Module Function

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {M : F →L[ℝ] G} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

namespace IsQuasiIso

/-- The induced isomorphism of kernels. -/
@[expose] def kerEquiv (h : L.IsQuasiIso L' p q) : L.ker ≃ₗ[ℝ] L'.ker :=
  LinearEquiv.ofBijective (L.kerMap L' p).toLinearMap h.ker_bijective

/-- The induced isomorphism of cokernels. -/
@[expose] def cokEquiv (h : L.IsQuasiIso L' p q) :
    (F ⧸ L.range) ≃ₗ[ℝ] (F' ⧸ L'.range) :=
  LinearEquiv.ofBijective (L.cokMap L' q).toLinearMap h.cok_bijective

theorem isFredholm_iff (h : L.IsQuasiIso L' p q) :
    L.IsFredholm ↔ L'.IsFredholm :=
  and_congr (Module.Finite.equiv_iff h.kerEquiv) (Module.Finite.equiv_iff h.cokEquiv)

theorem index_eq (h : L.IsQuasiIso L' p q) : L.index = L'.index := by
  rw [index, index, h.kerEquiv.finrank_eq, h.cokEquiv.finrank_eq]

end IsQuasiIso

private theorem idx : L.index = L.toLinearMap.index := LinearMap.index_eq_finrank_sub.symm

theorem index_of_injective (h : Injective L) :
    L.index = - (finrank ℝ (F ⧸ L.range) : ℤ) :=
  idx.trans <| LinearMap.index_of_injective (f := L.toLinearMap) h

theorem index_of_surjective (h : Surjective L) :
    L.index = finrank ℝ L.ker :=
  idx.trans <| LinearMap.index_of_surjective (f := L.toLinearMap) h

theorem index_of_bijective (h : Bijective L) :
    L.index = 0 := by
  have := index_of_injective h.injective
  rw [index_of_surjective h.surjective] at *
  omega

theorem isFredholm_of_bijective (h : Bijective L) : L.IsFredholm := by
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr h.injective
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr h.surjective
  rw [IsFredholm, hk, hr]
  exact ⟨inferInstance, inferInstance⟩

theorem isFredholm_iff_of_injective (h : Injective L) :
    L.IsFredholm ↔ FiniteDimensional ℝ (F ⧸ L.range) := by
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr h
  rw [IsFredholm, hk, and_iff_right (by infer_instance)]

theorem isFredholm_iff_of_surjective (h : Surjective L) :
    L.IsFredholm ↔ FiniteDimensional ℝ L.ker := by
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr h
  rw [IsFredholm, hr, and_iff_left (by infer_instance)]

theorem IsFredholm.injective_iff_surjective (h : L.IsFredholm) (hi : L.index = 0) :
    Injective L ↔ Surjective L := by
  constructor
  · intro he y
    have := h.cok_finiteDimensional
    rw [index_of_injective he] at hi
    have : Subsingleton (F ⧸ L.range) := Module.finrank_zero_iff (R := ℝ) |>.mp (by omega)
    exact (Submodule.Quotient.mk_eq_zero L.range).mp (Subsingleton.elim _ _)
  · intro he
    have := h.ker_finiteDimensional
    rw [index_of_surjective he] at hi
    exact LinearMap.ker_eq_bot (f := L.toLinearMap) |>.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem IsFredholm.bijective_of_surjective
    (h : L.IsFredholm) (hi : L.index = 0) (hs : Surjective L) : Bijective L :=
  ⟨(h.injective_iff_surjective hi).mpr hs, hs⟩

theorem IsFredholm.bijective_of_injective
    (h : L.IsFredholm) (hi : L.index = 0) (hj : Injective L) : Bijective L :=
  ⟨hj, (h.injective_iff_surjective hi).mp hj⟩

theorem index_nonneg_of_surjective (h : Surjective L) : 0 ≤ L.index := by
  rw [index_of_surjective h]
  omega

theorem index_nonpos_of_injective (h : Injective L) : L.index ≤ 0 := by
  rw [index_of_injective h]
  omega

theorem isFredholm (e : E ≃L[ℝ] F) :
    e.toContinuousLinearMap.IsFredholm :=
  isFredholm_of_bijective e.bijective

theorem index_eq_zero (e : E ≃L[ℝ] F) :
    e.toContinuousLinearMap.index = 0 := index_of_bijective e.bijective

theorem isFredholm_id : (ContinuousLinearMap.id ℝ E).IsFredholm :=
  isFredholm_of_bijective bijective_id

theorem index_id : (ContinuousLinearMap.id ℝ E).index = 0 :=
  index_of_bijective bijective_id

theorem isFredholm_of_finiteDimensional (L : E →L[ℝ] F)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] : L.IsFredholm :=
  ⟨inferInstance, inferInstance⟩

theorem index_of_finiteDimensional (L : E →L[ℝ] F)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    L.index = finrank ℝ E - finrank ℝ F :=
  idx.trans LinearMap.index_eq_of_finiteDimensional

theorem finiteDimensional_ker_comp
    (hM : FiniteDimensional ℝ M.ker) (hL : FiniteDimensional ℝ L.ker) :
    FiniteDimensional ℝ (M.comp L).ker := by
  change FiniteDimensional ℝ (M.toLinearMap.comp L.toLinearMap).ker
  rw [LinearMap.ker_comp]
  infer_instance

theorem finiteDimensional_cok_comp
    (hM : FiniteDimensional ℝ (G ⧸ M.range)) (hL : FiniteDimensional ℝ (F ⧸ L.range)) :
    FiniteDimensional ℝ (G ⧸ (M.comp L).range) := by
  change FiniteDimensional ℝ (G ⧸ (M.toLinearMap.comp L.toLinearMap).range)
  rw [LinearMap.range_comp]
  infer_instance

theorem IsFredholm.comp (hM : M.IsFredholm) (hL : L.IsFredholm) :
    (M.comp L).IsFredholm :=
  ⟨finiteDimensional_ker_comp hM.ker_finiteDimensional hL.ker_finiteDimensional, finiteDimensional_cok_comp hM.cok_finiteDimensional hL.cok_finiteDimensional⟩

theorem IsFredholm.index_comp (hM : M.IsFredholm) (hL : L.IsFredholm) :
    (M.comp L).index = M.index + L.index := by
  rw [idx, idx (L := M), idx (L := L)]
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hL1, hL2⟩ := hL
  exact LinearMap.index_comp (f := L.toLinearMap) M.toLinearMap

theorem finiteDimensional_ker_right_of_comp (h : FiniteDimensional ℝ (M.comp L).ker) :
    FiniteDimensional ℝ L.ker :=
  Submodule.finiteDimensional_of_le (S₂ := (M.comp L).ker)
    (LinearMap.ker_le_ker_comp L.toLinearMap M.toLinearMap)

theorem finiteDimensional_cok_left_of_comp (h : FiniteDimensional ℝ (G ⧸ (M.comp L).range)) :
    FiniteDimensional ℝ (G ⧸ M.range) := by
  have s : (M.comp L).range ≤ M.range := LinearMap.range_comp_le_range L.toLinearMap M.toLinearMap
  have : Module.Finite ℝ (G ⧸ (M.comp L).range) := h
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective s)

private theorem finiteDimensional_of_exact
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (f : X →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] Z) (h : Exact f g) :
    FiniteDimensional ℝ Y := by
  apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict)
  · intro x
    rw [← h x]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  · exact LinearMap.range_eq_top.mp g.range_rangeRestrict

theorem finiteDimensional_ker_left
    (hk : FiniteDimensional ℝ (M.comp L).ker)
    (hc : FiniteDimensional ℝ (F ⧸ L.range)) :
    FiniteDimensional ℝ M.ker := by
  let f : (M.comp L).ker →ₗ[ℝ] M.ker := L.toLinearMap.restrict (fun _ hx => hx)
  let g := L.range.mkQ.comp M.ker.subtype
  apply finiteDimensional_of_exact f g
  intro y
  change Submodule.Quotient.mk y.val = (0 : F ⧸ L.range) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    change L x = y.val at hx
    have : M (L x) = 0 := hx.symm ▸ y.property
    exact ⟨⟨x, this⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

theorem finiteDimensional_cok_right
    (hc : FiniteDimensional ℝ (G ⧸ (M.comp L).range))
    (hk : FiniteDimensional ℝ M.ker) :
    FiniteDimensional ℝ (F ⧸ L.range) := by
  let f := L.range.mkQ.comp M.ker.subtype
  let g := L.range.mapQ (M.comp L).range M.toLinearMap (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)
  apply finiteDimensional_of_exact f g
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
    change Submodule.Quotient.mk (M y) = (0 : G ⧸ (M.comp L).range) → _
    rw [Submodule.Quotient.mk_eq_zero]
    rintro ⟨x, hx⟩
    change M (L x) = M y at hx
    have h : M (y - L x) = 0 := by rw [map_sub, hx, sub_self]
    have hu : L.range.mkQ (L x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    refine ⟨⟨y - L x, h⟩, ?_⟩
    change L.range.mkQ (y - L x) = _
    rw [map_sub, hu, sub_zero]
  · rintro ⟨⟨x, hx⟩, rfl⟩
    change M x = 0 at hx
    change (M.comp L).range.mkQ (M x) = 0
    rw [hx, map_zero]

theorem IsFredholm.of_comp_left
    (hM : M.IsFredholm) (h : (M.comp L).IsFredholm) : L.IsFredholm :=
  ⟨finiteDimensional_ker_right_of_comp h.ker_finiteDimensional, finiteDimensional_cok_right h.cok_finiteDimensional hM.ker_finiteDimensional⟩

theorem IsFredholm.of_comp_right
    (hL : L.IsFredholm) (h : (M.comp L).IsFredholm) : M.IsFredholm :=
  ⟨finiteDimensional_ker_left h.ker_finiteDimensional hL.cok_finiteDimensional, finiteDimensional_cok_left_of_comp h.cok_finiteDimensional⟩

theorem IsFredholm.comp_left_iff (hM : M.IsFredholm) :
    (M.comp L).IsFredholm ↔ L.IsFredholm := ⟨hM.of_comp_left, hM.comp⟩

theorem IsFredholm.comp_right_iff (hL : L.IsFredholm) :
    (M.comp L).IsFredholm ↔ M.IsFredholm := ⟨hL.of_comp_right, fun h => h.comp hL⟩

private theorem finiteDimensional_prod
    (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y] :
    FiniteDimensional ℝ (X × Y) ↔ FiniteDimensional ℝ X ∧ FiniteDimensional ℝ Y := by
  constructor
  · intro h
    exact ⟨FiniteDimensional.of_surjective (LinearMap.fst ℝ X Y) Prod.fst_surjective,
      FiniteDimensional.of_surjective (LinearMap.snd ℝ X Y) Prod.snd_surjective⟩
  · rintro ⟨_, _⟩
    infer_instance

theorem isFredholm_prodMap_iff :
    (L.prodMap L').IsFredholm ↔ L.IsFredholm ∧ L'.IsFredholm := by
  have hk : FiniteDimensional ℝ (L.ker × L'.ker) ↔ _ :=
    Module.Finite.equiv_iff (L.kerProdEquiv L')
  have hc : FiniteDimensional ℝ ((F ⧸ L.range) × (F' ⧸ L'.range)) ↔ _ :=
    Module.Finite.equiv_iff (L.cokProdEquiv L')
  exact (and_congr (hk.symm.trans (finiteDimensional_prod _ _)) (hc.symm.trans (finiteDimensional_prod _ _))).trans and_and_and_comm

theorem IsFredholm.prodMap (h : L.IsFredholm) (h' : L'.IsFredholm) :
    (L.prodMap L').IsFredholm := isFredholm_prodMap_iff.mpr ⟨h, h'⟩

theorem IsFredholm.index_prodMap (h : L.IsFredholm) (h' : L'.IsFredholm) :
    (L.prodMap L').index = L.index + L'.index := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  rw [index, index, index, ← (L.kerProdEquiv L').finrank_eq,
    ← (L.cokProdEquiv L').finrank_eq, finrank_prod, finrank_prod]
  omega

theorem isFredholm_fst [FiniteDimensional ℝ F] : (fst ℝ E F).IsFredholm := by
  rw [isFredholm_iff_of_surjective Prod.fst_surjective]
  change FiniteDimensional ℝ (LinearMap.fst ℝ E F).ker
  rw [LinearMap.ker_fst]
  infer_instance

theorem index_fst : (fst ℝ E F).index = finrank ℝ F := by
  rw [index_of_surjective Prod.fst_surjective]
  change (finrank ℝ (LinearMap.fst ℝ E F).ker : ℤ) = _
  rw [LinearMap.ker_fst, ← (LinearEquiv.ofInjective _ LinearMap.inr_injective).finrank_eq]

theorem isFredholm_inl [FiniteDimensional ℝ F] : (inl ℝ E F).IsFredholm :=
  isFredholm_fst.of_comp_left (by rw [fst_comp_inl]; exact isFredholm_id)

theorem index_inl [FiniteDimensional ℝ F] :
    (inl ℝ E F).index = - (finrank ℝ F : ℤ) := by
  have h := isFredholm_fst.index_comp (isFredholm_inl (E := E) (F := F))
  rw [fst_comp_inl, index_id, index_fst] at h
  omega

section
variable [FiniteDimensional ℝ G]

theorem isFredholm_prod_iff (R : E →L[ℝ] G) :
    (L.prod R).IsFredholm ↔ L.IsFredholm := by
  rw [← isFredholm_fst.comp_left_iff, _root_.ContinuousLinearMap.fst_comp_prod]

theorem IsFredholm.prod (h : L.IsFredholm) (R : E →L[ℝ] G) :
    (L.prod R).IsFredholm := (isFredholm_prod_iff _).mpr h

theorem IsFredholm.index_prod (h : L.IsFredholm) (R : E →L[ℝ] G) :
    (L.prod R).index = L.index - finrank ℝ G := by
  have e := isFredholm_fst.index_comp (h.prod R)
  rw [_root_.ContinuousLinearMap.fst_comp_prod, index_fst] at e
  omega

theorem isFredholm_coprod_iff (C : G →L[ℝ] F) :
    (L.coprod C).IsFredholm ↔ L.IsFredholm := by
  rw [← isFredholm_inl.comp_right_iff, coprod_comp_inl]

theorem IsFredholm.coprod (h : L.IsFredholm) (C : G →L[ℝ] F) :
    (L.coprod C).IsFredholm := (isFredholm_coprod_iff _).mpr h

theorem IsFredholm.index_coprod (h : L.IsFredholm) (C : G →L[ℝ] F) :
    (L.coprod C).index = L.index + finrank ℝ G := by
  have e := (h.coprod C).index_comp isFredholm_inl
  rw [coprod_comp_inl, index_inl] at e
  omega

end

theorem isFredholm_snd [FiniteDimensional ℝ F] : (snd ℝ F E).IsFredholm := by
  rw [isFredholm_iff_of_surjective Prod.snd_surjective]
  change FiniteDimensional ℝ (LinearMap.snd ℝ F E).ker
  rw [LinearMap.ker_snd]
  infer_instance

theorem index_snd : (snd ℝ F E).index = finrank ℝ F := by
  rw [index_of_surjective Prod.snd_surjective]
  change (finrank ℝ (LinearMap.snd ℝ F E).ker : ℤ) = _
  rw [LinearMap.ker_snd, ← (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq]

theorem isFredholm_inr [FiniteDimensional ℝ F] : (inr ℝ F E).IsFredholm :=
  isFredholm_snd.of_comp_left (by rw [snd_comp_inr]; exact isFredholm_id)

theorem index_inr [FiniteDimensional ℝ F] :
    (inr ℝ F E).index = - (finrank ℝ F : ℤ) := by
  have h := isFredholm_snd.index_comp (isFredholm_inr (E := E) (F := F))
  rw [snd_comp_inr, index_id, index_snd] at h
  omega

section
variable [FiniteDimensional ℝ G]

theorem isFredholm_prodLeft_iff (R : E →L[ℝ] G) :
    (R.prod L).IsFredholm ↔ L.IsFredholm := by
  rw [← isFredholm_snd.comp_left_iff, _root_.ContinuousLinearMap.snd_comp_prod]

theorem IsFredholm.prodLeft (h : L.IsFredholm) (R : E →L[ℝ] G) :
    (R.prod L).IsFredholm := (isFredholm_prodLeft_iff _).mpr h

theorem IsFredholm.index_prodLeft (h : L.IsFredholm) (R : E →L[ℝ] G) :
    (R.prod L).index = L.index - finrank ℝ G := by
  have e := isFredholm_snd.index_comp (h.prodLeft R)
  rw [_root_.ContinuousLinearMap.snd_comp_prod, index_snd] at e
  omega

theorem isFredholm_coprodLeft_iff (C : G →L[ℝ] F) :
    (C.coprod L).IsFredholm ↔ L.IsFredholm := by
  rw [← isFredholm_inr.comp_right_iff, coprod_comp_inr]

theorem IsFredholm.coprodLeft (h : L.IsFredholm) (C : G →L[ℝ] F) :
    (C.coprod L).IsFredholm := (isFredholm_coprodLeft_iff _).mpr h

theorem IsFredholm.index_coprodLeft (h : L.IsFredholm) (C : G →L[ℝ] F) :
    (C.coprod L).index = L.index + finrank ℝ G := by
  have e := (h.coprodLeft C).index_comp isFredholm_inr
  rw [coprod_comp_inr, index_inr] at e
  omega

end

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap.IsQuasiIso

export OAI.Analysis.Fredholm.IsQuasiIso
  (kerEquiv cokEquiv isFredholm_iff index_eq)

end ContinuousLinearMap.IsQuasiIso

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (index_of_injective index_of_surjective index_of_bijective isFredholm_of_bijective
    isFredholm_iff_of_injective isFredholm_iff_of_surjective index_nonneg_of_surjective
    index_nonpos_of_injective isFredholm_id index_id isFredholm_of_finiteDimensional
    index_of_finiteDimensional finiteDimensional_ker_comp finiteDimensional_cok_comp finiteDimensional_ker_right_of_comp finiteDimensional_cok_left_of_comp
    finiteDimensional_ker_left finiteDimensional_cok_right isFredholm_prodMap_iff isFredholm_fst index_fst isFredholm_inl
    index_inl isFredholm_prod_iff isFredholm_coprod_iff isFredholm_snd index_snd isFredholm_inr
    index_inr isFredholm_prodLeft_iff isFredholm_coprodLeft_iff)

end ContinuousLinearMap

namespace ContinuousLinearMap.IsFredholm

export OAI.Analysis.Fredholm.IsFredholm
  (injective_iff_surjective bijective_of_surjective bijective_of_injective comp index_comp
    of_comp_left of_comp_right comp_left_iff comp_right_iff prodMap index_prodMap prod index_prod
    coprod index_coprod prodLeft index_prodLeft coprodLeft index_coprodLeft)

end ContinuousLinearMap.IsFredholm

namespace ContinuousLinearEquiv

export OAI.Analysis.Fredholm (isFredholm index_eq_zero)

end ContinuousLinearEquiv
