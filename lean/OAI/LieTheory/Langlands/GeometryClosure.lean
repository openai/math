module

public import OAI.LieTheory.Langlands.SubTor.ChamberTheory
public import OAI.LieTheory.Langlands.RootAPI

/-!
# Dominant cone finiteness and root geometry closure
-/

open scoped RealInnerProductSpace
open Module

universe u

namespace OAI.LieTheory.Langlands

namespace SubTor.Chamber

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} (C : T.Chamber)

private lemma aux_finite_down (x : T.h) :
    {y | C.Dominant y ∧ C.RootLE y x}.Finite := by
  have : ProperSpace T.X := by
    have : DiscreteTopology T.X.toAddSubgroup := inferInstanceAs (DiscreteTopology T.X)
    have hc : IsClosed (T.X : Set T.h) :=
      AddSubgroup.isClosed_of_discreteTopology (U := T.X.toAddSubgroup)
    exact ⟨fun z r ↦ hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall z.val r)⟩
  have h : (Metric.closedBall (0 : T.X) ‖x‖).Finite :=
    (isCompact_closedBall ..).finite (by exact isDiscrete_iff_discreteTopology.mpr inferInstance)
  refine (h.image (fun d ↦ x - d.val)).subset ?_
  rintro y ⟨hy, hr⟩
  have hs : AddSubmonoid.closure (C.pos : Set T.h) ≤ T.X.toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr (fun _ ha ↦ T.aux_root_mem_X (C.pos_subset ha))
  refine ⟨⟨_, hs hr⟩, ?_, sub_sub_cancel ..⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  suffices ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 from le_of_sq_le_sq this (norm_nonneg _)
  have := hr.coneLE y hy
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (x := y)]
  linarith [real_inner_self_nonneg (x := y)]

private lemma aux_fg (hT : T.IsMax) (L : AddSubgroup T.X) :
    (C.Xplus ⊓ L.toAddSubmonoid).FG := by
  let I := Module.Free.ChooseBasisIndex ℤ T.X
  let e : T.X ≃ₗ[ℤ] I → ℤ := (Module.Free.chooseBasis ℤ T.X).equivFun
  let M := C.simple ⊕ (I ⊕ I) → ℕ
  let d : M →+ (I → ℤ) :=
    { toFun := fun f i ↦ (f (.inr (.inl i)) : ℤ) - f (.inr (.inr i))
      map_zero' := by ext; simp [M]
      map_add' := fun f g ↦ by ext; simp only [M, Pi.add_apply, Nat.cast_add]; abel }
  let p : M →+ T.X := e.symm.toLinearMap.toAddMonoidHom.comp d
  let S : AddSubmonoid M :=
    { carrier := {f | p f ∈ L ∧ ∀ a : C.simple, ⟪T.coroot a, (p f).val⟫ = f (.inl a)}
      zero_mem' := by simp [M]
      add_mem' := by
        rintro f g ⟨hf, ef⟩ ⟨hg, eg⟩
        simp only [Set.mem_ofPred_eq, map_add]
        exact ⟨L.add_mem hf hg, fun a ↦ by
          rw [Submodule.coe_add, inner_add_right, ef, eg, Pi.add_apply, Nat.cast_add]⟩ }
  have hS : S.FG := by
    apply AddSubmonoid.fg_of_subtractive
    rintro f ⟨hf, ef⟩ g ⟨h, eq⟩
    rw [map_add] at h eq
    refine ⟨(L.add_mem_cancel_left hf).mp h, fun a ↦ ?_⟩
    specialize eq a
    rwa [Submodule.coe_add, inner_add_right, ef, Pi.add_apply, Nat.cast_add,
      add_right_inj] at eq
  have : S.map p = C.Xplus ⊓ L.toAddSubmonoid := by
    apply le_antisymm
    · rintro _ ⟨f, ⟨hf, ef⟩, rfl⟩
      refine ⟨C.aux_dominant_iff.mpr (fun a ha ↦ ?_), hf⟩
      exact (ef ⟨a, ha⟩).symm ▸ Nat.cast_nonneg _
    · rintro x ⟨hx, hl⟩
      have hw (a : C.simple) : ∃ n : ℕ, ⟪T.coroot a, x.val⟫ = n := by
        obtain ⟨n, hn⟩ := hT.aux_integral (C.pos_subset (C.simple_subset a.prop)) x.prop
        have h := C.aux_dominant_iff.mp hx a.val a.prop
        rw [hn] at h
        norm_cast at h
        lift n to ℕ using h
        exact ⟨n, hn.trans (Int.cast_natCast n)⟩
      choose n hn using hw
      let f : M := Sum.elim n (Sum.elim (fun i ↦ (e x i).toNat) (fun i ↦ (-e x i).toNat))
      have hf : p f = x := by
        change e.symm (d f) = x
        rw [LinearEquiv.symm_apply_eq]
        ext i
        change ((e x i).toNat : ℤ) - (-e x i).toNat = _
        omega
      exact ⟨f, ⟨hf.symm ▸ hl, fun a ↦ by rw [hf, hn]; rfl⟩, hf⟩
  exact this ▸ hS.map p

end SubTor.Chamber

public instance : RootGeometry.{u} where
  toTorusTheory := inferInstance
  instRootGeometry _ _ _ := {
    mem_roots T := T.aux_mem_roots
    iSup_rootSpace T := T.aux_iSup_rootSpace
    independent_rootSpace T := T.aux_independent_rootSpace
    root_mem_X T := T.aux_root_mem_X
    Ad_rootSpace T := T.aux_Ad_rootSpace
    mem_rootSpace_zero hT := hT.aux_mem_rootSpace_zero
    finrank_rootSpace hT := hT.aux_finrank_rootSpace
    neg_mem_roots T := T.aux_neg_mem_roots
    w_mem_roots T w := T.aux_w_mem_roots w
    coroot_mem_Y h _ ha := (h.aux_coroot ha).1
    refl_mem_W h _ ha := (h.aux_coroot ha).2
    roots_reduced hT := hT.aux_roots_reduced
    mem_center_iff _ t := SubTor.aux_mem_center_iff _ t
    exists_chamber T := T.aux_exists_chamber
    pos_or_neg C := C.aux_pos_or_neg
    strict_iff_dominant_regular C := C.aux_strict_iff_dominant_regular
    li_simple C := C.aux_li_simple
    closure_simple C := C.aux_closure_simple
    refl_mem_pos C h := C.aux_refl_mem_pos h
    dominant_iff C _ := C.aux_dominant_iff
    strict_iff C _ := C.aux_strict_iff
    closure_reflections C := C.aux_closure_reflections
    exists_w_dominant C := C.aux_exists_w_dominant
    coneLE_w C h := C.aux_coneLE_w h
    rootLE_w_of_integral C h := C.aux_rootLE_w_of_integral h
    eq_of_dominant C h := C.aux_eq_of_dominant h
    Ad_fix_regular hT := hT.aux_Ad_fix_regular
    eq_one_of_regular hT := hT.aux_eq_one_of_regular
    coroot_rho C h := C.aux_coroot_rho h
    w_rho C := C.aux_w_rho
    det_eq C := C.aux_det_eq
    finite_down C := C.aux_finite_down
    fg_Xplus_inf C := C.aux_fg
  }

end OAI.LieTheory.Langlands
