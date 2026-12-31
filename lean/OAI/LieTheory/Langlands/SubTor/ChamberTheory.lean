module

public import OAI.LieTheory.Langlands.SubTor.Reflections
import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-!
# Chambers

Positive root induction and Weyl group induction.
-/

open scoped RealInnerProductSpace
open Classical

noncomputable section

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (T : SubTor G)

public lemma aux_exists_chamber : Nonempty T.Chamber := by
  obtain ⟨t, ht⟩ := T.aux_exists_dense_zpow
  obtain ⟨x, rfl⟩ := T.exp_surjective t
  refine ⟨⟨T.roots.filter (fun a ↦ 0 < ⟪a, x⟫), x, ?_, fun _ ↦ Finset.mem_filter⟩⟩
  intro a ha h
  exact (T.dense_zpow_iff _).mp ht a (T.aux_root_mem_X ha) (T.aux_mem_roots.mp ha).1
    (by rw [T.char_exp (T.aux_root_mem_X ha), h]; simp)

namespace Chamber

variable {T} (C : T.Chamber) {a b x : T.h}

omit [IsCompactLie G] in
private lemma not_neg (ha : a ∈ C.pos) : -a ∉ C.pos := by
  intro h
  obtain ⟨x, hx⟩ := C.exists_strict
  exact (hx a ha).not_ge (neg_nonneg.mp (by rw [← inner_neg_left]; exact (hx _ h).le))

public lemma aux_pos_or_neg (ha : a ∈ T.roots) : a ∈ C.pos ∨ -a ∈ C.pos := by
  obtain ⟨v, hv, he⟩ := C.chamber
  rcases lt_or_gt_of_ne (hv a ha) with h|h
  · exact .inr ((he _).mpr ⟨T.aux_neg_mem_roots.mpr ha, by rwa [inner_neg_left, neg_pos]⟩)
  · exact .inl ((he _).mpr ⟨ha, h⟩)

private lemma mem_pos (hx : C.Strict x) (ha : a ∈ T.roots) (h : 0 ≤ ⟪a, x⟫) :
    a ∈ C.pos :=
  (C.aux_pos_or_neg ha).resolve_right fun hn ↦ (hx _ hn).not_ge
    (by rwa [inner_neg_left, neg_nonpos])

public lemma aux_strict_iff_dominant_regular :
    C.Strict x ↔ C.Dominant x ∧ T.Regular x := by
  refine ⟨fun hx ↦ ⟨hx.dominant, fun a ha e ↦ ?_⟩, fun h a ha ↦
    (h.1 a ha).lt_of_ne (h.2 a (C.pos_subset ha)).symm⟩
  exact (hx a (C.mem_pos hx ha e.ge)).ne' e

omit [IsCompactLie G] in
private lemma pos_induction (p : T.h → Prop) (s : ∀ a ∈ C.simple, p a)
    (add : ∀ b ∈ C.pos, ∀ c ∈ C.pos, b + c ∈ C.pos → p b → p c → p (b + c)) :
    ∀ a ∈ C.pos, p a := by
  by_contra! h
  obtain ⟨x, hx⟩ := C.exists_strict
  obtain ⟨a, ha, hm⟩ := (C.pos.filter fun a ↦ ¬p a).exists_min_image
    (fun a ↦ ⟪a, x⟫) (by simpa only [Finset.Nonempty, Finset.mem_filter] using h)
  obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
  have hh : a ∉ C.simple := fun h ↦ hn (s _ h)
  rw [simple, Finset.mem_filter, and_iff_right ha, not_not] at hh
  obtain ⟨b, hb, c, hc, rfl⟩ := hh
  simp only [Finset.mem_filter, inner_add_left] at hm
  apply hn
  apply add b hb c hc ha
  · by_contra h; linarith [hm b ⟨hb, h⟩, hx c hc]
  · by_contra h; linarith [hm c ⟨hc, h⟩, hx b hb]

omit [IsCompactLie G] in
public lemma aux_closure_simple : AddSubmonoid.closure (C.simple : Set T.h) =
    AddSubmonoid.closure (C.pos : Set T.h) :=
  le_antisymm (AddSubmonoid.closure_mono C.simple_subset) (AddSubmonoid.closure_le.mpr
    (fun a ↦ C.pos_induction (fun b ↦ b ∈ AddSubmonoid.closure (C.simple : Set T.h))
      (fun _ h ↦ AddSubmonoid.subset_closure h) (fun _ _ _ _ _ ↦ add_mem) a))

omit [IsCompactLie G] in
private lemma root (ha : a ∈ C.simple) : a ∈ T.roots :=
  C.pos_subset (C.simple_subset ha)

private lemma cp (ha : a ∈ C.simple) : 0 < 2 / ⟪a, a⟫ :=
  div_pos (by norm_num) (real_inner_self_pos.mpr (T.aux_mem_roots.mp (C.root ha)).1)

public lemma aux_dominant_iff :
    C.Dominant x ↔ ∀ a ∈ C.simple, 0 ≤ ⟪T.coroot a, x⟫ := by
  simp_rw [coroot, real_inner_smul_left]
  exact ⟨fun h _ ha ↦ mul_nonneg (C.cp ha).le (h _ (C.simple_subset ha)),
    fun h ↦ C.pos_induction (fun a ↦ 0 ≤ ⟪a, x⟫)
      (fun a ha ↦ (mul_nonneg_iff_of_pos_left (C.cp ha)).mp (h a ha))
      (fun _ _ _ _ _ hb hc ↦ by rw [inner_add_left]; exact add_nonneg hb hc)⟩

public lemma aux_strict_iff :
    C.Strict x ↔ ∀ a ∈ C.simple, 0 < ⟪T.coroot a, x⟫ := by
  simp_rw [coroot, real_inner_smul_left]
  exact ⟨fun h _ ha ↦ mul_pos (C.cp ha) (h _ (C.simple_subset ha)),
    fun h ↦ C.pos_induction (fun a ↦ 0 < ⟪a, x⟫)
      (fun a ha ↦ (mul_pos_iff_of_pos_left (C.cp ha)).mp (h a ha))
      (fun _ _ _ _ _ hb hc ↦ by rw [inner_add_left]; exact add_pos hb hc)⟩

private lemma nonpos (hT : T.IsMax) (ha : a ∈ C.simple) (hb : b ∈ C.simple)
    (hne : a ≠ b) : ⟪a, b⟫ ≤ 0 := by
  by_contra! h
  rcases C.aux_pos_or_neg (hT.aux_sub_root (C.root hb) (C.root ha) hne h) with hp|hp
  · exact (Finset.mem_filter.mp ha).2 ⟨_, hp, _, C.simple_subset hb, by abel⟩
  · exact (Finset.mem_filter.mp hb).2 ⟨_, hp, _, C.simple_subset ha, by abel⟩

public lemma aux_li_simple (hT : T.IsMax) :
    LinearIndependent ℝ (fun a : C.simple ↦ (a.val : T.h)) := by
  obtain ⟨x, hx⟩ := C.exists_strict
  refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ T.h)
    (fun a ha ↦ show 0 < ⟪a, a⟫ from real_inner_self_pos.mpr ha)
    (innerₗ T.h x) _ (fun a ↦ ?_)
    (fun a b h ↦ C.nonpos hT a.prop b.prop (mt Subtype.ext h))
  change 0 < ⟪x, a.val⟫
  rw [real_inner_comm]
  exact hx _ (C.simple_subset a.prop)

private lemma refl_neg (ha : a ∈ C.simple) : T.refl a a = -a := by
  rw [T.refl_apply, T.aux_pair_self (C.root ha), two_smul]
  abel

private def s (hT : T.IsMax) (ha : a ∈ C.simple) : T.W :=
  ⟨T.refl a, (hT.aux_coroot (C.root ha)).2⟩

public lemma aux_refl_mem_pos (hT : T.IsMax) (ha : a ∈ C.simple) (hb : b ∈ C.pos)
    (hne : b ≠ a) : T.refl a b ∈ C.pos := by
  obtain ⟨x, hx⟩ := C.exists_strict
  let y := x + T.refl a x
  have fix : T.refl a y = y := by
    unfold y; rw [map_add, add_comm]
    congr 1; exact Submodule.reflection_reflection ..
  have zero : ⟪a, y⟫ = 0 := by
    have h := (T.refl a).inner_map_map a y
    rw [C.refl_neg ha, fix, inner_neg_left] at h
    linarith
  have hy : ∀ c ∈ C.pos, c = a ∨ 0 < ⟪c, y⟫ := by
    refine C.pos_induction _ (fun c hc ↦ ?_) (fun c _ d _ hp hc hd ↦ ?_)
    · refine or_iff_not_imp_left.mpr (fun ne ↦ ?_)
      unfold y
      rw [T.refl_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
      have := mul_nonpos_of_nonneg_of_nonpos (C.aux_strict_iff.mp hx a ha).le
        (C.nonpos hT hc ha ne)
      linarith [hx c (C.simple_subset hc)]
    · right
      rw [inner_add_left]
      rcases hc with e|hc <;> rcases hd with f|hd
      · rw [e, f] at hp
        exact (hT.aux_no_double (C.root ha) (C.pos_subset hp)).elim
      · rwa [e, zero, zero_add]
      · rwa [f, zero, add_zero]
      · exact add_pos hc hd
  have hr : T.refl a b ∈ T.roots := (T.aux_w_mem_roots (C.s hT ha)).mpr (C.pos_subset hb)
  refine (C.aux_pos_or_neg hr).resolve_right fun hn ↦ ?_
  have : 0 ≤ ⟪-(T.refl a b), y⟫ :=
    (hy _ hn).elim (fun e ↦ by rw [e, zero]) le_of_lt
  rw [inner_neg_left, ← fix, (T.refl a).inner_map_map, neg_nonneg] at this
  exact ((hy _ hb).resolve_left hne).not_ge this

private lemma invs_iff (w : T.W) :
    a ∈ C.invs w ↔ a ∈ C.pos ∧ w.val.symm a ∉ C.pos := by
  rw [invs, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1, fun hp ↦ C.not_neg hp h.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  exact (C.aux_pos_or_neg ((T.aux_w_mem_roots w⁻¹).mpr (C.pos_subset h.1))).resolve_left h.2

public lemma aux_w_rho (w : T.W) :
    w.val C.rho = C.rho - ∑ a ∈ C.invs w, a := by
  have eq : C.pos.image w.val =
      (C.pos \ C.invs w) ∪ (C.invs w).image (-·) := by
    ext a
    rw [Finset.mem_image, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, C.invs_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [w.val.symm_apply_apply]
      rcases C.aux_pos_or_neg ((T.aux_w_mem_roots w).mpr (C.pos_subset hb)) with h|h
      · exact .inl ⟨h, fun k ↦ k.2 hb⟩
      · exact .inr ⟨_, Finset.mem_filter.mpr
          ⟨h, by rwa [map_neg, w.val.symm_apply_apply, neg_neg]⟩, neg_neg _⟩
    · intro h
      refine ⟨_, ?_, w.val.apply_symm_apply a⟩
      rcases h with ⟨hp, hn⟩ | ⟨b, hb, rfl⟩
      · exact not_not.mp (fun k ↦ hn ⟨hp, k⟩)
      · rw [map_neg]; exact (Finset.mem_filter.mp hb).2
  have hd : Disjoint (C.pos \ C.invs w) ((C.invs w).image (-·)) := by
    rw [Finset.disjoint_left]
    intro a ha hn
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
    exact C.not_neg (Finset.mem_filter.mp hb).1 (Finset.mem_sdiff.mp ha).1
  have h := congrArg (fun s ↦ ∑ a ∈ s, a) eq
  have hs : C.invs w ⊆ C.pos := Finset.filter_subset _ _
  rw [Finset.sum_union hd, Finset.sum_image w.val.injective.injOn,
    Finset.sum_image neg_injective.injOn, Finset.sum_neg_distrib,
    Finset.sum_sdiff_eq_sub hs] at h
  rw [rho, map_smul, map_sum, h]
  module

private lemma s_symm (hT : T.IsMax) (ha : a ∈ C.simple) :
    (C.s hT ha).val.symm = T.refl a := Submodule.reflection_symm

public lemma aux_coroot_rho (hT : T.IsMax) (ha : a ∈ C.simple) :
    ⟪T.coroot a, C.rho⟫ = 1 := by
  have e : C.invs (C.s hT ha) = {a} := by
    ext b
    rw [Finset.mem_singleton, C.invs_iff, C.s_symm]
    refine ⟨fun h ↦ not_not.mp (fun ne ↦ h.2 (C.aux_refl_mem_pos hT ha h.1 ne)), ?_⟩
    rintro rfl
    rw [C.refl_neg ha]
    exact ⟨C.simple_subset ha, C.not_neg (C.simple_subset ha)⟩
  have h := C.aux_w_rho (C.s hT ha)
  rw [e, Finset.sum_singleton] at h
  change T.refl a _ = _ at h
  rw [T.refl_apply, sub_right_inj] at h
  apply smul_left_injective ℝ (T.aux_mem_roots.mp (C.root ha)).1
  exact h.trans (one_smul ℝ a).symm

public lemma aux_exists_w_dominant (hT : T.IsMax) (x) :
    ∃ w : T.W, C.Dominant (w.val x) := by
  obtain ⟨v, hv⟩ := C.exists_strict
  let := Fintype.ofFinite T.W
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image
    (fun w : T.W ↦ ⟪w.val x, v⟫) Finset.univ_nonempty
  refine ⟨w, C.aux_dominant_iff.mpr fun a ha ↦ ?_⟩
  have h := hw (C.s hT ha * w) (Finset.mem_univ _)
  change ⟪T.refl a (w.val x), v⟫ ≤ ⟪w.val x, v⟫ at h
  rw [T.refl_apply, inner_sub_left, sub_le_self_iff, real_inner_smul_left] at h
  exact (mul_nonneg_iff_of_pos_right (hv a (C.simple_subset ha))).mp h

private lemma invs_descent (hT : T.IsMax) (w : T.W) (ha : a ∈ C.simple)
    (hd : -w.val a ∈ C.pos) : (C.invs (w * C.s hT ha)).card + 1 = (C.invs w).card := by
  have e : C.invs (w * C.s hT ha) = (C.invs w).erase (-w.val a) := by
    ext b
    rw [C.invs_iff, Finset.mem_erase]
    change _ ∧ (C.s hT ha).val.symm (w.val.symm b) ∉ C.pos ↔ _
    rw [C.s_symm]
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨?_, (C.invs_iff w).mpr ⟨hb, fun hp ↦
        hn (C.aux_refl_mem_pos hT ha hp (fun he ↦ C.not_neg ?_ hd))⟩⟩
      · rintro rfl
        rw [map_neg, w.val.symm_apply_apply, map_neg, C.refl_neg ha, neg_neg] at hn
        exact hn (C.simple_subset ha)
      · rwa [← he, w.val.apply_symm_apply]
    · rintro ⟨hne, hi⟩
      obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hi
      refine ⟨hb, fun hn ↦ C.not_neg hn ?_⟩
      rw [← map_neg]
      exact C.aux_refl_mem_pos hT ha hp
        (fun he ↦ hne (by rw [← he, map_neg, neg_neg, w.val.apply_symm_apply]))
  have hm : -w.val a ∈ C.invs w :=
    Finset.mem_filter.mpr ⟨hd, by
      rw [map_neg, w.val.symm_apply_apply, neg_neg]
      exact C.simple_subset ha⟩
  rw [e, Finset.card_erase_add_one hm]

variable [ConnectedSpace G]

private lemma exists_descent (hT : T.IsMax) (w : T.W) (hn : w ≠ 1) :
    ∃ a ∈ C.simple, -w.val a ∈ C.pos := by
  by_contra! h
  obtain ⟨x, hx⟩ := C.exists_strict
  have hw : ∀ b ∈ C.pos, w.val b ∈ C.pos := C.pos_induction _ (by
    intro a ha
    exact (C.aux_pos_or_neg ((T.aux_w_mem_roots w).mpr (C.root ha))).resolve_right (h a ha))
    (fun b _ c _ hp hb hc ↦
      C.mem_pos hx ((T.aux_w_mem_roots w).mpr (C.pos_subset hp)) (by
        rw [map_add, inner_add_left]
        exact (add_pos (hx _ hb) (hx _ hc)).le))
  have e : C.invs w = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun a ha ↦ ?_)
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp ha
    have hh := hw _ hn
    rw [map_neg, w.val.apply_symm_apply] at hh
    exact C.not_neg hp hh
  have hr : C.Strict C.rho := C.aux_strict_iff.mpr
    (fun a ha ↦ by rw [C.aux_coroot_rho hT ha]; exact zero_lt_one)
  exact hn (hT.aux_eq_one_of_regular (C.aux_strict_iff_dominant_regular.mp hr).2 w (by
    rw [C.aux_w_rho, e, Finset.sum_empty, sub_zero]))

private lemma w_induction (hT : T.IsMax) (p : T.W → Prop) (one : p 1)
    (step : ∀ (w : T.W) (a) (ha : a ∈ C.simple), -w.val a ∈ C.pos →
      p (w * C.s hT ha) → p w)
    (w : T.W) : p w := by
  refine (measure fun w ↦ (C.invs w).card).wf.induction w ?_
  intro w ih
  obtain rfl | hn := eq_or_ne w 1
  · exact one
  obtain ⟨a, ha, hd⟩ := C.exists_descent hT w hn
  exact step w a ha hd (ih _ (Nat.lt_of_succ_le (C.invs_descent hT w ha hd).le))

public lemma aux_closure_reflections (hT : T.IsMax) :
    Subgroup.closure (T.refl '' (C.simple : Set T.h)) = T.W := by
  let S := Subgroup.closure (T.refl '' (C.simple : Set T.h))
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact (C.s hT ha).prop
  · suffices ∀ w : T.W, w.val ∈ S from fun w hw ↦ this ⟨w, hw⟩
    refine C.w_induction hT _ (one_mem S) (fun w a ha _ ih ↦ ?_)
    change w.val * T.refl a ∈ S at ih
    have hm : T.refl a ∈ S := Subgroup.subset_closure ⟨a, ha, rfl⟩
    exact mul_inv_cancel_right w.val (T.refl a) ▸ S.mul_mem ih (S.inv_mem hm)

omit [ConnectedSpace G] in
private lemma diff (hT : T.IsMax) (w : T.W) (ha : a ∈ C.simple) (x : T.h) :
    (w * C.s hT ha).val x - w.val x = ⟪T.coroot a, x⟫ • (-w.val a) := by
  change w.val (T.refl a x) - _ = _
  rw [T.refl_apply, map_sub, map_smul, smul_neg]
  abel

public lemma aux_coneLE_w (hT : T.IsMax) (hx : C.Dominant x) :
    ∀ w : T.W, C.ConeLE (w.val x) x := by
  refine C.w_induction hT _ (fun _ _ ↦ le_rfl) (fun w a ha hd ih v hv ↦
    le_trans ?_ (ih v hv))
  rw [← sub_nonneg, ← inner_sub_left, C.diff, real_inner_smul_left]
  exact mul_nonneg (C.aux_dominant_iff.mp hx a ha) (hv _ hd)

public lemma aux_eq_of_dominant (hT : T.IsMax) (hx : C.Dominant x) (w : T.W)
    (hw : C.Dominant (w.val x)) : w.val x = x := by
  by_contra h
  have e := real_inner_self_pos.mpr (sub_ne_zero.mpr h)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x (w.val x),
    w.val.inner_map_map] at e
  have k := C.aux_coneLE_w hT hx w _ hw
  rw [w.val.inner_map_map] at k
  linarith

public lemma aux_rootLE_w_of_integral (hT : T.IsMax) (hx : C.Dominant x)
    (hi : ∀ a ∈ C.simple, ∃ n : ℤ, ⟪T.coroot a, x⟫ = n) :
    ∀ w : T.W, C.RootLE (w.val x) x := by
  refine C.w_induction hT _ (RootLE.refl C x) (fun w a ha hd ih ↦
    RootLE.trans ?_ ih)
  obtain ⟨n, hn⟩ := hi a ha
  have h : 0 ≤ (n : ℝ) := by rw [← hn]; exact C.aux_dominant_iff.mp hx a ha
  norm_cast at h
  lift n to ℕ using h
  rw [RootLE, C.diff, hn, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact nsmul_mem (AddSubmonoid.subset_closure hd) _

public lemma aux_det_eq (hT : T.IsMax) :
    ∀ w : T.W, w.val.toLinearEquiv.toLinearMap.det = (-1) ^ (C.invs w).card := by
  refine C.w_induction hT _ ?_ (fun w a ha hd ih ↦ ?_)
  · have e : C.invs 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a h ↦ by
      obtain ⟨hp, hn⟩ := (C.invs_iff _).mp h
      exact hn hp)
    rw [e, Finset.card_empty, pow_zero]
    exact LinearMap.det_id
  · change (w.val.toLinearEquiv.toLinearMap ∘ₗ
      (T.refl a).toLinearEquiv.toLinearMap).det = _ at ih
    have hs : (T.refl a).toLinearEquiv.toLinearMap.det = -1 := by
      rw [refl, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (T.aux_mem_roots.mp (C.root ha)).1, pow_one]
    rw [LinearMap.det_comp, hs] at ih
    rw [← C.invs_descent hT w ha hd, pow_succ, ← ih]
    ring

end Chamber

end OAI.LieTheory.Langlands.SubTor
