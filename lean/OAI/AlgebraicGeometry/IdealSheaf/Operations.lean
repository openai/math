module

public import OAI.AlgebraicGeometry.IdealSheaf.PrimeStalk

/-!
# Operations on quasi-coherent ideals

Stalks detect order and equality of ideals. They commute with sums,
products and finite intersections. We describe the behavior of these
operations under pullback, the ascending chain condition on Noetherian
schemes and the correspondence between radical ideals and reduced
closed subschemes.
-/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.AlgebraicGeometry.IdealSheaf

section ChainCondition

variable {X : Scheme.{u}}

/-- ACC on ideal sheaves on a Noetherian scheme. -/
instance [CompactSpace X] [IsLocallyNoetherian X] :
    WellFoundedGT X.IdealSheafData := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have stab (U : X.affineOpens) :
      ∃ n, ∀ m, n ≤ m → (c n).ideal U = (c m).ideal U := by
    let d : ℕ →o Ideal Γ(X, U) :=
      ⟨fun n ↦ (c n).ideal U, fun _ _ h ↦ c.monotone h U⟩
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact wellFoundedGT_iff_monotone_chain_condition.mp inferInstance d
  choose n hn using stab
  obtain ⟨s, hs⟩ := TopologicalSpace.IsOpenCover.exists_finite_of_compactSpace
    (iSup_affineOpens_eq_top X)
  refine ⟨s.sup n, fun m hm ↦ ext_of_iSup_eq_top (fun i : s ↦ i.1) hs ?_⟩
  rintro ⟨U, hU⟩
  have h : n U ≤ s.sup n := Finset.le_sup hU
  exact (hn U _ h).symm.trans (hn U _ (h.trans hm))

end ChainCondition

section Stalks

variable {X Y : Scheme.{u}} (I J : X.IdealSheafData)

/-! ## Order via stalks -/

lemma stalk_mono (x : X) {I J : X.IdealSheafData} (h : I ≤ J) :
    stalk I x ≤ stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx]
  exact Ideal.map_mono (h U)

lemma mem_ideal_iff_stalk {U : X.affineOpens} {s : Γ(X, U)} :
    s ∈ I.ideal U ↔
      ∀ (x : X) (hx : x ∈ U.val), X.presheaf.germ _ x hx s ∈ stalk I x := by
  rw [U.property.mem_ideal_iff]
  refine forall_congr' (fun x ↦ forall_congr' fun hx ↦ ?_)
  rw [stalk_eq I hx]

lemma ideal_le_iff_stalk (U : X.affineOpens) :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.val, stalk I x ≤ stalk J x := by
  rw [U.property.ideal_le_iff]
  refine forall_congr' (fun x ↦ forall_congr' fun hx ↦ ?_)
  rw [stalk_eq I hx, stalk_eq J hx]

lemma ideal_eq_iff_stalk (U : X.affineOpens) :
    I.ideal U = J.ideal U ↔ ∀ x ∈ U.val, stalk I x = stalk J x := by
  simp_rw [le_antisymm_iff, ideal_le_iff_stalk, forall_and]

lemma le_iff_stalk_le {I J : X.IdealSheafData} :
    I ≤ J ↔ ∀ x : X, stalk I x ≤ stalk J x :=
  ⟨fun h x ↦ stalk_mono x h,
    fun h U ↦ (ideal_le_iff_stalk _ _ U).mpr fun x _ ↦ h x⟩

lemma eq_iff_stalk_eq {I J : X.IdealSheafData} :
    I = J ↔ ∀ x : X, stalk I x = stalk J x := by
  simp_rw [le_antisymm_iff, le_iff_stalk_le, forall_and]

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x : X, stalk I x = stalk J x) :
    I = J := eq_iff_stalk_eq.mpr h

/-! ## Operations -/

lemma stalk_top (x : X) : stalk (⊤ : X.IdealSheafData) x = ⊤ := by
  rw [← one_eq_top, stalk_one, Ideal.one_eq_top]

lemma stalk_bot (x : X) : stalk (⊥ : X.IdealSheafData) x = ⊥ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx]
  exact Ideal.map_bot

lemma stalk_sup (x : X) : stalk (I ⊔ J) x = stalk I x ⊔ stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, stalk_eq _ hx]
  exact Ideal.map_sup _ _ _

lemma stalk_inf (x : X) : stalk (I ⊓ J) x = stalk I x ⊓ stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, stalk_eq _ hx]
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := U.property.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_inf (U.property.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U) (J.ideal U)

lemma stalk_iSup {ι : Sort*} (K : ι → X.IdealSheafData) (x : X) :
    stalk (⨆ i, K i) x = ⨆ i, stalk (K i) x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [← iSup_plift_down K, ← iSup_plift_down (fun i ↦ stalk (K i) x)]
  simp_rw [stalk_eq _ hx, ideal_iSup, iSup_apply, Ideal.map_iSup]

lemma stalk_finset_inf {ι : Type*} (s : Finset ι) (K : ι → X.IdealSheafData) (x : X) :
    stalk (s.inf K) x = s.inf (fun i ↦ stalk (K i) x) :=
  Finset.apply_inf_eq_inf_comp (fun I : X.IdealSheafData ↦ stalk I x)
    (fun I J ↦ stalk_inf I J x) (stalk_top x)

lemma stalk_iInf {ι : Sort*} [Finite ι] (K : ι → X.IdealSheafData) (x : X) :
    stalk (⨅ i, K i) x = ⨅ i, stalk (K i) x := by
  let := Fintype.ofFinite (PLift ι)
  rw [← iInf_plift_down K, ← iInf_plift_down (fun i ↦ stalk (K i) x),
    ← Finset.inf_univ_eq_iInf, stalk_finset_inf, Finset.inf_univ_eq_iInf]

lemma stalk_biInf {ι : Type*} (K : ι → X.IdealSheafData) {s : Set ι} (hs : s.Finite)
    (x : X) :
    stalk (⨅ i ∈ s, K i) x = ⨅ i ∈ s, stalk (K i) x := by
  have : Finite s := hs
  rw [iInf_subtype', stalk_iInf, iInf_subtype]

lemma ideal_prod {ι : Type*} (s : Finset ι) (K : ι → X.IdealSheafData)
    (U : X.affineOpens) :
    (∏ i ∈ s, K i).ideal U = ∏ i ∈ s, (K i).ideal U := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.prod_insert h,
      ideal_mul, Pi.mul_apply, ih]

lemma support_inf : (I ⊓ J).support = I.support ⊔ J.support := by
  rw [← support_radical, radical_inf, ← radical_mul, support_radical, support_mul]

lemma support_prod {ι : Type*} (s : Finset ι) (K : ι → X.IdealSheafData) :
    (∏ i ∈ s, K i).support = ⨆ i ∈ s, (K i).support := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h, support_mul, ih, Finset.iSup_insert]

lemma mem_support_prod {ι : Type*} (s : Finset ι) (K : ι → X.IdealSheafData) (x : X) :
    x ∈ (∏ i ∈ s, K i).support ↔ ∃ i ∈ s, x ∈ (K i).support := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
    exact id
  | @insert i s h ih =>
    rw [Finset.prod_insert h, support_mul]
    change x ∈ (K i).support ∨ x ∈ (∏ j ∈ s, K j).support ↔ _
    simp [ih]

lemma mem_support_iInf {ι : Sort*} [Finite ι] (K : ι → X.IdealSheafData) (x : X) :
    x ∈ (⨅ i, K i).support ↔ ∃ i, x ∈ (K i).support := by
  simp_rw [mem_support_iff_stalk, stalk_iInf, ne_eq, iInf_eq_top, not_forall]

lemma support_iInf {ι : Sort*} [Finite ι] (K : ι → X.IdealSheafData) :
    (⨅ i, K i).support = ⨆ i, (K i).support := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_support_iInf K x).mp hx
    exact le_iSup (fun i ↦ (K i).support) i hi
  · exact iSup_le fun i ↦ support_antitone (iInf_le K i)

/-! ## Pullback -/

@[reassoc]
lemma appLE_comp_germ (f : Y ⟶ X)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    f.appLE _ _ h ≫ Y.presheaf.germ _ y hy =
      X.presheaf.germ _ (f y) (h hy) ≫ f.stalkMap y := by
  erw [Hom.appLE, Category.assoc, Y.presheaf.germ_res, Hom.germ_stalkMap]

lemma ideal_comap (f : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.val ≤ f ⁻¹ᵁ U.val) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE _ _ h).hom := by
  refine V.property.ideal_ext_iff.mpr fun y hy ↦ ?_
  have hx : f y ∈ U.val := h hy
  rw [← stalk_eq _ hy, stalk_comap, stalk_eq I hx,
    Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    appLE_comp_germ]

lemma ideal_comap_app (f : Y ⟶ X) (U : X.affineOpens)
    (h : IsAffineOpen (f ⁻¹ᵁ U.val)) :
    (I.comap f).ideal ⟨_, h⟩ = (I.ideal U).map (f.app U.val).hom := by
  simpa [Hom.appLE] using (ideal_comap I) f U ⟨_, h⟩ le_rfl

lemma mem_support_comap (f : Y ⟶ X) (y : Y) :
    y ∈ (I.comap f).support ↔ f y ∈ I.support := by
  rw [support_comap]
  rfl

lemma comap_mul (f : Y ⟶ X) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine ext_stalk fun y ↦ ?_
  rw [stalk_comap, stalk_mul, Ideal.map_mul, stalk_mul, stalk_comap, stalk_comap]

lemma comap_pow (n : ℕ) (f : Y ⟶ X) :
    (I ^ n).comap f = I.comap f ^ n := by
  refine ext_stalk fun y ↦ ?_
  rw [stalk_comap, stalk_pow, Ideal.map_pow, stalk_pow, stalk_comap]

lemma comap_prod {ι : Type*} (s : Finset ι) (K : ι → X.IdealSheafData) (f : Y ⟶ X) :
    (∏ i ∈ s, K i).comap f = ∏ i ∈ s, (K i).comap f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => rw [Finset.prod_insert h, comap_mul, ih, Finset.prod_insert h]

lemma comap_iSup {ι : Sort*} (K : ι → X.IdealSheafData) (f : Y ⟶ X) :
    (⨆ i, K i).comap f = ⨆ i, (K i).comap f :=
  (map_gc f).l_iSup

lemma map_iInf {ι : Sort*} (K : ι → X.IdealSheafData) (f : X ⟶ Y) :
    (⨅ i, K i).map f = ⨅ i, (K i).map f :=
  (map_gc f).u_iInf

lemma map_stalkSpecializes {x y : X} (h : x ⤳ y) :
    (stalk I y).map (X.presheaf.stalkSpecializes h).hom = stalk I x := by
  obtain ⟨U, hy⟩ := exists_mem_affineOpens y
  have hx : x ∈ U.val := h.mem_open U.val.isOpen hy
  rw [stalk_eq I hy, Ideal.map_map, ← CommRingCat.hom_comp,
    X.presheaf.germ_stalkSpecializes, stalk_eq I hx]

/-! ## Further operations -/

@[expose] noncomputable section

/-- Largest quasi-coherent ideal whose product with `J` is contained in `I`.
On locally Noetherian schemes this is computed stalkwise or affine-locally. -/
def colon (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K, ⨆ (_ : J * K ≤ I), K

/-- Ideal sheaf generated by a global section. -/
def principal (s : Γ(X, ⊤)) : X.IdealSheafData :=
  ofIdealTop (Ideal.span {s})

end

end Stalks

section Reduced

open CategoryTheory TopologicalSpace

variable {X Y : Scheme}

lemma isReduced_subscheme_iff (I : X.IdealSheafData) :
    IsReduced I.subscheme ↔ I.radical = I := by
  rw [IsReduced.iff_of_openCover _ I.subschemeCover.openCover]
  change (∀ U : X.affineOpens, IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U)))) ↔ _
  simp only [affine_isReduced_iff]
  change (∀ U : X.affineOpens, _root_.IsReduced (Γ(X, U) ⧸ I.ideal U)) ↔ _
  simp only [← Ideal.isRadical_iff_quotient_reduced, Ideal.radical_eq_iff.symm]
  constructor
  · intro h
    ext U : 2
    exact h U
  · intro e U
    rw [← radical_ideal, e]

lemma radical_vanishingIdeal (C : Closeds X) :
    (vanishingIdeal C).radical = vanishingIdeal C := by
  rw [← vanishingIdeal_support]
  rfl

lemma radical_radical (I : X.IdealSheafData) : I.radical.radical = I.radical := by
  rw [← vanishingIdeal_support, support_radical, vanishingIdeal_support]

lemma isReduced_vanishingIdeal (C : Closeds X) : IsReduced (vanishingIdeal C).subscheme :=
  (isReduced_subscheme_iff _).mpr (radical_vanishingIdeal _)

lemma isReduced_radical (I : X.IdealSheafData) : IsReduced I.radical.subscheme :=
  (isReduced_subscheme_iff _).mpr (radical_radical _)

lemma radical_map (I : X.IdealSheafData) (f : X ⟶ Y) [QuasiCompact f] :
    (I.map f).radical = I.radical.map f := by
  rw [← vanishingIdeal_support, support_map, ← vanishingIdeal_support, map_vanishingIdeal]

lemma isReduced_map (I : X.IdealSheafData) (f : X ⟶ Y) [h : IsReduced I.subscheme] :
    IsReduced (I.map f).subscheme := by
  rw [← (isReduced_subscheme_iff I).mp h, ← vanishingIdeal_support, map_vanishingIdeal]
  exact isReduced_vanishingIdeal _

end Reduced

end OAI.AlgebraicGeometry.IdealSheaf
