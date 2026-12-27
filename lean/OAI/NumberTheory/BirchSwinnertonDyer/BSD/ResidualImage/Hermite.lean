module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Elimination of virtually abelian quotients with controlled ramification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Filter Function GalAbs Subgroup

variable {K : Type} [Field K] [NumberField K] [Places K]

section CFT

open CFT

lemma finite_restricted_index : ((restricted (K := K) ∅).map q).FiniteIndex := by
  let H := (restricted (K := K) ∅).map q
  have ho : IsOpen (H : Set (Classes K)) :=
    QuotientGroup.isOpenMap_coe _ (restricted_open ∅)
  have : DiscreteTopology (Classes K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr ho
  suffices Finite (Classes K ⧸ H) from ⟨Nat.card_pos.ne'⟩
  let a := q (scale K)
  have ha : a ∈ H := ⟨_, scale_in ∅, rfl⟩
  apply Finite.of_finite_univ
  refine ((compact_slab 0 (logSize a)).image (QuotientGroup.continuous_mk (N := H)))
    |>.finite_of_discrete.subset ?_
  rintro ⟨x⟩ -
  obtain ⟨z, hz⟩ := into_slab (scale_pos (K := K)) x
  refine ⟨_, hz, ?_⟩
  change _ = QuotientGroup.mk x
  rw [QuotientGroup.eq]
  have hp : (x / a^z)⁻¹ * x = a^z := inv_mul_eq_iff_eq_mul.mpr (div_mul_cancel _ _).symm
  rw [hp]; exact H.zpow_mem ha z

lemma order_unram_bounded :
    ∃ C, ∀ m : GChar K, (∀ v, m.unr v) → m.order ≤ C := by
  refine ⟨2 * ((restricted (K := K) ∅).map q).index, ?_⟩
  intro m hm
  let f := (powMonoidHom 2).comp m.χ
  have hf : m.χ.ker ≤ f.ker := fun x hx ↦ by
    change m.χ x = 1 at hx
    change m.χ x ^ 2 = 1
    rw [hx, one_pow]
  let n : GChar K := ⟨f, f.ker.isOpen_of_mem_nhds
    (mem_of_superset (m.small.mem_nhds (one_mem _)) hf)⟩
  have le : restricted ∅ ≤ n.locNorm := by
    rintro x hx (v|v)
    · exact n.U_le_N ((hm v).trans hf) (hx _ (by simp))
    · have h : n.χ v.conj = 1 := by
        change m.χ v.conj ^ 2 = 1
        rw [← map_pow, v.conj_sq, map_one]
      have : n.N (.infinite v) = ⊤ := (GChar.arch_trivial v (n.atV (.infinite v)) h).2
      rw [this]; trivial
  have := finite_restricted_index (K := K)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (n.first.trans (index_antitone (map_mono le))))
  let d := 2 * n.order
  have : NeZero d := ⟨(Nat.mul_pos (by decide) n.pos).ne'⟩
  have h (x : m.χ.range) : x.val.toAdd ∈ Common.QModZ.torsion d := by
    obtain ⟨_, σ, rfl⟩ := x
    change m.χ σ ^ (2 * n.order) = 1
    rw [pow_mul]
    exact n.pow_order σ
  have b := Nat.card_le_card_of_injective (β := Common.QModZ.torsion d)
    (fun x ↦ ⟨_, h x⟩) (fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e))
  rwa [Common.QModZ.card_torsion] at b

end CFT

lemma finite_bounded_quotients (S : Finset (FPlace ℚ)) (d : ℕ) :
    {U : Subgroup (GalAbs ℚ) | U.Normal ∧ IsOpen (U : Set (GalAbs ℚ)) ∧
      U.index ≤ d ∧ ∀ v ∉ S, v.inertia ≤ U}.Finite := by
  let m := ∏ v ∈ S, v.p.val
  have mp : 0 < m := Finset.prod_pos (fun v _ ↦ v.p.prop.pos)
  let N := (d * m) ^ d
  refine ((NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) N).image
    (fun K ↦ K.val.fixingSubgroup)).subset ?_
  rintro U ⟨_, ho, hd, hu⟩
  obtain ⟨L, hL⟩ := exists_quotient_ker_eq _ ho
  refine ⟨⟨L.toIntermediateField, inferInstance⟩, ?_, (quotient_ker_val _).symm.trans hL⟩
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := L.isGalois
  change |NumberField.discr L| ≤ (N : ℤ)
  let i := GalAbs.lift ℚ L
  have hi : (GalAbs.restrict i).range = U :=
    (ker_quotient (E := L) L.val i).symm.trans hL
  rw [← hi, index_range_restrict] at hd
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  have dp : 0 < Module.finrank ℚ L := Module.finrank_pos
  have : (Module.finrank ℚ L * m) ^ Module.finrank ℚ L ≤ N := by
    unfold N
    gcongr
    exact Nat.mul_pos (dp.trans_le hd) mp
  refine le_trans (Nat.le_of_dvd (by positivity) ?_) this
  apply natAbs_discr_dvd_pow
  intro p
  contrapose
  rw [not_dvd_discr_iff_ramificationIdx]
  rintro h w rfl
  let v := w.below ℚ
  obtain ⟨a, ha⟩ := v.exists_over (w := w) rfl
  rw [← ha, ← FPlace.inertia_le_ker_iff, ker_quotient _ i, hi]
  refine hu _ (fun hv ↦ h ?_)
  rw [← w.p_below ℚ]
  exact Finset.dvd_prod_of_mem (fun v ↦ v.p.val) hv

variable (W : Subgroup (GalAbs ℚ)) {Q : Type} [Group Q]

/-- Our quotients have controlled agreement on inertia. -/
structure Controlled (q : GalAbs ℚ →* Q) : Prop where
  surj : Surjective q
  op : IsOpen (q.ker : Set (GalAbs ℚ))
  ram (v : FPlace ℚ) : W ⊓ v.inertia ≤ q.ker

lemma shrink_bounded_index [W.Normal] (hw : IsOpen (W : Set (GalAbs ℚ))) (d : ℕ) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ W ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
      ∀ {G : Type} [Group G] [Finite G] {q : GalAbs ℚ →* G}, Controlled W q →
        ∀ A : Subgroup G, A.index ≤ d → U ≤ A.comap q := by
  classical
  have hs := eventually_cofinite.mp (FPlace.eventually_inertia_le hw)
  let P := {N : Subgroup (GalAbs ℚ) | N.Normal ∧ IsOpen (N : Set (GalAbs ℚ)) ∧
    N.index ≤ d.factorial ∧ ∀ v ∉ hs.toFinset, v.inertia ≤ N}
  have : Finite P := finite_bounded_quotients _ _
  have (n : P) : n.val.Normal := n.property.1
  have := normal_iInf_normal this
  refine ⟨W ⊓ ⨅ n : P, n.val, inf_le_left, ?_, by infer_instance, ?_⟩
  · rw [coe_inf, coe_iInf]
    exact hw.inter (isOpen_iInter_of_finite (fun n ↦ n.property.2.1))
  intro G _ _ q h A hd
  let N := A.normalCore.comap q
  suffices N ∈ P from inf_le_right.trans (iInf_le_of_le ⟨N, this⟩
    (comap_mono A.normalCore_le))
  refine ⟨inferInstance, N.isOpen_of_mem_nhds
    (mem_of_superset (h.op.mem_nhds (one_mem _)) (ker_le_comap _ _)), ?_, ?_⟩
  · -- Standard permutation-action bound (cf. Mathlib.GroupTheory.IndexNormal).
    refine le_trans ?_ (Nat.factorial_le hd)
    dsimp only [N]
    rw [index_comap_of_surjective _ h.surj, normalCore_eq_ker, index_ker]
    apply le_trans (card_le_card_group _)
    let := Fintype.ofFinite (G ⧸ A)
    rw [index_eq_card, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  · intro v hv
    have : v.inertia ≤ W := by simpa using hv
    exact le_trans (le_inf this le_rfl) ((h.ram v).trans (ker_le_comap _ _))

lemma realize [W.Normal] (hw : IsOpen (W : Set (GalAbs ℚ))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L),
      (restrict (GalAbs.lift ℚ L)).range = W := by
  obtain ⟨L, h⟩ := exists_quotient_ker_eq W hw
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := L.isGalois
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    (ker_quotient (E := L) L.val _).symm.trans h⟩

variable {W} {q : GalAbs ℚ →* Q}

lemma Controlled.unram [wn : W.Normal] (h : Controlled W q)
    (hle : (restrict (GalAbs.lift ℚ K)).range ≤ W)
    (w : FPlace K) {τ : GalAbs K} (hτ : τ ∈ w.inertia) :
    q (restrict (GalAbs.lift ℚ K) τ) = 1 := by
  let v := w.below ℚ
  let := w.completionAlg (show w.below ℚ = v from rfl)
  obtain ⟨σ, s⟩ := (w.isCompletionTower (v := v) rfl).exists_square_fin
    (GalAbs.lift ℚ K) (GalAbs.lift _ _)
  have eq := h.ram v ⟨wn.conj_mem _ (hle ⟨τ, rfl⟩) σ, (s.mem_inertia_iff τ).mpr hτ⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_inv_eq_one] at eq
  exact mul_left_cancel (eq.trans (mul_one _).symm)

lemma image_character_bound (U : Subgroup (GalAbs ℚ)) [U.Normal]
    (hu : IsOpen (U : Set (GalAbs ℚ))) :
    ∃ C : ℕ, ∀ {G : Type} [Group G] {q : GalAbs ℚ →* G}, Controlled U q →
      ∀ χ : (U.map q) →* CFT.QZ, χ.ker.index ≤ C := by
  obtain ⟨L, _, _, _, hr⟩ := realize U hu
  obtain ⟨C, hC⟩ := order_unram_bounded (K := L)
  use C
  intro G _ q h χ
  let r := restrict (GalAbs.lift ℚ L)
  let f := (q.comp r.toMonoidHom).codRestrict (U.map q)
    (fun τ ↦ ⟨_, hr.le ⟨τ, rfl⟩, rfl⟩)
  have hs : Surjective f := by
    rintro ⟨_, σ, hσ, rfl⟩
    obtain ⟨τ, rfl⟩ := hr.ge hσ
    exact ⟨τ, rfl⟩
  let m : CFT.GChar L := ⟨χ.comp f, (χ.comp f).ker.isOpen_of_mem_nhds
    (mem_of_superset ((h.op.preimage r.continuous).mem_nhds (by
      change r 1 ∈ q.ker
      rw [map_one]; exact one_mem _))
      (fun τ hτ ↦ show χ (f τ) = 1 by rw [show f τ = 1 from Subtype.ext hτ, map_one]))⟩
  rw [← index_comap_of_surjective _ hs]
  change m.χ.ker.index ≤ C
  rw [index_ker]
  apply hC
  intro w τ hτ
  change χ (f τ) = 1
  rw [show f τ = 1 from Subtype.ext (h.unram hr.le w hτ), map_one]

lemma index_pos_of_isOpen (hw : IsOpen (W : Set (GalAbs ℚ))) : 0 < W.index := by
  have : DiscreteTopology (GalAbs ℚ ⧸ W) := QuotientGroup.discreteTopology_iff.mpr hw
  have : Finite (GalAbs ℚ ⧸ W) := finite_of_compact_of_discrete
  exact Nat.card_pos

open scoped IsMulCommutative in
/-- A single open normal subgroup kills all controlled finite quotients admitting an
abelian subgroup of index at most d. -/
theorem shrink_virtually_abelian [W.Normal] (hw : IsOpen (W : Set (GalAbs ℚ))) (d : ℕ) :
    ∃ V : Subgroup (GalAbs ℚ), V ≤ W ∧ IsOpen (V : Set (GalAbs ℚ)) ∧ V.Normal ∧
      ∀ {G : Type} [Group G] [Finite G] {q : GalAbs ℚ →* G}, Controlled W q →
        (∃ A : Subgroup G, IsMulCommutative A ∧ A.index ≤ d) → V ≤ q.ker := by
  obtain ⟨U, hu, ho, _, hu'⟩ := shrink_bounded_index W hw d
  obtain ⟨C, hC⟩ := image_character_bound U ho
  obtain ⟨V, hv, hvo, hvn, hv'⟩ := shrink_bounded_index U ho (C * U.index)
  refine ⟨V, hv.trans hu, hvo, hvn, ?_⟩
  rintro G _ _ q h ⟨A, hA, hi⟩ x hx
  have h' : Controlled U q := ⟨h.surj, h.op, fun v ↦ (inf_le_inf_right _ hu).trans (h.ram v)⟩
  let B := U.map q
  have le : B ≤ A := map_le_iff_le_comap.mpr (hu' h A hi)
  have : IsMulCommutative B := by
    refine isMulCommutative_iff.mpr (fun a b ↦ inclusion_injective le ?_)
    rw [map_mul, map_mul, mul_comm]
  let b : B := ⟨q x, x, hv hx, rfl⟩
  suffices Additive.ofMul b = 0 from congrArg Subtype.val (show b = 1 from this)
  refine Common.QModZ.eq_zero ?_
  intro χ
  let ψ : B →* CFT.QZ := AddMonoidHom.toMultiplicative χ
  change b ∈ ψ.ker
  have hi' : (ψ.ker.map B.subtype).index ≤ C * U.index := by
    rw [index_map_subtype]
    exact Nat.mul_le_mul (hC h' ψ)
      (Nat.le_of_dvd (index_pos_of_isOpen ho) (U.index_map_dvd h.surj))
  obtain ⟨y, hy, e⟩ := hv' h' _ hi' hx
  rwa [← show y = b from Subtype.ext e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
