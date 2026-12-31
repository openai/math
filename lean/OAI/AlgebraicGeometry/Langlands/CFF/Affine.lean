module

public import OAI.AlgebraicGeometry.Langlands.CFF.Pic

/-! # Affine coordinate rings -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

variable {S T : Set (Place k F)}

open scoped Algebra in
theorem finite_affine (t : affine S) (ht : t ≠ 0) (hp : ∀ w ∈ S, w.ord t < 0) :
    Module.Finite k[t] (affine S) := by
  let R := affine S
  let M := poles k (t : F)
  let L (n : ℕ) := (sections (n • M)).comap R.val.toLinearMap
  have hm : Monotone L := fun _ _ h ↦ Submodule.comap_mono
    (sections_mono (nsmul_le_nsmul_left (poles_nonneg _) h))
  let I := Ideal.span ({t} : Set R)
  let q := (Ideal.Quotient.mkₐ k I).toLinearMap
  have : Module.Finite k (R ⧸ I) := finite_quotient _ (by simpa [I])
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, n ≤ m → (L n).map q = (L m).map q :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance
      ⟨fun n ↦ (L n).map q, fun _ _ h ↦ Submodule.map_mono (hm h)⟩
  let V := Submodule.span k[t] (L n : Set R)
  have le : (L n : Set R) ⊆ V := Submodule.subset_span
  have all (m) (x : R) (hx : x ∈ L m) : x ∈ V := by
    induction m generalizing x with
    | zero => exact le (hm (Nat.zero_le n) hx)
    | succ m ih =>
      rcases le_total (m + 1) n with h | h
      · exact le (hm h hx)
      have hq : q x ∈ (L n).map q := hn _ h ▸ Submodule.mem_map_of_mem hx
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hq
      have hz : x - y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show q (x - y) = 0 by rw [map_sub, he, sub_self])
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hz
      suffices hz' : z ∈ L m by
        rw [← sub_add_cancel x y, hz]
        exact add_mem (V.smul_mem (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : k[t]) (ih z hz')) (le hy)
      have htz : t * z ∈ L (m + 1) := hz ▸ sub_mem hx (hm h hy)
      intro w
      change w.Has (z : F) _
      simp only [M, Finsupp.smul_apply, nsmul_eq_mul, poles_apply]
      by_cases hw : w ∈ S
      · obtain hne | hne := eq_or_ne (z : F) 0
        · exact .inl hne
        have ht' : (t : F) ≠ 0 := fun e ↦ ht (Subtype.ext e)
        have hl : -(((m + 1) • M) w) ≤ w.ord ((t : F) * z) :=
          (htz w).le (mul_ne_zero ht' hne)
        right
        have hn := hp w hw
        simp [M, w.ord_mul ht' hne, max_eq_left (neg_nonneg.mpr hn.le)] at hl ⊢
        rw [add_mul] at hl
        omega
      · exact .inr ((neg_nonpos.mpr (by positivity)).trans
          (w.ord_nonneg (mem_affine.mp z.property w hw)))
  have htop : V = ⊤ := by
    refine top_unique (fun x _ ↦ ?_)
    let d := poles k (x : F)
    apply all (deg d).toNat
    intro w
    right
    simp only [M, Finsupp.smul_apply, nsmul_eq_mul, poles_apply]
    by_cases hw : w ∈ S
    · have hw' := hp w hw
      have hd : - w.ord x ≤ deg d :=
        le_trans (le_max_left ..) (le_deg (poles_nonneg _) w)
      exact neg_le.mp (hd.trans ((Int.self_le_toNat _).trans
        (le_mul_of_one_le_right (by omega) (by omega))))
    · exact (neg_nonpos.mpr (by positivity)).trans (w.ord_nonneg (mem_affine.mp x.property w hw))
  have hf : Module.Finite k (L n) :=
    Module.Finite.of_injective (R.val.toLinearMap.restrict
      (show ∀ x ∈ L n, _ ∈ sections (n • M) from fun _ h ↦ h))
      (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (sections (n • M)).subtype e)))
  exact ⟨htop ▸ (Module.Finite.iff_fg.mp hf).span⟩

private theorem tuple_poles (h : S.Finite) :
    ∃ x : F, ∀ w : Place k F, w.ord x < 0 ↔ w ∈ S := by
  induction S, h using Finite.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert v S hv _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := single_pole v
    refine ⟨x + y, fun w ↦ ?_⟩
    have aux (a b : F) (ha : w.ord a < 0) (hb : 0 ≤ w.ord b) : w.ord (a + b) < 0 := by
      rw [(Place.add_ne_stable (w := w) (x := a) (by rintro rfl; simp at ha)
        (y := b) (.inr (by omega))).2]
      exact ha
    obtain rfl | hne := eq_or_ne w v
    · rw [add_comm]
      exact iff_of_true (aux y x ((hy w).mpr rfl) (not_lt.mp (hv ∘ (hx w).mp))) (mem_insert ..)
    rw [mem_insert_iff, or_iff_right hne, ← hx]
    have hy' := not_lt.mp (hne ∘ (hy w).mp)
    exact ⟨fun h ↦ by simpa using aux _ (-y) h (by simpa), fun h ↦ aux _ _ h hy'⟩

theorem exists_poles (h : S.Finite) :
    ∃ x : affine S, x ≠ 0 ∧ ∀ w ∈ S, w.ord x < 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_ne_zero, by simp⟩
  obtain ⟨x, hx⟩ := tuple_poles h
  have hm : x ∈ affine S := mem_affine.mpr fun w hw ↦
    w.mem.mpr (not_lt.mp (hw ∘ (hx w).mp))
  refine ⟨⟨x, hm⟩, fun hz ↦ ?_, fun _ ↦ (hx _).mpr⟩
  have : x = 0 := congrArg Subtype.val hz
  obtain ⟨w, hw⟩ := hne
  simpa [this] using (hx w).mpr hw

open scoped Algebra in
theorem finiteType_affine (h : S.Finite) : Algebra.FiniteType k (affine S) := by
  obtain ⟨t, ht, hp⟩ := exists_poles h
  have := finite_affine t ht hp
  have : Algebra.FiniteType k k[t] := (Subalgebra.fg_iff_finiteType _).mp
    ⟨{t}, by simp⟩
  exact Algebra.FiniteType.trans this inferInstance

theorem fraction_affine (h : S.Nonempty) : IsFractionRing (affine S) F := by
  classical
  obtain ⟨w, hw⟩ := h
  obtain ⟨C, hC⟩ := high_effective w
  apply IsFractionRing.of_field
  intro x
  let P := poles k x
  let D := Finsupp.single w ((C : ℤ) + deg P) - P
  obtain ⟨y, hy⟩ := hC D ⟨_, sub_le_self _ (poles_nonneg _)⟩ (by simp [D])
  obtain ⟨hn, hm⟩ := effectiveVia_iff.mp hy
  have hxy := sections_mul (mem_sections_poles x) hm
  have he {f} (hf : f ∈ sections (P + D)) : f ∈ affine S := by
    rw [mem_affine]
    intro v hv
    have hne : w ≠ v := fun e ↦ hv (e ▸ hw)
    apply v.has_zero.mp
    simpa [D, hne] using hf v
  exact ⟨⟨_, he hxy⟩, ⟨_, he (sections_mono (le_add_of_nonneg_left (poles_nonneg _)) hm)⟩,
    (mul_div_cancel_right₀ _ hn).symm⟩

omit [Curve k F] [IsAlgClosed k] in
theorem affine_le {w : Place k F} (hw : w ∉ S) : affine S ≤ w.ring :=
  fun _ hx ↦ mem_affine.mp hx w hw

theorem dim_le_one (A : Subalgebra k F) : Ring.DimensionLEOne A := by
  constructor
  intro I hn hp
  have := finite_quotient A hn
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (Algebra.IsIntegral.isField_iff_isField (algebraMap k _).injective).mp (Field.toIsField k)

theorem dedekind_affine (h : S.Nonempty) : IsDedekindDomain (affine S) := by
  have := fraction_affine h
  have := noetherian (affine S)
  have := dim_le_one (affine S)
  have : IsIntegrallyClosed (affine S) := by
    rw [isIntegrallyClosed_iff F]
    intro x hx
    suffices x ∈ affine S from ⟨⟨x, this⟩, rfl⟩
    rw [mem_affine]
    intro w hw
    let := (Subalgebra.inclusion (affine_le hw)).toAlgebra
    have : IsScalarTower (affine S) w.ring F := .of_algebraMap_eq (fun _ ↦ rfl)
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (show IsIntegral w.ring x from hx.tower_top)
    exact y.property
  exact {}

end OAI.AlgebraicGeometry.Langlands.CFF
