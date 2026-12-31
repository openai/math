module

public import OAI.LieTheory.Langlands.RootAPI
public import OAI.NumberTheory.Langlands.LieAlg.LieSlice
import OAI.LinearAlgebra.Langlands.Complexif.Linear
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Weyl integration: determinant

The relevant determinant in complex root coordinates is triangular.
-/

open Module DirectSum

noncomputable section

universe u

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open LinearAlgebra.Langlands NumberTheory.Langlands

open LieAlg

private lemma triangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (p : ι → Prop)
    (h : ∀ i j, i ≠ j → M i j ≠ 0 → p i ∧ ¬p j) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hn
    apply mul_eq_zero_of_right
    by_contra ne
    have hh i (hi : σ i ≠ i) := h _ _ hi (Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ _))
    apply hn
    ext i
    by_contra hi
    exact (hh _ (σ.injective.ne hi)).2 (hh _ hi).1
  · simp

private lemma triangular_det {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) {S : ι → Submodule ℂ V} (hs : IsInternal S)
    (z : ι) (d : ι → ℂ)
    (h : ∀ i, ∀ x ∈ S i, f x - d i • x ∈ S z)
    (hz : ∀ x ∈ S z, f x = d z • x) :
    f.det = ∏ i, d i ^ finrank ℂ (S i) := by
  let b i := finBasis ℂ (S i)
  let B := hs.collectedBasis b
  let M := LinearMap.toMatrix B B f
  have entry (i j) (he : i.1 ≠ z ∨ j.1 = z) :
      M i j = if j = i then d j.1 else 0 := by
    have hj := hs.collectedBasis_mem b j
    have e : B.repr (f (B j) - d j.1 • B j) i = 0 := by
      rcases he with he|he
      · exact hs.collectedBasis_repr_of_mem_ne b he.symm (h _ _ hj)
      · rw [he, hz _ (by rwa [← he]), sub_self, map_zero]; rfl
    rw [map_sub, map_smul, Basis.repr_self, Finsupp.sub_apply, sub_eq_zero] at e
    unfold M
    rw [LinearMap.toMatrix_apply, e, Finsupp.smul_apply, Finsupp.single_apply]
    split <;> simp
  have off (i j) (hne : i ≠ j) (ne : M i j ≠ 0) : i.1 = z ∧ j.1 ≠ z := by
    have : ¬ (i.1 ≠ z ∨ j.1 = z) := fun he ↦ ne (by rw [entry i j he, ite_eq_right (Ne.symm hne)])
    simpa using this
  have diag (i) : M i i = d i.1 := by rw [entry _ _ (ne_or_eq ..), ite_eq_left rfl]
  rw [← LinearMap.det_toMatrix B]
  change M.det = _
  rw [triangular M (fun i ↦ i.1 = z) off]
  simp_rw [diag]
  rw [Fintype.prod_sigma]
  simp

variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [RootGeometry.{u}] {T : SubTor G}

private lemma det_complex (hT : T.IsMax) (s : T.S)
    (L : LieAlg G →L[ℝ] LieAlg G) (hL : RetractsTangent T.S L) :
    ((AdCLM s.val + L - 1).det : ℂ) = ∏ a ∈ T.roots, (T.char a s - 1) := by
  classical
  let I := insert 0 T.roots
  let S (i : I) := T.rootSpace i.val
  have hs : IsInternal S := by
    apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact T.independent_rootSpace.comp Subtype.val_injective
    rw [← top_le_iff, ← T.iSup_rootSpace]
    apply iSup_le
    intro a
    by_cases ha : T.rootSpace a = ⊥
    · simp [ha]
    have : a ∈ I := Finset.mem_insert.mpr ((eq_or_ne a 0).imp_right fun h ↦ T.mem_roots.mpr ⟨h, ha⟩)
    exact le_iSup S ⟨a, this⟩
  let z : I := ⟨0, Finset.mem_insert_self ..⟩
  let d (a) := if a = 0 then 1 else T.char a s - 1
  let f := Complexif.map (AdCLM s.val + L - 1).toLinearMap
  let P := Complexif.map L.toLinearMap
  have e (a) (x) (hx : x ∈ T.rootSpace a) :
      f x = (T.char a s - 1) • x + P x := by
    rw [sub_smul, one_smul, ← T.Ad_rootSpace hx, sub_add_eq_add_sub]
    rfl
  have ez x (hx : x ∈ T.rootSpace 0) : f x = d 0 • x := by
    obtain ⟨hr, hi⟩ := hT.mem_rootSpace_zero.mp hx
    have p : P x = x := by ext; exact hL.2 _ hr; exact hL.2 _ hi
    simp [e _ x hx, p, d]
  have h (a) (x) (hx : x ∈ T.rootSpace a) : f x - d a • x ∈ T.rootSpace 0 := by
    rcases eq_or_ne a 0 with rfl|ne
    · simp [ez x hx]
    rw [e _ _ hx, show d a = _ from ite_eq_right ne, add_sub_cancel_left]
    exact hT.mem_rootSpace_zero.mpr ⟨hL.1 _, hL.1 _⟩
  rw [ContinuousLinearMap.det, ← Complexif.det_map]
  change f.det = _
  rw [triangular_det f hs z (fun i ↦ d i.val) (fun _ _ hx ↦ h _ _ hx) ez]
  have ne : 0 ∉ T.roots := by simp [T.mem_roots]
  unfold S
  rw [Finset.prod_coe_sort I (fun a ↦ d a ^ finrank ℂ (T.rootSpace a))]
  unfold I
  rw [Finset.prod_insert ne, show d 0 = 1 by simp [d], one_pow, one_mul]
  exact Finset.prod_congr rfl fun a ha ↦ by
    rw [hT.finrank_rootSpace ha, pow_one, show d a = _ from ite_eq_right (T.mem_roots.mp ha).1]

variable (C : T.Chamber)

private lemma prod_roots (f : T.h → ℝ) :
    ∏ a ∈ T.roots, f a = ∏ a ∈ C.pos, f a * f (-a) := by
  classical
  have e : T.roots = C.pos ∪ C.pos.image Neg.neg := by
    ext a
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      exact (C.pos_or_neg h).imp_right fun hn ↦ ⟨_, hn, neg_neg _⟩
    · rintro (h | ⟨_, h, rfl⟩)
      · exact C.pos_subset h
      · exact T.neg_mem_roots.mpr (C.pos_subset h)
  have hd : Disjoint C.pos (C.pos.image Neg.neg) := by
    obtain ⟨_, hv⟩ := C.exists_strict
    apply Finset.disjoint_left.mpr
    intro a ha hn
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
    have h := hv _ ha
    rw [inner_neg_left, neg_pos] at h
    exact h.not_ge (hv _ hb).le
  rw [e, Finset.prod_union hd, Finset.prod_image neg_injective.injOn, Finset.prod_mul_distrib]

public lemma abs_det (hT : T.IsMax) (t : T.S)
    (L : LieAlg G →L[ℝ] LieAlg G) (hL : RetractsTangent T.S L) :
    |(AdCLM t.val⁻¹ + L - 1).det| = C.jacobian t := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Subgroup.coe_inv, det_complex hT t⁻¹ L hL,
    norm_prod, prod_roots C, jacobian]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have hi : T.char a t⁻¹ = (T.char a t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  have hx := T.root_mem_X (C.pos_subset ha)
  rw [T.char_neg hx, hi, inv_inv, Complex.inv_eq_conj (T.norm_char hx t),
    ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj,
    map_one, norm_sub_rev, sq]

omit [RootGeometry.{u}] in
private lemma ad_det (g : G) : |(AdCLM g).det| = 1 := by
  let e : LieAlg G →ₗᵢ[ℝ] LieAlg G := ⟨(AdCLM g).toLinearMap, norm_Ad g⟩
  rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
  exact e.normDet_eq_one

public lemma hasJac (hT : T.IsMax) {F : G → G} {g L}
    (hd : HasLeftDeriv F g L) (hL : RetractsTangent T.S L)
    (t : T.S) (e : F g = t.val) :
    HasJac (fun x ↦ x * F x * x⁻¹) g (ENNReal.ofReal (C.jacobian t)) := by
  let D := (AdCLM g).comp (AdCLM t.val⁻¹ + L - 1)
  refine ⟨D, ?_, ?_⟩
  · have d := ((HasLeftDeriv.self g).mul hd).mul (HasLeftDeriv.inv_self g)
    rw [e] at d
    convert d using 1
    ext x
    simp [D, sub_eq_add_neg]
  have eq : D.det = (AdCLM g).det * (AdCLM t.val⁻¹ + L - 1).det :=
    LinearMap.det_comp _ _
  rw [eq, abs_mul, ad_det, one_mul, C.abs_det hT t L hL]

end OAI.LieTheory.Langlands.SubTor.Chamber
