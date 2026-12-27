module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
Over an algebraically closed field, for X finite over P¹, Pic classes occurring in a
connected family on X have m-divisible difference (m invertible). Indeed nearby
specializations have this property by lifting the mth root of a difference bundle.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

namespace SliceRigidity

open Set

lemma preconnected_closedPoints (T : Type*) [TopologicalSpace T] [JacobsonSpace T]
    [PreconnectedSpace T] : IsPreconnected (closedPoints T) := by
  intro U V hU hV h h₁ h₂
  have cover : univ ⊆ U ∪ V := by
    intro x _
    by_contra hx
    obtain ⟨z, hn, hz⟩ := nonempty_inter_closedPoints ⟨x, hx⟩
      (hU.union hV).isClosed_compl.isLocallyClosed
    exact hn (h hz)
  obtain ⟨x, -, hx⟩ := isPreconnected_univ U V hU hV cover
    (h₁.mono (inter_subset_inter_left _ (subset_univ _)))
    (h₂.mono (inter_subset_inter_left _ (subset_univ _)))
  rw [inter_comm]
  exact nonempty_inter_closedPoints ⟨x, hx⟩ (hU.inter hV).isLocallyClosed

lemma near_global {T I : Type*} [TopologicalSpace T] {s : I → T}
    (hc : IsPreconnected (range s)) {P : I → Prop}
    (h : ∀ i, ∃ U : Set T, IsOpen U ∧ s i ∈ U ∧ ∀ j, s j ∈ U → (P i ↔ P j))
    {i : I} (hi : P i) (j : I) : P j := by
  choose U ho hu he using h
  by_contra hj
  have cover : range s ⊆ (⋃ i, ⋃ (_ : P i), U i) ∪ (⋃ i, ⋃ (_ : ¬P i), U i) := by
    rintro _ ⟨a, rfl⟩
    exact (em (P a)).imp (fun h => mem_iUnion₂.mpr ⟨a,h,hu _⟩)
      (fun h => mem_iUnion₂.mpr ⟨a,h,hu _⟩)
  obtain ⟨_, ⟨k, rfl⟩, hk, hk'⟩ := hc _ _ (isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho _)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho _) cover
    ⟨_, mem_range_self i, mem_iUnion₂.mpr ⟨i,hi,hu _⟩⟩
    ⟨_, mem_range_self j, mem_iUnion₂.mpr ⟨j,hj,hu _⟩⟩
  obtain ⟨a, ha, hka⟩ := mem_iUnion₂.mp hk
  obtain ⟨b, hb, hkb⟩ := mem_iUnion₂.mp hk'
  exact hb ((he b k hkb).mpr ((he a k hka).mp ha))

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] {X Y : Sch k}
variable {u : k →+* R} {v : k →+* S}

lemma slice_zero (L : (X.prod Y).Pics) (y : Y.pt u) (a : R →+* S) (h : a.comp u = v) :
    (X.bc u).bcCls a (X.sliceCls y L) = 0 ↔ X.sliceCls (Y.map a h y) L = 0 := by
  subst v; rw [bc_sliceCls]

lemma slice_div (L : (X.prod Y).Pics) (y : Y.pt u) (m : ℕ)
    (hy : ∃ N, m • N = X.sliceCls y L) (a : R →+* S) (h : a.comp u = v) :
    ∃ N, m • N = X.sliceCls (Y.map a h y) L := by
  subst v
  obtain ⟨M, hM⟩ := hy
  exact ⟨_, by rw [← bc_sliceCls, ← hM, map_nsmul]⟩

lemma slice_pt (L : (X.prod Y).Pics) (s : Y.pt (.id k)) :
    X.sliceCls s L = ((Const.of s).right X).pullCls L := by
  erw [sliceCls, AddMonoidHom.comp_apply, id_bcCls]
  rfl

lemma slice_pt_shift (L : (X.prod Y).Pics) (N : X.Pics) (s : Y.pt (.id k)) :
    X.sliceCls s (L - (X.prodFst Y).pullCls N) = X.sliceCls s L - N := by
  rw [map_sub, slice_pt _ s, slice_pt _ s, pullCls_pullCls]
  change _ - (𝟙 X : X ⟶ X).pullCls _ = _
  rw [id_pullCls]

variable [IsAlgClosed k]

lemma near_etale (m : ℕ) (L : (X.prod Y).Pics)
    (y : Y.pt u) (he : Etale (Y.probe y)) (dy : ∃ N, m • N = X.sliceCls y L)
    (a : R →+* k) (h : a.comp u = .id k) :
    ∃ U : Set Y.scheme.left, IsOpen U ∧ Y.support (Y.map a h y) ∈ U ∧
      ∀ t : Y.pt (.id k), Y.support t ∈ U → ∃ N, m • N = X.sliceCls t L := by
  have := (prop_probe_iff (@Etale) y).mp he
  refine ⟨_, (Scheme.Hom.isOpenMap (Y.ofPt y).scheme.left).isOpen_range,
    (range_app_ac _ _).mp ⟨⟨a, h⟩, rfl⟩, ?_⟩
  intro t ht
  obtain ⟨⟨b, hb⟩, rfl⟩ := (range_app_ac _ _).mpr ht
  exact slice_div L y m dy b hb

variable [LocallyOfFiniteType Y.scheme.hom]

lemma near_zero (hf : X.FiniteP) (m : ℕ) (hm : IsUnit (m : k))
    (L : (X.prod Y).Pics) (s : Y.pt (.id k)) (hs : X.sliceCls s L = 0) :
    ∃ U : Set Y.scheme.left, IsOpen U ∧ Y.support s ∈ U ∧
      ∀ t : Y.pt (.id k), Y.support t ∈ U → ∃ N, m • N = X.sliceCls t L := by
  obtain ⟨c, hc⟩ := Y.exists_affChart_contains s
  obtain ⟨i, hi, rfl⟩ := c.exists_lift hc
  have : IsNoetherianRing c.S := by
    let := c.a.toAlgebra
    have : Algebra.FiniteType k c.S := c.finiteType
    exact Algebra.FiniteType.isNoetherianRing k c.S
  obtain ⟨T, _, a, b, rfl, ha, M, hM, -⟩ := loom.root (hf.bc c.a) i m hm
    (X.sliceCls c.pt L) 0 (by rw [smul_zero, (slice_zero L c.pt i hi).mpr hs])
  let y : Y.pt (a.comp c.a) := Y.map a rfl c.pt
  have he : Etale (Y.probe y) := by
    unfold y
    rw [probe_map]; infer_instance
  have es : Y.map b hi y = Y.map (b.comp a) hi c.pt := Y.map_map a rfl b hi _
  rw [← es]
  exact near_etale m L y he ⟨M, hM.trans (bc_sliceCls L c.pt a)⟩ b hi

variable [PreconnectedSpace Y.scheme.left]

lemma relative_to_zero (hf : X.FiniteP) (m : ℕ) (hm : IsUnit (m : k))
    (L : (X.prod Y).Pics) (s t : Y.pt (.id k)) (hs : X.sliceCls s L = 0) :
    ∃ N, m • N = X.sliceCls t L := by
  have := LocallyOfFiniteType.jacobsonSpace Y.scheme.hom
  refine near_global (s := Y.support) ?_ (P := fun t => ∃ N, m • N = X.sliceCls t L)
    ?_ (i := s) ⟨0, by rw [hs, smul_zero]⟩ t
  · rw [range_support]; exact preconnected_closedPoints _
  · intro x
    obtain ⟨U, h, hx, he⟩ := near_zero hf m hm
      (L - (X.prodFst Y).pullCls (X.sliceCls x L)) x (by rw [slice_pt_shift, sub_self])
    refine ⟨U, h, hx, ?_⟩
    intro y hy
    obtain ⟨M, hM⟩ := he y hy
    rw [slice_pt_shift] at hM
    exact ⟨fun ⟨A, hA⟩ => ⟨M + A, by rw [smul_add, hM, hA, sub_add_cancel]⟩,
      fun ⟨B, hB⟩ => ⟨B - M, by rw [smul_sub, hB, hM, sub_sub_cancel]⟩⟩

end SliceRigidity

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Sch k}
  [LocallyOfFiniteType Y.scheme.hom] [PreconnectedSpace Y.scheme.left]

open SliceRigidity in
lemma FiniteP.rigid_right (hf : X.FiniteP) (m : ℕ) (hm : IsUnit (m : k))
    (L : (X.prod Y).Pics) (s t : Y.pt (.id k)) :
    ∃ N, m • N = ((Const.of s).right X).pullCls L - ((Const.of t).right X).pullCls L := by
  obtain ⟨N, hN⟩ := relative_to_zero hf m hm
    (L - (X.prodFst Y).pullCls (X.sliceCls t L)) t s (by rw [slice_pt_shift, sub_self])
  rw [slice_pt_shift, slice_pt, slice_pt] at hN
  exact ⟨N, hN⟩

lemma FiniteP.rigid_left (hf : X.FiniteP) (m : ℕ) (hm : IsUnit (m : k))
    (L : (Y.prod X).Pics) (s t : Y.pt (.id k)) :
    ∃ N, m • N = ((Const.of s).left X).pullCls L - ((Const.of t).left X).pullCls L := by
  let u := prodLift (X.prodSnd Y) (X.prodFst Y)
  obtain ⟨N, hN⟩ := hf.rigid_right m hm (u.pullCls L) s t
  rw [pullCls_pullCls, pullCls_pullCls] at hN
  exact ⟨N, hN⟩

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
