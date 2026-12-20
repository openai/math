module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coast

/-!
# Cutting down to an affine coast
-/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast

open Shore

variable {k : Type} [Field k] {U : Scheme.{0}} (C : Coast k U)


lemma cut_of_open (W : C.P.Opens) (hw : IsAffineOpen W)
    (hedge : ∀ v, C.edge v default ∈ W) :
    ∃ K : C.Cut, Set.range K.u = C.j ⁻¹' (W : Set C.P) := by
  have : IsAffine W := hw
  have hr (v) : Set.range (C.disk v) ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨x,rfl⟩
    refine ((IsLocalRing.specializes_closedPoint x).map (C.disk v).continuous).mem_open
      W.isOpen ?_
    have h := hedge v
    rw [edge, Scheme.Hom.comp_apply, inc_center] at h
    exact h
  let d (v) := IsOpenImmersion.lift W.ι (C.disk v) (hr v)
  have hd (v) : d v ≫ W.ι = C.disk v := IsOpenImmersion.lift_fac ..
  let e (v) := inc k ≫ d v
  have he (v) : e v ≫ W.ι = C.edge v := by rw [edge, ← hd, ← Category.assoc]
  have he' (v) : W.ι (e v default) = C.edge v default := by
    rw [← Scheme.Hom.comp_apply, he]

  let t (v) := pullback.lift (C.tip v) (puncture k ≫ d v)
    (show _ ≫ C.j = _ ≫ W.ι by rw [C.sq, Category.assoc, hd])
  have : Nonempty (W : Scheme) := ⟨e false default⟩
  have := W.ι.isOpenEmbedding.irreducibleSpace
  have := C.dim


  let A : Coast k (pullback C.j W.ι) :=
    { P := W
      π := W.ι ≫ C.π
      j := pullback.snd _ _
      disk := d
      tip := t
      sq v := pullback.lift_snd ..
      secn v := by
        change e v ≫ _ = _
        rw [← Category.assoc, he]
        exact C.secn _
      ends := fun v w h => C.ends (by
        change C.edge v default = C.edge w default
        rw [← he', ← he']
        exact congrArg W.ι h)
      cmp := by
        rw [Scheme.Pullback.range_snd, ← Set.preimage_compl, C.cmp]
        ext y
        exact ⟨fun ⟨v,h⟩ =>
          ⟨v,W.ι.isOpenEmbedding.injective ((he' v).trans h)⟩,
          by rintro ⟨v,rfl⟩; exact ⟨v,(he' v).symm⟩⟩
      chart v := by
        obtain ⟨Y,f,g,i,h⟩ := C.chart v
        exact ⟨Y,W.ι ≫ f,g,i,by rw [← Category.assoc, hd, h]⟩
      dim := smoothOfRelativeDimension_comp 0 1 _ _
      affU := isAffine_of_isAffineHom (pullback.snd C.j W.ι) }
  let K : C.Cut :=
    { U' := _
      small := A
      aff := ‹IsAffine W›
      u := pullback.fst _ _
      sq _ := pullback.lift_fst .. }
  exact ⟨K,(Scheme.Pullback.range_fst ..).trans (by rw [W.range_ι])⟩


variable {C} {σ : k →+* k}

lemma Motion.cut (m : C.Motion σ) (W : C.P.Opens)
    (hw : IsAffineOpen W) (hedge : ∀ v, C.edge v default ∈ W)
    (stable : W ≤ m.total ⁻¹ᵁ W) :
    ∃ (K : C.Cut) (s : K.U' ⟶ K.U'), s ≫ K.u = K.u ≫ m.main := by
  obtain ⟨K, hK⟩ := cut_of_open C W hw hedge
  have h : Set.range (K.u ≫ m.main) ⊆ Set.range K.u := by
    rw [hK]
    rintro _ ⟨x,rfl⟩
    change C.j _ ∈ (W : Set C.P)
    rw [← Scheme.Hom.comp_apply, Category.assoc, ← m.sq]
    exact stable (hK.le (Set.mem_range_self x))
  exact ⟨K, _, IsOpenImmersion.lift_fac _ _ h⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast
