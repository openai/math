module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.MatrixTensor

/-!
# Horizontal frames after fpqc cover

Application of `OAI.NumberTheory.Transcendence.FF.matrix_section`. Since invertibility locus
of a horizontal matrix is saturated, descends to an open in the base.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence FF Matrix
open scoped TensorProduct

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {i : Type} [Fintype i] [DecidableEq i]

section

variable [IsAffine X] [IsAffine Y]
variable (G : Matrix i i Γ(pullback f f, ⊤))
  (cocycle : ∀ {Z : Scheme.{0}} (a b c : Z ⟶ Y)
    (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f),
    G.map (pullback.lift a b h).appTop * G.map (pullback.lift b c k).appTop =
      G.map (pullback.lift a c (h.trans k)).appTop)

private lemma realizes {T : CommRingCat} (a : Γ(X, ⊤) ⟶ T) :
    ∃ u : Spec T ⟶ X, u.appTop ≫ (Scheme.ΓSpecIso T).hom = a := by
  refine ⟨Spec.map a ≫ inv X.toSpecΓ, ?_⟩
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rw [← Scheme.toSpecΓ_appTop, ← Category.assoc, ← Scheme.Hom.comp_appTop,
    IsIso.hom_inv_id, Scheme.Hom.id_appTop, Category.id_comp]

omit [Fintype i] [DecidableEq i] in
private lemma map_comp {A B C : CommRingCat} (M : Matrix i i A) (f : A ⟶ B) (g : B ⟶ C) :
    M.map (f ≫ g) = (M.map f).map g := rfl

include cocycle

omit [DecidableEq i] in
private lemma ring_cocycle {T : CommRingCat} (a b c : Γ(pullback f f, ⊤) ⟶ T)
    (hab : (pullback.snd f f).appTop ≫ a = (pullback.fst f f).appTop ≫ b)
    (hac : (pullback.fst f f).appTop ≫ a = (pullback.fst f f).appTop ≫ c)
    (hbc : (pullback.snd f f).appTop ≫ b = (pullback.snd f f).appTop ≫ c) :
    G.map a * G.map b = G.map c := by
  obtain ⟨u,rfl⟩ := realizes a
  obtain ⟨v,rfl⟩ := realizes b
  obtain ⟨w,rfl⟩ := realizes c
  simp only [← Category.assoc, ← Scheme.Hom.comp_appTop, cancel_mono] at hab hac hbc
  have ab := ext_of_isAffine hab
  have ac := ext_of_isAffine hac
  have bc := ext_of_isAffine hbc
  rw [map_comp, map_comp, map_comp, ← Matrix.map_mul]
  congr 1
  have h : (u ≫ pullback.fst f f) ≫ f = (u ≫ pullback.snd f f) ≫ f := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have k : (u ≫ pullback.snd f f) ≫ f = (v ≫ pullback.snd f f) ≫ f := by
    rw [ab, Category.assoc, Category.assoc, pullback.condition]
  have e1 : pullback.lift _ _ h = u := pullback.hom_ext (pullback.lift_fst ..) (pullback.lift_snd ..)
  have e2 : pullback.lift _ _ k = v := pullback.hom_ext ((pullback.lift_fst ..).trans ab) (pullback.lift_snd ..)
  have e3 : pullback.lift _ _ (h.trans k) = w :=
    pullback.hom_ext ((pullback.lift_fst ..).trans ac) ((pullback.lift_snd ..).trans bc)
  simpa only [e1,e2,e3] using cocycle _ _ _ h k

private lemma section_at [Flat f] (unit : IsUnit G)
    {I : Ideal Γ(Y, ⊤)} (hi : I ≠ ⊤) :
    ∃ M : Matrix i i Γ(Y, ⊤), M.det ∉ I ∧
      M.map (pullback.fst f f).appTop = G * M.map (pullback.snd f f).appTop := by
  let R := Γ(X, ⊤)
  let B := Γ(Y, ⊤)
  let : Algebra R B := f.appTop.hom.toAlgebra
  have : Module.Flat R B := f.flat_appTop
  let P := CommRingCat.of (B ⊗[R] B)
  let T := CommRingCat.of ((B ⊗[R] B) ⊗[R] B)
  let L : B ⟶ P := CommRingCat.ofHom l.toRingHom
  let D : B ⟶ P := CommRingCat.ofHom r.toRingHom
  let i12 : P ⟶ T := CommRingCat.ofHom p12.toRingHom
  let i13 : P ⟶ T := CommRingCat.ofHom p13.toRingHom
  let i23 : P ⟶ T := CommRingCat.ofHom p23.toRingHom
  have s := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback f f)
  have t : IsPushout f.appTop f.appTop L D := CommRingCat.isPushout_tensorProduct R B B
  let e := (IsPushout.isoIsPushout _ _ s t).hom
  have l : (pullback.fst f f).appTop ≫ e = L := IsPushout.inl_isoIsPushout_hom ..
  have r : (pullback.snd f f).appTop ≫ e = D := IsPushout.inr_isoIsPushout_hom ..
  have c := ring_cocycle f G cocycle (e ≫ i12) (e ≫ i23) (e ≫ i13)
    (by rw [← Category.assoc, r, ← Category.assoc, l]; ext; exact p12_r _)
    (by rw [← Category.assoc, l, ← Category.assoc, l]; ext; exact p12_l _)
    (by rw [← Category.assoc, r, ← Category.assoc, r]; ext; exact (p13_r _).symm)
  obtain ⟨M,hm,h⟩ := matrix_section (R := R) (B := B) (G.map e) (unit.map e.hom.mapMatrix) c hi
  refine ⟨M,hm,Matrix.map_injective (ConcreteCategory.bijective_of_isIso e).injective ?_⟩
  beta_reduce
  rw [Matrix.map_mul, ← map_comp, l, ← map_comp, r]
  exact h

end

private lemma descends_open [Flat f] [Surjective f] [QuasiCompact f] (V : Y.Opens)
    (h : pullback.fst f f ⁻¹ᵁ V = pullback.snd f f ⁻¹ᵁ V) :
    ∃ U : X.Opens, f ⁻¹ᵁ U = V := by
  have he : f ⁻¹' (f '' V) = V := by
    apply Set.Subset.antisymm _ (Set.subset_preimage_image ..)
    rintro y ⟨z,hz,e⟩
    obtain ⟨w,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback z y e
    show w ∈ pullback.snd f f ⁻¹ᵁ V
    rw [← h]; exact hz
  refine ⟨⟨f '' V, (Flat.isQuotientMap_of_surjective f).isOpen_preimage.mp ?_⟩, SetLike.coe_injective he⟩
  rw [he]
  exact V.isOpen

public theorem fpqc_matrix [IsAffine X] [IsAffine Y] [Flat f] [Surjective f]
    (G : Matrix i i Γ(pullback f f, ⊤)) (unit : IsUnit G)
    (cocycle : ∀ {Z : Scheme.{0}} (a b c : Z ⟶ Y)
      (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f),
      G.map (pullback.lift a b h).appTop * G.map (pullback.lift b c k).appTop =
        G.map (pullback.lift a c (h.trans k)).appTop)
    (x : X) :
    ∃ M : Matrix i i Γ(Y, ⊤), ∃ U : X.Opens, x ∈ U ∧ f ⁻¹ᵁ U = Y.basicOpen M.det ∧
      M.map (pullback.fst f f).appTop = G * M.map (pullback.snd f f).appTop := by
  obtain ⟨y,rfl⟩ := f.surjective x
  let I : PrimeSpectrum Γ(Y, ⊤) := Y.toSpecΓ y
  obtain ⟨M,hm,e⟩ := section_at f G cocycle unit I.isPrime.ne_top
  have hu : IsUnit G.det := unit.map detMonoidHom
  obtain ⟨U,h⟩ := descends_open f (Y.basicOpen M.det) (by
    rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top,
      RingHom.map_det, RingHom.map_det,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e, det_mul, Scheme.basicOpen_mul,
      Scheme.basicOpen_of_isUnit _ hu, top_inf_eq])
  refine ⟨M,U,?_,h,e⟩
  show y ∈ f ⁻¹ᵁ U
  rw [h, ← Y.toSpecΓ_preimage_basicOpen]
  exact hm

end OAI.AlgebraicGeometry.FunctionFieldBSD
