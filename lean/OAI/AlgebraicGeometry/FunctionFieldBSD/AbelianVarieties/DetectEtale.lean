module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Detect
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Sep

variable {S X Y : Scheme.{0}} {π : X ⟶ S} {σ : Y ⟶ S} {w : X ⟶ Y}

lemma of_image [Etale w] {K : Type} [Field K] (u : S.pt K)
    (h : ∀ z : (pullback w w : Scheme), π (pullback.fst w w z) = u.support →
      z ∈ Set.range (pullback.diagonal w)) : Sep π w u.hom := by
  intro B _ _ v x y hx hxy
  obtain ⟨i,hi,hj⟩ := pullback.exists_lift w w x.hom y.hom (congrArg Scheme.pt.hom hxy)
  have r : Set.range i ⊆ Set.range (pullback.diagonal w) := by
    rintro _ ⟨p,rfl⟩
    apply h
    rw [← Scheme.Hom.comp_apply i,hi,← Scheme.Hom.comp_apply,show x.hom ≫ π = v.hom ≫ u.hom
      from congrArg Scheme.pt.hom hx]
    exact congrArg u.hom (Subsingleton.elim ..)
  apply Scheme.pt.ext
  rw [← hi,← hj,← IsOpenImmersion.lift_fac _ _ r]
  rw [Category.assoc,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd]

lemma image_of {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (z : (pullback w w).pt B)
    (h : Sep π w ((pullback.fst w w ≫ π).pt z).hom) :
    z.support ∈ Set.range (pullback.diagonal w) := by
  have he := h (show (Sp B).pt B from ⟨𝟙 _⟩) ((pullback.fst w w).pt z)
    ((pullback.snd w w).pt z) (Scheme.pt.ext (Category.id_comp _).symm)
    (congrArg (fun f => Scheme.Hom.pt f z) pullback.condition)
  have e : (pullback.diagonal w).pt ((pullback.fst w w).pt z) = z := by
    apply Scheme.pt.ext
    change (z.hom ≫ _) ≫ _ = _
    apply pullback.hom_ext
    · simp
    · simp; exact congrArg Scheme.pt.hom he
  exact ⟨_,congrArg Scheme.pt.support e⟩

public lemma exists_clopen [IsAffine S] [IsFinite π] [IsFinite σ] [Etale π]
    [FormallyUnramified σ] (e : w ≫ σ = π) :
    ∃ U : Set S, IsClopen U ∧ ∀ {K : Type} [Field K] (u : S.pt K),
      Sep π w u.hom ↔ u.support ∈ U := by
  obtain ⟨U,op,h⟩ := exists_open e
  refine ⟨U,⟨ ?_,op⟩,h⟩
  subst π
  have := Etale.of_comp w σ
  have := IsFinite.of_comp w σ
  let d := pullback.fst w w ≫ w ≫ σ
  have : Uᶜ = d '' (Set.range (pullback.diagonal w))ᶜ := by
    ext s
    constructor
    · intro ns
      by_contra ne
      apply ns
      have es : (S.ptRes s).support = s := by simp
      rw [← es, ← h]
      apply of_image
      intro z hz
      by_contra nz
      exact ne ⟨z,nz,hz.trans (es)⟩
    · rintro ⟨z,nz,rfl⟩ hy
      have hz : (d.pt ((pullback w w).ptRes z)).support ∈ U := by simpa
      exact nz (by simpa using image_of _ ((h _).mpr hz))
  rw [← isOpen_compl_iff, this]
  exact d.isOpenMap _ (Scheme.Hom.isClosedEmbedding _).isClosed_range.isOpen_compl

end OAI.NumberTheory.Transcendence.AGp.Sep
