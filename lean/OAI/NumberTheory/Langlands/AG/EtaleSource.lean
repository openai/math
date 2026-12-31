module

public import OAI.NumberTheory.Langlands.AG.MorphismsAPI

import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-!
# Étale descent on the source

Reduction to an affine situation with a single faithfully flat étale cover.
The subtle part, finite presentation, follows by modeling the étale cover over
a scheme of finite presentation over ℤ. Then over this larger base times the
target we descend finite presentation in a cartesian square.
-/

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k]

section geo

variable {U X Y E D : Space k} [IsScheme X] [IsScheme Y] [IsScheme D]
variable {g : U ⟶ X} {a : X ⟶ D} {b : U ⟶ E} {h : E ⟶ D} {f : X ⟶ Y}

private lemma geo_surj (sq : IsPullback g b a h) (hh : Etale h)
    (hs : Surjective (ptMap h)) (hd : LocallyFinitePresentation (toPt D))
    (hf : LocallyFinitePresentation (g ≫ f)) :
    LocallyFinitePresentation f := by
  let t := prod.lift a f
  let r := pb.isPullback (prod.fst (Y := Y)) h
  change IsPullback g b (t ≫ prod.fst) h at sq
  let s := sq.of_bot' r
  have hu := hd.base (prod.isPullback D Y)
  suffices ht : LocallyFinitePresentation t from ht.comp hu
  have hj : FpqcJoint (fun _ : Unit => h) :=
    .of_flat_lfp (fun _ => hh.smooth.flat) (fun _ => hh.smooth.locallyFinitePresentation)
      (fun p => ⟨(), hs p⟩)
  apply Locally.of_fpqcJoint (representable _) (hj.base fun _ => r.flip)
  intro _
  refine BaseStable.factor LocallyFinitePresentation s ?_
    (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  apply LocallyFinitePresentation.of_comp _
    ((hh.smooth.locallyFinitePresentation.base r.flip).comp hu).locallyFiniteType
  rw [← Category.assoc, ← s.w]
  exact hf


private lemma geo (sq : IsPullback g b a h) (hh : Etale h)
    (hs : Surjective (ptMap g)) (hd : LocallyFinitePresentation (toPt D))
    (hf : LocallyFinitePresentation (g ≫ f)) :
    LocallyFinitePresentation f := by
  let i := (D.onSet (Set.range (ptMap h))).ι
  have hi : OpenImm i := openImm_onSet
    (hh.smooth.flat.isOpenMap hh.smooth.locallyFinitePresentation).isOpen_range
  have ri : Set.range (ptMap i) = Set.range (ptMap h) := range_ptMap_onSet _
  obtain ⟨a', rfl⟩ := hi.exists_lift a (by
    rw [ri]
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := hs x
    exact ⟨_, (sq.pt_comm u).symm⟩)
  have := hi.scheme
  let r := pb.isPullback i h
  refine geo_surj (sq.of_bot' r) (hh.base r.flip) ?_
    ((hi.locally _).comp hd) hf
  intro v
  change v ∈ Set.range _
  rw [r.range_ptMap]
  change ptMap i v ∈ Set.range (ptMap h)
  exact (Set.ext_iff.mp ri _).mp ⟨v, rfl⟩

end geo


private lemma surj_spec {A B : CommAlgCat.{0} k} (φ : A ⟶ B) :
    Surjective (ptMap (Spec.map φ)) ↔ Surjective (primeMap φ) := by
  constructor
  · intro h p
    obtain ⟨x, hx⟩ := h ((ptSpec _).symm p)
    exact ⟨ptSpec _ x, by rw [← ptSpec_ptMap, hx, Homeomorph.apply_symm_apply]⟩
  · intro h x
    obtain ⟨p, hp⟩ := h (ptSpec _ x)
    exact ⟨(ptSpec _).symm p, by rw [ptMap_ptSpec_symm, hp, Homeomorph.symm_apply_apply]⟩

section alg

open TensorProduct

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

private noncomputable abbrev zmap (f : A →+* B) :
    CommAlgCat.of ℤ A ⟶ CommAlgCat.of ℤ B := CommAlgCat.ofHom f.toIntAlgHom

private lemma fp_aux [Algebra B C] (hs : Surjective (PrimeSpectrum.comap (algebraMap B C)))
    (f : A →+* B) (hf : ((algebraMap B C).comp f).FinitePresentation)
    (D E : Type) [CommRing D] [CommRing E] [Algebra D B] [Algebra D E]
    (hd : Algebra.FiniteType ℤ D) (hh : Algebra.Etale D E)
    (e : C ≃ₐ[B] B ⊗[D] E) :
    f.FinitePresentation := by
  let b : E →+* C :=
    e.symm.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have sq : IsPushout (zmap (algebraMap D B)) (zmap (algebraMap D E))
      (zmap (algebraMap B C)) (zmap b) := by
    apply isPushout_cr.mpr
    refine (CommRingCat.isPushout_tensorProduct D B E).of_iso (.refl _) (.refl _) (.refl _)
      e.symm.toRingEquiv.toCommRingCatIso rfl rfl ?_ rfl
    exact ConcreteCategory.hom_ext _ _ (e.symm.commutes)
  suffices h : LocallyFinitePresentation (Spec.map (zmap f)) from h.spec
  apply geo sq.spec (locally_spec.mpr (show (algebraMap D E).Etale from
    RingHom.etale_algebraMap.mpr hh)) ((surj_spec _).mpr hs)
  · have h : LocallyFinitePresentation (Spec.map (fromBase (CommAlgCat.of ℤ D))) :=
      locally_spec.mpr (show (algebraMap ℤ D).FinitePresentation from
        RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp hd))
    exact h.comp ((OpenImm.of_isIso (ptIso ℤ).inv).locally _)
  · exact (locally_spec (φ := zmap ((algebraMap B C).comp f))).mpr hf

private lemma ring_aux (f : A →+* B) (g : B →+* C)
    (hs : Surjective (PrimeSpectrum.comap g)) (hg : g.Etale)
    (hf : (g.comp f).Etale) : f.Etale := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Etale B C := hg
  have : Algebra.Etale A C := hf
  have : Module.FaithfullyFlat B C := .of_comap_surjective hs
  rw [RingHom.Etale.iff_flat_and_formallyUnramified] at hf ⊢
  refine ⟨?_, ?_, ?_⟩
  · change Module.Flat A B
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ φ hφ
    apply (Module.FaithfullyFlat.lTensor_injective_iff_injective B C (φ.baseChange B)).mp
    change Injective ((φ.baseChange B).baseChange C)
    have h : Injective (φ.baseChange C) := Module.Flat.lTensor_preserves_injective_linearMap φ hφ
    rw [LinearMap.baseChange_baseChange]
    simpa using h
  · constructor
    have : Subsingleton (C ⊗[B] Ω[B⁄A]) :=
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B C).subsingleton
    exact Module.FaithfullyFlat.lTensor_reflects_triviality B C _
  · obtain ⟨D, E, _, _, hd, hh, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ B C
    exact fp_aux hs f hf.2.2 D E ((Subalgebra.fg_iff_finiteType _).mp hd) hh e

end alg

variable {W X Y Z : Space k} {A B : CommAlgCat.{0} k}

private def Good (f : X ⟶ Y) : Prop :=
  ∀ x : X.Pt, ∃ (U : Space k) (g : U ⟶ X),
    Etale g ∧ x ∈ Set.range (ptMap g) ∧ Etale (g ≫ f)

private lemma Good.base {f : X ⟶ Y} (hf : Good f)
    {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (sq : IsPullback a b f g) : Good b := by
  intro x
  obtain ⟨U, i, hi, hx, e⟩ := hf (ptMap a x)
  let s := pb.isPullback i a
  exact ⟨_, _, hi.base s, by rw [s.flip.range_ptMap]; exact hx, e.base (s.paste_vert sq)⟩

private lemma Good.open {f : X ⟶ Y} (hf : Good f) {a : W ⟶ X}
    (ha : OpenImm a) : Good (a ≫ f) := by
  intro x
  obtain ⟨U, i, hi, hx, e⟩ := hf (ptMap a x)
  let s := pb.isPullback i a
  refine ⟨_, _, hi.base s, by rw [s.flip.range_ptMap]; exact hx, ?_⟩
  rw [← s.w_assoc]
  exact (ha.etale.base s.flip).comp e

private lemma Good.affine [IsScheme X] {f : X ⟶ Y} (hf : Good f) (x : X.Pt) :
    ∃ (C : _) (g : Spec C ⟶ X),
      Etale g ∧ x ∈ Set.range (ptMap g) ∧ Etale (g ≫ f) := by
  obtain ⟨U, i, hi, ⟨u, rfl⟩, e⟩ := hf x
  have := hi.representable.scheme
  obtain ⟨C, y, hy, h⟩ := IsScheme.exists_chart u
  rw [← range_ptMap_ofPoint] at h
  obtain ⟨p, rfl⟩ := h
  exact ⟨_, _, hy.etale.comp hi, ⟨p, ptMap_comp ..⟩,
    by rw [Category.assoc]; exact hy.etale.comp e⟩

private lemma Good.spec {f : Spec B ⟶ Spec A} (hf : Good f) : Etale f := by
  apply Locally.of_local (representable _)
  intro x
  obtain ⟨C, g, hg, hx, e⟩ := hf.affine x
  obtain ⟨D, y, hy, hyx, hs⟩ := IsScheme.exists_chart_subset
    (hg.smooth.flat.isOpenMap hg.smooth.locallyFinitePresentation).isOpen_range hx
  rw [← range_ptMap_ofPoint] at hyx hs
  refine ⟨_, _, hy, hyx, ?_⟩
  obtain ⟨E, ψ, i, sq⟩ :=
    ((IsAffine.spec _).affine (.spec _) g).exists_sq (ofPoint y)
  have t : Etale (Spec.map ψ ≫ ofPoint y ≫ f) := by
    rw [← sq.w_assoc]
    exact (hy.etale.base sq.flip).comp e
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (ofPoint y ≫ f)
  rw [← hφ] at t ⊢
  have ts : Surjective (primeMap ψ) := by
    apply (surj_spec _).mp
    intro v
    change v ∈ Set.range _
    rw [sq.flip.range_ptMap]
    exact hs ⟨_, rfl⟩
  exact locally_spec.mpr (ring_aux φ.hom.toRingHom ψ.hom.toRingHom ts
    (hg.base sq).spec (Locally.spec (φ := φ ≫ ψ) t))

public theorem etaleSourceAPI : EtaleSourceAPI k where
  local_of hr h := by
    refine ⟨hr, ?_⟩
    intro A Z a b g sq B x hx
    have t := ((Good.base h sq).open hx).spec
    rw [ofPoint_comp] at t
    exact Locally.spec (φ := b.app x) t

end OAI.NumberTheory.Langlands.AG
