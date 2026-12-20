module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Killed
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair


open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {A B C : AGp S}
private lemma desc_group (f : A ⟶ B) [Surjective f.alg.hom] [Flat f.alg.hom]
    (g : A ⟶ C) {h : B.alg.X ⟶ C.alg.X}
    (he : f.alg.hom ≫ h = g.alg.hom) :
    ∃ u, f ≫ u = g := by
  let d : B.alg ⟶ C.alg := ⟨h, by
    rw [← cancel_epi f.alg.hom, ← Category.assoc, he, g.alg.over, f.alg.over]⟩
  have hd : f.alg ≫ d = g.alg := SFT.Hom.ext he
  have ha : IsAdditive B C d := by
    have : MorphismProperty.IsStableUnderComposition @Surjective.{0} :=
      ⟨fun _ _ hf hg => ⟨hg.surj.comp hf.surj⟩⟩
    have : Surjective (SFT.prodMap f.alg f.alg).hom :=
      SFT.prodMap_property @Surjective _ _ ‹_› ‹_›
    have : Flat (SFT.prodMap f.alg f.alg).hom :=
      SFT.prodMap_property @Flat _ _ ‹_› ‹_›
    rw [isAdditive_iff]
    apply SFT.Hom.ext
    rw [← cancel_epi (SFT.prodMap f.alg f.alg).hom, ← SFT.comp_hom, ← SFT.comp_hom,
      ← comm_alg_addHom_assoc, ← Category.assoc (SFT.prodMap _ _),
      ← SFT.prodMap_comp, hd, comm_alg_addHom]
  refine ⟨ofAlg _ _ d ha, alg_injective ?_⟩
  exact (comp_alg ..).trans ((congrArg (fun u => f.alg ≫ u) (ofAlg_alg d ha)).trans hd)

public lemma Hom.factor_quot (f : A ⟶ B) [Surjective f.alg.hom] [Flat f.alg.hom]
    (g : A ⟶ C) (h : kernel.ι f ≫ g = 0) : ∃ u, f ≫ u = g := by
  have sq := IsPullback.of_hasPullback f f
  have w : pullback.fst f f ≫ g = pullback.snd f f ≫ g := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp]
    rw [← kernel.lift_ι f (_ - _) (by rw [Preadditive.sub_comp, sq.w, sub_self]),
      Category.assoc, h, comp_zero]
  obtain ⟨_, he⟩ := IsRegularEpi.exists_of_isKernelPair f.alg.hom
    (SFT.isPullback_hom (isPullback_alg sq)) g.alg.hom (by
      rw [← SFT.comp_hom, ← SFT.comp_hom, ← comp_alg, ← comp_alg, w])
  exact desc_group f g he

public lemma Hom.epi_of_epi (f : A ⟶ B) [Epi f.alg.hom] : Epi f :=
  ⟨fun _ _ h => alg_injective (SFT.Hom.ext ((cancel_epi f.alg.hom).mp
    (by simpa only [comp_alg, SFT.comp_hom] using congrArg (fun g => g.alg.hom) h)))⟩

public lemma Hom.epi_of_fpqc (f : A ⟶ B) [Surjective f.alg.hom] [Flat f.alg.hom] :
    Epi f := f.epi_of_epi

public lemma Isogeny.quasiInv {k : Type} [Field k] {G H : AGp (Sp k)} {f : G ⟶ H}
    (hf : Isogeny f) :
    ∃ (n : ℕ) (g : H ⟶ G), n ≠ 0 ∧ f ≫ g = n • 𝟙 G ∧ g ≫ f = n • 𝟙 H := by
  have := hf.finite_kernel
  obtain ⟨n, hn, eq⟩ := (kernel f).killed
  obtain ⟨_,_,_⟩ := hf
  obtain ⟨g,hg⟩ := f.factor_quot (n • 𝟙 G) (by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp (kernel.ι f),
      ← Preadditive.nsmul_comp, eq, zero_comp])
  refine ⟨n, g, hn, hg, ?_⟩
  have := f.epi_of_fpqc
  rw [← cancel_epi f, ← Category.assoc, hg, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end OAI.NumberTheory.Transcendence.AGp
