module

public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen
public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineEmbed

/-!
# Étale coordinates on affine varieties give formal charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {R ι : Type} [CommRing R] [Finite ι]

lemma formalChart_affCoord {A : SchFT R} [IsAffine A.X] (f : A ⟶ SFT.affSpace ι (Sp R))
    [h : Etale f.hom] : (Sp.adj A.π).FormalChart f.affCoord := by
  have k := (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp h
  change (evalΓ A f.affCoord).FormallyEtale
  rw [evalΓ_comp]
  exact RingHom.FormallyEtale.comp (.of_bijective evalΓ_affSpace_bijective) k.formallyEtale

variable {X : Type} [Var X] {z : X → ι → ℂ}

lemma Morph.formalChart [IsAffine (model X).X] (hz : Morph z) (h : ∀ x, EtaleCoord z x) :
    (Sp.adj (model X).π).FormalChart hz.coords := by
  have := hz.etale_iff.mpr h
  have : Etale (hz.arrow ≫ piAffine ι).hom := by rw [SFT.comp_hom]; infer_instance
  rw [← hz.comp_piAffine_affCoord]
  exact formalChart_affCoord _

lemma QMorph.formalChart [QForm X] [IsAffine (qmodel X).X] (hz : QMorph z)
    (h : ∀ x, EtaleCoord z x) :
    (Sp.adj (qmodel X).π).FormalChart hz.coords := by
  have := hz.etale_iff.mpr h
  have : Etale (hz.arrow ≫ qpiAffine ι).hom := by rw [SFT.comp_hom]; infer_instance
  rw [← hz.comp_qpiAffine_affCoord]
  exact formalChart_affCoord _

end OAI.AlgebraicGeometry.ZilberPink.AG
