module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.MapDescent
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Construction
import OAI.NumberTheory.Transcendence.Geo.Limit.Local
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective

/-!
# Displaying an affine model by a hut
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

open CategoryTheory _root_.AlgebraicGeometry Filter Fieldlet
variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]
variable {k l m : Fieldlet}
variable (M : Model (qmodel X) k) (N : Model (qmodel Y) l)

abbrev AffineChart.sch {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (A : AffineChart E) := SFT.aff E A.A

structure Display where
  U : AffineChart k.E
  iso : U.sch ≅ M.V

namespace Display
variable {M} (D : Display M)

abbrev cart : SFT.Cart k.top (qmodel D.U.Pt) D.U.sch :=
  hallQCart D.U.H

def map : D.U.Pt → X := qonPts (D.cart.liftMap M.cart D.iso.hom)

lemma qmorph : QMorph D.map := qmorph_qonPts _

lemma openImm : OpenImm D.map :=
  morphWith_qonPts _ inferInstance

lemma spot (x) : M.spot (D.map x) = D.iso.hom.hom.pt x.pt := by
  rw [Model.spot_def,map,← pt_qpoints,SFT.pt_val,← Scheme.pt.pt_comp,
    SFT.Cart.liftMap_hom,Scheme.pt.pt_comp]
  rw [← hall_qpoints D.U.H x]

end Display

lemma Model.ev_affine [IsAffine (qmodel X).X] :
    ∀ᶠ l in atTop, ∀ h : k ≤ l, IsAffine (M.raise h).V.X := by
  let B : Model (SFT.base (Sp qbar)) k := ⟨_,SFT.Cart.base _⟩
  let f : qmodel X ⟶ SFT.base (Sp qbar) := ⟨(qmodel X).π,Category.comp_id _⟩
  filter_upwards [M.descend B f @IsAffineHom inferInstance] with b hb h
  obtain ⟨v,-,ha⟩ := hb h h
  have : IsIso (B.raise h).V.π :=
    (B.V.cart (Fieldlet.forget h)).pb.isIso_snd_of_isIso
      (inferInstanceAs (IsIso (𝟙 _)))
  exact isAffine_of_isAffineHom (v.hom ≫ (B.raise h).V.π)

open MorphismProperty
lemma Model.display [Smooth (model X).π] [ConnectedSpace X] [IsAffine M.V.X] :
    Nonempty (Display M) := by
  have := smooth_qmodel X
  have : Smooth M.V.π := of_isPullback_of_descendsAlong (P := @Smooth)
    M.cart.pb.flip (fpqc_field _) inferInstance
  obtain ⟨A,_,_,_,⟨i⟩⟩ := M.V.exists_aff
  have hs : Smooth (SFT.aff k.E A).π := by
    rw [← i.inv.over]
    infer_instance
  have : Algebra.Smooth k.E A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)

  have : ConnectedSpace (M.V.pt k.pin) :=
    ((qpoints X).trans M.arEquiv).surjective.connectedSpace
      (continuous_induced_rng.mpr M.spot.continuous)
  have := i.hom.pt_bijective.surjective.connectedSpace (i.hom.continuous_pt k.pin)
  let a : Sol (algebraMap k.E ℂ) A ≃ₜ (SFT.aff k.E A).pt k.pin := Sol.ptHomeo ..
  have hc := a.symm.surjective.connectedSpace a.symm.continuous

  exact ⟨⟨house A hc,i.symm⟩⟩

lemma Model.ev_display [Smooth (model X).π] [ConnectedSpace X] [IsAffine (qmodel X).X] :
    ∀ᶠ l in atTop, ∀ h : k ≤ l, Nonempty (Display (M.raise h)) :=
  M.ev_affine.mono fun _ a h => by have := a h; exact (M.raise h).display

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
