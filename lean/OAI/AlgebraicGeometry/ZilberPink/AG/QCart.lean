module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The base change map from model to qmodel
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]

open MorphismProperty

lemma qcart_property (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (h : P (Sp.map (algebraMap qbar ℂ))) : P (qcart X).hom :=
  P.of_isPullback (qcart X).pb.flip h

instance : Surjective (qcart X).hom := qcart_property @Surjective inferInstance

instance : Flat (qcart X).hom := qcart_property @Flat inferInstance

instance : QuasiCompact (qcart X).hom := qcart_property @QuasiCompact inferInstance

instance : UniversallyOpen (qcart X).hom := qcart_property @UniversallyOpen inferInstance

instance : Epi (qcart X).hom := Flat.epi_of_flat_of_surjective _

instance : _root_.AlgebraicGeometry.IsReduced (qmodel X).X := by
  have : IsSchemeTheoreticallyDominant (Sp.map (algebraMap qbar ℂ)) :=
    .of_isDominant _
  have := IsSchemeTheoreticallyDominant.of_isPullback (qcart X).pb.flip
  exact IsSchemeTheoreticallyDominant.isReduced (qcart X).hom

lemma qonPts_injective : Function.Injective (qonPts (X := X) (Y := Y)) := by
  intro a b e
  rw [qonPts_comm ((qcart X).comm_liftMap (qcart Y) a),
      qonPts_comm ((qcart X).comm_liftMap (qcart Y) b)] at e
  apply SFT.Hom.ext
  rw [← cancel_epi (qcart X).hom, ← (qcart X).liftMap_hom (qcart Y) a,
    onPts_injective e, SFT.Cart.liftMap_hom]

@[simp] lemma arrow_qonPts (a : qmodel X ⟶ qmodel Y) :
    (qmorph_qonPts a).arrow = a := qonPts_injective (QMorph.qonPts_arrow _)

lemma QMorph.arrow_property {f : X → Y} (h : QMorph f) (P : MorphismProperty Scheme.{0})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hP : P h.morph.arrow.hom) : P h.arrow.hom :=
  of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    h.comm.pb.flip ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ hP

lemma QMorph.arrow_property_iff {f : X → Y} (h : QMorph f) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P h.arrow.hom ↔ P h.morph.arrow.hom :=
  ⟨of_isPullback h.comm.pb, h.arrow_property P⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
