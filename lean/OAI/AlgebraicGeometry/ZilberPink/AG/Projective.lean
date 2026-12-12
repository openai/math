module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPBase
public import OAI.AlgebraicGeometry.ZilberPink.AG.SpreadBack
public import OAI.AlgebraicGeometry.ZilberPink.AG.Imm
import OAI.AlgebraicGeometry.ZilberPink.AG.QCart
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Quasi-projectivity and projectivity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {X Y : Type} [Var X] [Var Y]

lemma Imm.quasiProjective {f : X → Y} (hf : Imm f) (h : IsQuasiProjective (model Y).π) :
    IsQuasiProjective (model X).π := by
  have := hf.prop
  have := IsQuasiProjective.of_isImmersion hf.morph.arrow.hom
  rw [← hf.morph.arrow.over]; infer_instance

lemma ClosedImm.projective {f : X → Y} (hf : ClosedImm f) (h : IsProjective (model Y).π) :
    IsProjective (model X).π := by
  have := hf.prop
  have := IsProjective.of_isClosedImmersion hf.morph.arrow.hom
  rw [← hf.morph.arrow.over]; infer_instance

instance {I : Type} [Finite I] : IsQuasiProjective (model (CP I)).π :=
  IsProjective.isQuasiProjective _

lemma quasiProjective_iff : IsQuasiProjective (model X).π ↔
    ∃ (I : Type) (_ : Finite I) (j : X → CP I), Imm j := by
  constructor
  · intro h
    obtain ⟨I, _, g, hg⟩ := h.embedding
    exact ⟨I,inferInstance,_,relLift _ g,rfl,hg⟩
  · rintro ⟨_,_,_,j⟩
    exact j.quasiProjective inferInstance

lemma projective_iff : IsProjective (model X).π ↔
    ∃ (I : Type) (_ : Finite I) (j : X → CP I), ClosedImm j := by
  constructor
  · intro h
    obtain ⟨I, _, g, hg⟩ := h.embedding
    exact ⟨I,inferInstance,_,relLift _ g,rfl,hg⟩
  · rintro ⟨_,_,_,j⟩
    exact j.projective inferInstance

variable [QForm X]

lemma morphWith_qonPts [QForm Y] (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    {a : qmodel X ⟶ qmodel Y} (ha : P a.hom) : MorphWith P (qonPts a) :=
  MorphWith.of_morph (qmorph_qonPts a).morph
    (MorphismProperty.of_isPullback (qmorph_qonPts a).comm.pb (by rwa [arrow_qonPts]))

lemma quasiProjective_q_iff : IsQuasiProjective (model X).π ↔
    ∃ (I : Type) (_ : Finite I) (j : X → CP I), Imm j ∧ QMorph j := by
  constructor
  · intro h
    obtain ⟨I, _, g, hg⟩ := (qquasiProjective_iff.mpr h).embedding
    exact ⟨I,inferInstance,qonPts (relLift _ g),
      Imm.iff.mpr (morphWith_qonPts _ hg),qmorph_qonPts _⟩
  · rintro ⟨_,_,_,j,_⟩
    exact j.quasiProjective inferInstance

lemma projective_q_iff : IsProjective (model X).π ↔
    ∃ (I : Type) (_ : Finite I) (j : X → CP I), ClosedImm j ∧ QMorph j := by
  constructor
  · intro h
    obtain ⟨I, _, g, hg⟩ := (qprojective_iff.mpr h).embedding
    exact ⟨I,inferInstance,qonPts (relLift _ g),morphWith_qonPts _ hg,qmorph_qonPts _⟩
  · rintro ⟨_,_,_,j,_⟩
    exact j.projective inferInstance

end OAI.AlgebraicGeometry.ZilberPink.AG
