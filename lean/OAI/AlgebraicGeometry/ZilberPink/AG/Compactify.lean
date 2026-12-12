module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Boundary
public import OAI.AlgebraicGeometry.ZilberPink.AG.Projective
import OAI.AlgebraicGeometry.ZilberPink.AG.BoundRaw
import OAI.AlgebraicGeometry.ZilberPink.AG.CompactSch
import OAI.AlgebraicGeometry.ZilberPink.AG.QSmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# SNC compactification

Apply `compactify` or `Morph.compactify` for a smooth quasi-projective variety
(optionally with a morphism into a projective one); `qcompactify` or `QMorph.compactify`
for the arithmetic variant. See `Boundary` for `SNBoundary.smooth`, `.dense`
and `QSNBoundary.boundary`; `projective_iff`, `projective_q_iff` for embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {f : X → Y}

lemma mem_range_onPts (a : model X ⟶ model Y) (y : Y) :
    y ∈ range (onPts a) ↔ supp y ∈ range a.hom := by
  have e := (morph_onPts a).zk_range.preimage_sch
  rw [sch_range (morph_onPts a), Morph.arrow_onPts] at e
  rw [← e]; rfl

lemma mem_range_qonPts [QForm X] [QForm Y] (a : qmodel X ⟶ qmodel Y) (y : Y) :
    y ∈ range (qonPts a) ↔ qsupp y ∈ range a.hom := by
  rw [← (qmorph_qonPts a).defined_range.mem_qsch,
    qsch_range (qmorph_qonPts a),arrow_qonPts]

lemma Morph.compactify (hf : Morph f) (h : Smooth (model X).π)
    (q : IsQuasiProjective (model X).π) (p : IsProjective (model Y).π) :
    ∃ (T : Type) (_ : Var T) (u : X → T) (g : T → Y),
      IsProjective (model T).π ∧ OpenImm u ∧ SNBoundary (range u) ∧
      Morph g ∧ g ∘ u = f := by
  obtain ⟨T,a,b,_,_,hp,_,ha,e,s,k⟩ := compactify_over hf.arrow h q p
  refine ⟨Space T,inferInstance,onPts a,onPts b,hp,⟨a,rfl,ha⟩,
    snBoundary_of_snc s (fun x => (mem_range_onPts _ _).trans (k (supp x))),morph_onPts _,?_⟩
  funext x
  rw [Function.comp_apply, ← onPts_comp,e,hf.onPts_arrow]

lemma QMorph.compactify [QForm X] [QForm Y] (hf : QMorph f) (h : Smooth (model X).π)
    (q : IsQuasiProjective (model X).π) (p : IsProjective (model Y).π) :
    ∃ (T : Type) (_ : Var T) (_ : QForm T) (u : X → T) (g : T → Y),
      IsProjective (model T).π ∧ OpenImm u ∧ QMorph u ∧ QSNBoundary (range u) ∧
      QMorph g ∧ g ∘ u = f := by
  obtain ⟨T,a,b,_,_,hp,_,ha,e,s,k⟩ := compactify_over hf.arrow
    (smooth_q_iff.mpr h) (qquasiProjective_iff.mpr q) (qprojective_iff.mpr p)
  refine ⟨QSpace T,inferInstance,inferInstance,qonPts a,qonPts b,qprojective_iff.mp hp,
    morphWith_qonPts _ ha,qmorph_qonPts _,
    qsnBoundary_of_snc s (fun x => (mem_range_qonPts _ _).trans (k (AG.qsupp x))),
    qmorph_qonPts _,?_⟩
  funext x
  rw [Function.comp_apply, ← qonPts_comp,e,hf.qonPts_arrow]

private lemma projectivePt : IsProjective (model (Empty → ℂ)).π := by
  have := isIso_π (X := Empty → ℂ)
  exact IsProjective.of_isClosedImmersion _

lemma compactify (h : Smooth (model X).π) (q : IsQuasiProjective (model X).π) :
    ∃ (T : Type) (_ : Var T) (u : X → T),
      IsProjective (model T).π ∧ OpenImm u ∧ SNBoundary (range u) := by
  have hf : Morph (fun _ : X => (0 : Empty → ℂ)) := .const _
  obtain ⟨_,_,_,_,p,i,s,_⟩ := hf.compactify h q projectivePt
  exact ⟨_,_,_,p,i,s⟩

lemma qcompactify [QForm X] (h : Smooth (model X).π) (q : IsQuasiProjective (model X).π) :
    ∃ (T : Type) (_ : Var T) (_ : QForm T) (u : X → T),
      IsProjective (model T).π ∧ OpenImm u ∧ QMorph u ∧ QSNBoundary (range u) := by
  have hf : QMorph (fun _ : X => (0 : Empty → ℂ)) := .pi (fun i => i.elim)
  obtain ⟨_,_,_,_,_,p,i,qi,s,_⟩ := hf.compactify h q projectivePt
  exact ⟨_,_,_,_,p,i,qi,s⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
