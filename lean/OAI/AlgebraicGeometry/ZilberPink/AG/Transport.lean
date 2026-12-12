module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph

/-!
# Transport along analytic equivalences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [TopologicalSpace X] [Plots X] [Var Y] [Var Z]

/-- Data of a variety compatible with existing topology and plots. -/
structure VarData (X : Type) [TopologicalSpace X] [Plots X] where
  model : SchFT ℂ
  [red : IsReduced model.X]
  points : X ≃ model.ratPt
  hol_points : ∀ x, HolAt points x
  hol_points_symm : ∀ x, HolAt points.symm x

abbrev VarData.var (d : VarData X) : Var X :=
  { d with model_reduced := d.red }

abbrev Var.data (Y : Type) [Var Y] : VarData Y :=
  { (inferInstance : Var Y) with }

namespace Transport

variable (e : X ≃ Y) (he : ∀ x, HolAt e x) (hs : ∀ x, HolAt e.symm x)

abbrev data (he : ∀ x, HolAt e x) (hs : ∀ x, HolAt e.symm x) : VarData X where
  model := model Y
  points := e.trans (points Y)
  hol_points x := (regAt_points _).comp (he x)
  hol_points_symm x := (hs _).comp (regAt_points_symm x)

abbrev var (he : ∀ x, HolAt e x) (hs : ∀ x, HolAt e.symm x) := (data e he hs).var

lemma morph : letI := var e he hs; Morph e :=
  letI := var e he hs
  Morph.mk (𝟙 (model Y)) (fun _ => SFT.pt_id _)

lemma morph_symm : letI := var e he hs; Morph e.symm := by
  let := var e he hs
  refine .mk (𝟙 (model Y)) (fun y => ?_)
  rw [SFT.pt_id]
  exact congrArg (points Y) (e.apply_symm_apply y).symm

lemma morph_iff (f : Z → X) :
    letI := var e he hs
    Morph f ↔ Morph (fun x => e (f x)) :=
  letI := var e he hs
  ⟨(morph e he hs).comp, fun h => ((morph_symm e he hs).comp h).congr (fun _ => e.symm_apply_apply _)⟩

variable [QForm Y] [QForm Z]

abbrev qform (he : ∀ x, HolAt e x) (hs : ∀ x, HolAt e.symm x) :
    letI := var e he hs; QForm X :=
  letI := var e he hs
  ⟨qmodel Y, qcart Y⟩

lemma qmorph : letI := var e he hs; letI := qform e he hs; QMorph e :=
  ⟨𝟙 (qmodel Y), fun _ => SFT.pt_id _⟩

lemma qmorph_symm : letI := var e he hs; letI := qform e he hs; QMorph e.symm :=
  ⟨𝟙 (qmodel Y), fun y =>
    (SFT.pt_id _).trans (congrArg (qpoints Y) (e.apply_symm_apply y).symm)⟩

lemma qmorph_iff (f : Z → X) :
    letI := var e he hs
    letI := qform e he hs
    QMorph f ↔ QMorph (fun x => e (f x)) :=
  letI := var e he hs
  letI := qform e he hs
  ⟨(qmorph e he hs).comp,
    fun h => ((qmorph_symm e he hs).comp h).congr (fun _ => e.symm_apply_apply _)⟩

end Transport

end OAI.AlgebraicGeometry.ZilberPink.AG
