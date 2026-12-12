/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Topology.ContinuousOn
Copyright (c) 2019 Reid Barton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
public import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Product

/-!
# Products

Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Product`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W]

lemma model_prod_reduced : IsReduced ((model X).prod (model Y)).X :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.red_prod _ _

instance : Var (X × Y) where
  model := (model X).prod (model Y)
  model_reduced := model_prod_reduced
  points := ((points X).prodCongr (points Y)).trans (SFT.prodPtEquiv _ _ _).symm
  hol_points _ := SFT.regAt_pairPt
    ((regAt_points _).comp regAt_fst) ((regAt_points _).comp regAt_snd)
  hol_points_symm x :=
    ((regAt_points_symm _).comp ((SFT.fst _ _).regAt_pt x)).prodMk
      ((regAt_points_symm _).comp ((SFT.snd _ _).regAt_pt x))

lemma model_prod : model (X × Y) = (model X).prod (model Y) := rfl

lemma points_prod (x : X × Y) :
    points (X × Y) x = SFT.pairPt (points X x.1) (points Y x.2) := rfl

lemma fst_points_prod (x : X × Y) :
    (SFT.fst (model X) (model Y)).pt (points (X × Y) x) = points X x.1 :=
  SFT.fst_pairPt ..

lemma snd_points_prod (x : X × Y) :
    (SFT.snd (model X) (model Y)).pt (points (X × Y) x) = points Y x.2 :=
  SFT.snd_pairPt ..

@[fun_prop] lemma morph_fst : Morph (fun x : X × Y => x.1) :=
  .mk (SFT.fst ..) fst_points_prod

@[fun_prop] lemma morph_snd : Morph (fun x : X × Y => x.2) :=
  .mk (SFT.snd ..) snd_points_prod

lemma arrow_morph_fst : (morph_fst (X := X) (Y := Y)).arrow = SFT.fst .. :=
  Morph.arrow_eq _ _ fst_points_prod

lemma arrow_morph_snd : (morph_snd (X := X) (Y := Y)).arrow = SFT.snd .. :=
  Morph.arrow_eq _ _ snd_points_prod

@[fun_prop] lemma Morph.prodMk {f : X → Y} {g : X → Z} (hf : Morph f) (hg : Morph g) :
    Morph (fun x => (f x, g x)) :=
  .mk (SFT.pair hf.arrow hg.arrow) fun _ => by
    rw [SFT.pair_pt, hf.arrow_points, hg.arrow_points]; rfl

lemma Morph.arrow_prodMk {f : X → Y} {g : X → Z} (hf : Morph f) (hg : Morph g) :
    (hf.prodMk hg).arrow = SFT.pair hf.arrow hg.arrow :=
  Morph.arrow_eq _ _ fun _ => by rw [SFT.pair_pt, arrow_points, arrow_points]; rfl

lemma Morph.fst {f : X → Y × Z} (hf : Morph f) : Morph (fun x => (f x).1) :=
  morph_fst.comp hf

lemma Morph.snd {f : X → Y × Z} (hf : Morph f) : Morph (fun x => (f x).2) :=
  morph_snd.comp hf

lemma morph_prod_iff {f : X → Y × Z} :
    Morph f ↔ Morph (fun x => (f x).1) ∧ Morph (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst,h.snd⟩, fun ⟨a,b⟩ => a.prodMk b⟩

@[fun_prop] lemma morph_swap : Morph (fun x : X × Y => x.swap) :=
  morph_snd.prodMk morph_fst

@[fun_prop] lemma Morph.prodMap {f : X → Y} {g : Z → W} (hf : Morph f) (hg : Morph g) :
    Morph (Prod.map f g) :=
  (hf.comp morph_fst).prodMk (hg.comp morph_snd)

lemma Morph.arrow_prodMap {f : X → Y} {g : Z → W} (hf : Morph f) (hg : Morph g) :
    (hf.prodMap hg).arrow = SFT.prodMap hf.arrow hg.arrow := by
  change ((hf.comp morph_fst).prodMk (hg.comp morph_snd)).arrow = _
  rw [arrow_prodMk (hf.comp morph_fst) (hg.comp morph_snd),
     arrow_comp hf morph_fst, arrow_comp hg morph_snd, arrow_morph_fst, arrow_morph_snd]
  rfl

variable [QForm X] [QForm Y] [QForm Z] [QForm W]

instance : QForm (X × Y) where
  qmodel := (qmodel X).prod (qmodel Y)
  qcart := (qcart X).prod (qcart Y)

lemma qmodel_prod : qmodel (X × Y) = (qmodel X).prod (qmodel Y) := rfl

lemma fst_qpoints_prod (x : X × Y) :
    (SFT.fst (qmodel X) (qmodel Y)).pt (qpoints (X × Y) x) = qpoints X x.1 := by
  have h := ((qcart X).comm_fst (qcart Y)).rat_pt (points (X × Y) x)
  rw [fst_points_prod] at h
  exact h.symm

lemma snd_qpoints_prod (x : X × Y) :
    (SFT.snd (qmodel X) (qmodel Y)).pt (qpoints (X × Y) x) = qpoints Y x.2 := by
  have h := ((qcart X).comm_snd (qcart Y)).rat_pt (points (X × Y) x)
  rw [snd_points_prod] at h
  exact h.symm

lemma qpoints_prod (x : X × Y) :
    qpoints (X × Y) x = SFT.pairPt (qpoints X x.1) (qpoints Y x.2) := by
  rw [← fst_qpoints_prod, ← snd_qpoints_prod, SFT.pairPt_fst_snd]

@[fun_prop] lemma qmorph_fst : QMorph (fun x : X × Y => x.1) :=
  ⟨SFT.fst .., fst_qpoints_prod⟩

@[fun_prop] lemma qmorph_snd : QMorph (fun x : X × Y => x.2) :=
  ⟨SFT.snd .., snd_qpoints_prod⟩

@[fun_prop] lemma QMorph.prodMk {f : X → Y} {g : X → Z} (hf : QMorph f) (hg : QMorph g) :
    QMorph (fun x => (f x, g x)) :=
  ⟨SFT.pair hf.arrow hg.arrow, fun _ => by
    rw [SFT.pair_pt, hf.arrow_qpoints, hg.arrow_qpoints, qpoints_prod]⟩

lemma QMorph.fst {f : X → Y × Z} (hf : QMorph f) : QMorph (fun x => (f x).1) :=
  qmorph_fst.comp hf

lemma QMorph.snd {f : X → Y × Z} (hf : QMorph f) : QMorph (fun x => (f x).2) :=
  qmorph_snd.comp hf

lemma qmorph_prod_iff {f : X → Y × Z} :
    QMorph f ↔ QMorph (fun x => (f x).1) ∧ QMorph (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst,h.snd⟩, fun ⟨a,b⟩ => a.prodMk b⟩

@[fun_prop] lemma qmorph_swap : QMorph (fun x : X × Y => x.swap) :=
  qmorph_snd.prodMk qmorph_fst

@[fun_prop] lemma QMorph.prodMap {f : X → Y} {g : Z → W} (hf : QMorph f) (hg : QMorph g) :
    QMorph (Prod.map f g) :=
  (hf.comp qmorph_fst).prodMk (hg.comp qmorph_snd)

@[simp] lemma qconj_fst (σ : QGal) (x : X × Y) :
    (qconj σ x).1 = qconj σ x.1 :=
  (qmorph_fst.qconj_apply σ x).symm

@[simp] lemma qconj_snd (σ : QGal) (x : X × Y) :
    (qconj σ x).2 = qconj σ x.2 :=
  (qmorph_snd.qconj_apply σ x).symm

@[simp] lemma qconj_prodMk (σ : QGal) (x : X) (y : Y) :
    qconj σ (x,y) = (qconj σ x, qconj σ y) := Prod.ext (qconj_fst ..) (qconj_snd ..)

lemma qpt_prod_iff {x : X × Y} : QPt x ↔ QPt x.1 ∧ QPt x.2 :=
  ⟨fun h => ⟨qmorph_fst.map_qpt h, qmorph_snd.map_qpt h⟩,
    fun ⟨a,b⟩ σ => Prod.ext ((qconj_fst σ x).trans (a σ)) ((qconj_snd σ x).trans (b σ))⟩

lemma Defined.prod {s : Set X} {t : Set Y} (hs : Defined s) (ht : Defined t) : Defined (s ×ˢ t) :=
  (hs.preimage qmorph_fst).inter (ht.preimage qmorph_snd)

end OAI.AlgebraicGeometry.ZilberPink.AG
