import OAI.Geometry.Skein.Collar.TransverseFactorization
import OAI.Geometry.Skein.CollarRescaling
import OAI.Geometry.Skein.SeamNormalization.PairFactorization
import OAI.Geometry.Skein.SeamNormalization.SliceFlattening

/-!
Tangle representatives stationary at a seam permit factorization of the cylinder action through the
cut.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open EnhancedSewing PhasedTangle Collar SeamAction SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

open Skein Cylinder CylinderReparam CylinderMovie Manifold.Cutting.ProperCut

variable {K : BallOperations} [HasMovieOperations]
variable {T : MovieEvaluation K E} {A : CylinderAlgebra h}

namespace SeamNormalization.CylinderAction

lemma stationaryAtSeam_cut {x y : MarkedObject E (c.cutColor q q)}
    {F : WireMovie K (c.closeObject x).wire (c.closeObject y).wire}
    {r : ℝ} (hF : StationaryAtSeam σ q r F) (hr : 0 < r) :
    ∃ G : WireMovie K x.wire y.wire, F = mapWire (c.closeOperation q).uno G := by
  refine StationaryAtSeam.unary (f := phasedUnary (c.closeOperation q).uno) hF ?_
  change _ ⊆ range (c.closeOperation q).uno.embedding.f
  rw [c.closeOperation_leg, c.complement]
  exact compl_subset_compl.mpr (by rintro _ ⟨z, rfl⟩; exact ⟨(z, 0), abs_zero.trans_lt hr, rfl⟩)

variable [IntervalOperations]

open CupCap

omit [HasMovieOperations] [IntervalOperations] in
lemma exists_tangleRepresentative (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (i : CylinderTangle p q) :
    ∃ a : MarkedObject E (intervalColor p q), i = a.configuration :=
  ⟨MarkedObject.ofWire E _ (basedTangle _ (ofLabel i)), by rfl⟩

lemma factor_across_seam (D : SkeinPresentation K A) (ht : T.HasDuals)
    (x : MarkedObject E (c.cutColor p p)) (y : MarkedObject E (c.cutColor q q))
    (P : WireMovie K (c.closeObject x).wire (c.closeObject y).wire) :
    ∃ (a : MarkedObject E (intervalColor p q)) (b : MarkedObject E (intervalColor q p)) (d : Depth)
      (F : WireMovie K x.wire (insertTwice c d x a b).wire)
      (G : WireMovie K (insertBoth c d x a b).wire y.wire),
      F.val.labeledGerms = [] ∧
      T.evaluatedArrow (c.closeObject x) (c.closeObject y) P =
        ((T.evaluatedArrow x (insertTwice c d x a b) F).map
            (E.map (c.closeOperation p).erased)).compTotal
          ((T.evaluatedArrow (insertBoth c d x a b) y G).map
              (E.map (c.closeOperation q).erased)) := by
  have hx := productNearSeam_some c x
  obtain ⟨i, fac⟩ := factor D hx (productNearSeam_some c y) P
  obtain ⟨a, rfl⟩ := exists_tangleRepresentative E i
  let b := MarkedObject.ofWire E (intervalColor q p) (labelOperations.bar a.wire)
  obtain ⟨C⟩ := ht a b rfl
  obtain ⟨s, ha⟩ := covers_some a.configuration.flat
  obtain ⟨r, hr, hx⟩ := hx
  obtain ⟨d, fd, hd, sd⟩ :=
    (fac.and ((nearZero_lt hr).and (admitsRescaling x.closedExpression))).exists

  obtain ⟨F, fF, eF⟩ := offsetMap_evaluation c C D sd
  have h := SweepLift.cup s d
  obtain ⟨L, hL, eL⟩ := exists_insertionMovie c C D sd (hx.mono hd.le) ha h
  obtain ⟨R, hR, e⟩ := fd s ha _ h _ L hL
  obtain ⟨G, rfl⟩ := stationaryAtSeam_cut c hR (by linarith [d.pos])
  refine ⟨a, b, d, F, G, fF, ?_⟩
  refine (congrArg BarGluing.BundledDGHom.put (T.via (c.closeObject x) (c.closeObject y) e)).trans
    ?_
  rw [eF, ← eL, ← T.baton_plant]
  exact T.baton_splice (c.closeObject x) (c.closeObject (insertBoth c d x a b)) (c.closeObject y)
    (mapWire (c.closeOperation q).uno G) L

end SeamNormalization.CylinderAction

namespace Collar.MovieEvaluation

variable (T)
variable {i : BoundaryColor h} {x y : MarkedObject E i}

lemma loosen_src (x' : MarkedObject E i) (F : WireMovie K x.wire y.wire)
    (e : x.closedExpression.erase = x'.closedExpression.erase) :
    ∃ F' : WireMovie K x'.wire y.wire,
      T.evaluatedArrow x' y F' = T.evaluatedArrow x y F ∧
      (F.val.labeledGerms = [] → F'.val.labeledGerms = []) := by
  obtain ⟨S, hS, p⟩ := T.spacer e.symm
  refine ⟨CylinderMovie.splice F S, ?_, fun h => by rw [(splice_spec ..).pins, h, hS]; rfl⟩
  rw [T.baton_splice x' x y, p, ← MarkedObject.label_congr e]
  exact BarGluing.BundledDGHom.one_compTotal (T.evaluatedArrow x y F)

lemma loosen_dst (y' : MarkedObject E i) (F : WireMovie K x.wire y.wire)
    (e : y.closedExpression.erase = y'.closedExpression.erase) :
    ∃ F' : WireMovie K x.wire y'.wire,
      T.evaluatedArrow x y' F' = T.evaluatedArrow x y F ∧
      (F.val.labeledGerms = [] → F'.val.labeledGerms = []) := by
  obtain ⟨S, hS, p⟩ := T.spacer e
  refine ⟨CylinderMovie.splice S F, ?_, fun h => by rw [(splice_spec ..).pins, h, hS]; rfl⟩
  rw [T.baton_splice x y y', p]
  exact BarGluing.BundledDGHom.compTotal_one (T.evaluatedArrow x y F)

open SeamNormalization.CylinderAction SeamGrammar.AttachmentProfiles

theorem hasTransverseEvaluation [IntervalOperations] (S : SkeinPresentation K A)
    (T : MovieEvaluation K E)
    (ht : T.HasDuals) (c : σ.Split) :
    T.HasTransverseEvaluation c := by
  intro p q x y P
  obtain ⟨a, b, d, F, G, hF, e⟩ := factor_across_seam c S ht x y P
  let m := insertLeft c d x b
  obtain ⟨F', f, hF'⟩ := T.loosen_dst (y := insertTwice c d x a b) (x := x)
    (a.two (c.insertLeft p q) m) F (c.erase_actLeft a m (d.quarter.step true) (sideAttachment true))
  obtain ⟨G', g, _⟩ := T.loosen_src (x := insertBoth c d x a b) (y := y)
    (a.two (c.insertRight p q) m) G (c.erase_actRight a m (d.step false) (sideAttachment false))
  refine ⟨a, m, F', G', hF' hF, ?_⟩
  rw [T.baton_plant, T.baton_plant, f, g]
  exact e

end Collar.MovieEvaluation

end

end OAI.Geometry.Skein
