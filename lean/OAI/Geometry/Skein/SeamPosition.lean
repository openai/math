import OAI.Geometry.Skein.CollaredCut.Straightening
import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.SeamRestriction

/-!
The two sides of a split seam yield a gluing operation and a deformation to standard position.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology
open Skein.FramedFamily Skein.EnhancedSewing Skein.PhasedTangle Skein.CollaredCut
  Skein.CylinderMovie

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 3} {b : OpenManifold 2}
  {L M : Manifold.Collars.OrientedBody b}

def Manifold.Collars.OrientedCut.toCutCollar (s : Manifold.Collars.OrientedCut Y L M) (h : PhaseMode) :
    CutCollar h where
  z := closedSite h Y
  Y := b
  sep := M.frame.hausdorff
  band := s.tube
  localDiffeoAt x := s.smoothCut.tube_local x
  inj := s.isOpenEmbedding_tube.injective
  proper u v := by
    let d : Half := ⟨max |u.val| |v.val|, le_max_of_le_left (abs_nonneg _),
      max_lt (abs_lt.mpr u.2) (abs_lt.mpr v.2)⟩
    exact s.span.splittingData.closed_band_part d _
      (isClosed_Icc.preimage continuous_snd)
      (fun _ h => abs_le.mpr
        ⟨(neg_le.mp (le_max_of_le_left (neg_le_abs u.val))).trans h.1,
          le_trans h.2 (le_max_of_le_right (le_abs_self v.val))⟩)
  exists_zeroOnCollar := by
    refine ⟨fun _ => 0, ⟨.of_forall (fun _ _ => rfl), .of_forall fun z => ?_⟩, fun _ => rfl⟩
    exact isEmptyElim (show (OpenManifold.empty 2).X from z.1)

private lemma Skein.BoundaryAction.exists_radius_of_eventually {p : Band → Prop}
    (h : ∀ᶠ t in 𝓝 (0 : Band), p t) :
    ∃ d : OpenUnit, ∀ t : Band, |t.val| < d.val → p t := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨d, hd, lt⟩ := exists_between (lt_min hε zero_lt_one)
  exact ⟨⟨d, hd, (lt_min_iff.mp lt).2⟩, fun _ h => he (by
    rw [Subtype.dist_eq, show (0 : Band).val = 0 from rfl, Real.dist_eq, sub_zero]
    exact h.trans (lt_min_iff.mp lt).1)⟩

namespace Skein.EnhancedSewing.Gluing.PreservesSeam

variable {c : Gluing}

lemma join_of_spans (g : c.PreservesSeam) (s : Manifold.Collars.OrientedCut Y L M)
    {x : EnhancedSewing.PhasedTangle (closedSite h Y)} {p : PhasedPoints h b}
    (e : (s.toCutCollar h).Spans (decoratedTangle x) 0 p) :
    ∃ l m, x = c.join s p l m := by
  obtain ⟨d, hd⟩ := BoundaryAction.exists_radius_of_eventually e
  exact g.exists_join s p x ⟨d, fun z t lt => hd t lt () z⟩

lemma exists_path_join (g : c.PreservesSeam) (s : Manifold.Collars.OrientedCut Y L M)
    (x : EnhancedSewing.PhasedTangle (closedSite h Y)) :
    ∃ p l m, Nonempty (ObjectPath (decoratedTangle x) (decoratedTangle (c.join s p l m))) := by
  obtain ⟨f, b, hf, p, e⟩ := (s.toCutCollar h).straighten (decoratedTangle x) 0
  obtain ⟨l, m, eq⟩ := g.join_of_spans s (x := basedTangle (closedSite h Y) (f 1)) e
  exact ⟨p, l, m, ⟨⟨f, b, congrArg decoratedTangle eq,
    hf.reparam (r := id) ⟨mapsTo_univ .., fun _ _ => smoothAt_id.smoothGermWithin⟩⟩⟩⟩

end Skein.EnhancedSewing.Gluing.PreservesSeam

end

end OAI.Geometry
