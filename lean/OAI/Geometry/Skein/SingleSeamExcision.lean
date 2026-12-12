import OAI.CategoryTheory.DG.MarkedComposition
import OAI.Geometry.Skein.CutBoundaries
import OAI.Geometry.Skein.CutFamilies

/-!
A labeling of the cut and its cylinder actions give an excision criterion for a single seam.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar SeamAction
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y}

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

namespace EnhancedSewing.Seam.Split

variable (c : σ.Split)

abbrev cutLabeling :=
  c.rename (incidenceDiagramMarkingAssignment h Y)

abbrev cutDiagram : SplitDiagram (TermContext (incidenceDiagram h Y).Color) DGCat :=
  c.cutLabeling.preservesSlots.pullObj E

abbrev Excises : Prop :=
  IsHocolim (ho ((c.cutDiagram E).joinCone trivial))

end EnhancedSewing.Seam.Split

namespace SeamGrammar

structure SatisfiesExcision : Prop where
  segal : E.Segal
  rigidIntervals (Y : Manifold.Collars.OrientedManifold 2) : ((incidenceDiagramMarkingAssignment h Y).intervalColorRename.preservesSlots.pullObj E).actionOfGenerators.Rigid
  excises {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam w Y} (c : σ.Split) : c.Excises E

end SeamGrammar

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar SeamAction
open _root_.CategoryTheory OAI.CategoryTheory.DG
open SeamGrammar.SingleSeam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y}
variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
variable (c : σ.Split)

namespace EnhancedSewing.Seam.Split

universe u
variable {s : CategoryTheory.DG.Seam.{u}} (a : Labeling h Y s)

theorem rename_key (k : s.Generator) (x) :
    (c.rename a).term ((keyColors s).key k x) =
      Inset.weakenClosed (x.post _) (a.markedTerm k.name) :=
  (c.realization a).rename_key ..

theorem erase_eq {x : TermContext s.Color} {d : s.Color} {t : SubstitutionSystem.Term x d}
    (p : Schedule (anchorSystem s) t) :
    ((c.realization a).placement p).erase = (c.rename a).term t :=
  (c.realization a).erase_eq ..

variable {x : TermContext s.ArrowColor} {d : s.ArrowColor}

theorem placement_cylinder {t : SubstitutionSystem.Term x d}
    (p : Schedule (intervalColorAnchorSystem s) t) :
    (c.realization a).placement (p.map (preservesAnchors_arrowColorWordMap s)) = a.realization.placement p := by
  refine Placement.ext rfl ?_
  intro i hi hi'
  apply Embedding.ext
  refine Eq.trans ?_ (a.leg p i hi').symm
  funext ⟨y, u⟩
  exact ((c.realization a).embedding_matches ((p.map (preservesAnchors_arrowColorWordMap s)).edgeLayout i
        hi)).slot () y u

theorem cylinder_term (t : SubstitutionSystem.Term x d) :
    (c.rename a).term (s.arrowColorWordMap.rename.term t) = a.intervalColorRename.term t := by
  refine (intervalColorKeyColors s).term_ext
    (a := s.arrowColorWordMap.rename.comp (c.rename a)) (b := a.intervalColorRename) ?_ ?_ t
  · intro x d t h
    obtain ⟨p⟩ := h.schedule (intervalColorAnchorSystem s)
    exact (c.erase_eq a (p.map (preservesAnchors_arrowColorWordMap s))).symm.trans <|
      (congrArg Placement.erase (c.placement_cylinder a p)).trans (a.erase p)
  · intro k
    exact (c.rename_key a k (TermContext.nil.post _)).trans (a.cutHeight k TermContext.nil).symm

theorem cylinder_raw :
    s.arrowColorWordMap.rename.raw ⋙ (c.rename a).raw = a.intervalColorRename.raw :=
  SubstitutionMap.raw_eq_of_term (r := s.arrowColorWordMap.rename.comp (c.rename a)) (fun _ => rfl)
    (fun _ _ t => heq_of_eq (c.cylinder_term a t))

theorem cylinder_square :
    s.arrowColorWordMap.rename.functor ⋙ (c.rename a).functor = a.intervalColorRename.functor := by
  simpa only [SubstitutionMap.functor, TermContext.normalization_eq_id,
      CategoryTheory.Functor.comp_id] using c.cylinder_raw a

theorem cylinderRestriction_eq :
    ((c.rename a).preservesSlots.pullObj E).seamAction =
      (a.intervalColorRename.preservesSlots.pullObj E).actionOfGenerators := by
  rw [← SplitDiagram.actionOfGenerators_band]
  congr 1
  have aux {u v : TermContext s.ArrowColor ⥤ TermContext (BoundaryColor h)} (e : u = v)
      (r : PreservesCuts u) (s : PreservesCuts v) :
      r.pullObj E = s.pullObj E := by subst v; rfl
  exact aux (c.cylinder_square a)
    (s.arrowColorWordMap.rename.preservesSlots.toPreservesCuts.comp (c.rename a).preservesSlots.toPreservesCuts)
    a.intervalColorRename.preservesSlots.toPreservesCuts

end EnhancedSewing.Seam.Split

namespace SeamGrammar.SatisfiesExcision

open OAI.CategoryTheory.DG.Seam
variable {E} (hE : SatisfiesExcision E)
include hE

theorem rigid : (c.cutDiagram E).Rigid := by
  unfold SplitDiagram.Rigid Seam.Split.cutDiagram Seam.Split.cutLabeling
  rw [c.cylinderRestriction_eq]
  exact hE.rigidIntervals Y

theorem bc [BarGluing.HasBarGluing] (p q : (incidenceDiagram h Y).Node) :
    TwoSidedBeckChevalley ((c.cutDiagram E).act (Seam.left p q p))
      ((c.cutDiagram E).act (Seam.right q p q))
      ((c.cutDiagram E).act (Seam.close p trivial)) ((c.cutDiagram E).act (Seam.close q trivial)) :=
  BarGluing.HasBarGluing.join_span trivial (hE.segal.pull _) (hE.rigid c) (hE.excises c) p q

end SeamGrammar.SatisfiesExcision

end

end OAI.Geometry.Skein
