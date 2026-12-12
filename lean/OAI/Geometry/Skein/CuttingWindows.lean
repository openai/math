import OAI.Geometry.Skein.Collar.CompatiblePlacements
import OAI.Geometry.Skein.CollarWindows
import OAI.Geometry.Skein.SeamGrammar.Realization

/-!
The two collar inclusions along a cutting surface determine a joint placement.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

namespace Collar.FiberLabels

theorem consistent_twoLabels {L X : Type} {r : FiberLabels L X} {b : Band}
    (l k : L) (both : ∀ i, i = l ∨ i = k) (lt : r.height l < b) (gt : b < r.height k)
    (start : r.inputLabel l false = r.outerLabel false)
    (finish : r.inputLabel k true = r.outerLabel true)
    (x : X) (hit : r.inputLabel l true = x) (got : r.inputLabel k false = x) :
    r.Consistent ∧ r.HasLabel {i | r.height i < b} x := by
  classical
  let target (s : Set L) :=
    if k ∈ s then r.outerLabel true else if l ∈ s then x else r.outerLabel false
  have claim (i : Option L) (s : Bool) : r.labelAt i s = target (r.cut i s) := by
    rcases i with _ | i
    · cases s <;> simp [target, labelAt, FiberLabels.cut]
    · rcases both i with rfl | rfl <;> cases s <;>
        simpa [target, labelAt, FiberLabels.cut, (lt.trans gt).not_gt, (lt.trans gt).not_ge,
            lt.trans gt]
  constructor
  · intro i s j t e
    rw [claim, claim, e]
  · refine ⟨some l, true, ?_, hit.symm⟩
    ext i
    change r.height i < b ↔ r.height i ≤ r.height l
    rcases both i with rfl | rfl
    · exact iff_of_true lt le_rfl
    · exact iff_of_false gt.not_gt (lt.trans gt).not_ge

end Collar.FiberLabels

namespace SeamAction.Cutting
open scoped OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  (S : Cutting P Q) (p : SurfacePoints h Y)

def sideEmbedding (b : Bool) : Embedding ((S.boundaryPiece b).window b) S.window where
  ambient := S.insert b
  core := S.insert_core b
  base := id
  localDiffeo _ := localDiffeoAt_id
  profile _ := (halfProfile b).slide
  fin := finite_range_const
  slot := S.insert_slot b
  anchor _ s h := by
    rw [show s = b from h]
    cases b <;> exact ⟨trivial, (halfProfile_fixesEnd _).tendsto_bandMap⟩

abbrev ends (_S : Cutting P Q) (p : SurfacePoints h Y) : Fin 2 → BoundaryColor h :=
  ctx⟦P.west p, Q.east p⟧.color

private abbrev PairInputs := ↥(univ : Set (Fin 2))

private def sideEmbeddings (i : PairInputs) : Embedding (S.ends p i).region S.window :=
  Fin.cases (motive := fun i => Embedding (S.ends p i).region S.window)
    (S.sideEmbedding false) (Fin.cases (S.sideEmbedding true) (fun i => Fin.elim0 i)) i

private theorem sideEmbedding_flow (y : Y.X) :
    let r :=
      fiberLabels (fun i : PairInputs => (S.ends p i).boundaryData) (S.wholeContext h).boundaryData
        (S.sideEmbeddings p) y
    r.Consistent ∧ r.HasLabel {i | r.height i < 0} (labelField p y) := by
  dsimp only
  refine FiberLabels.consistent_twoLabels ⟨⟨0, trivial⟩, y, rfl⟩ ⟨⟨1, trivial⟩, y, rfl⟩ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_
  · rintro ⟨⟨i, _⟩, x, e⟩
    fin_cases i
    · left; change x = y at e; subst x; rfl
    · right; change x = y at e; subst x; rfl
  · change ((0 : ℝ) + -1)/2 < 0; norm_num
  · change 0 < ((0 : ℝ) + 1)/2; norm_num
  · exact send_id y 0
  · exact send_id y 0
  · exact send_id y _
  · exact send_id y _

def join : Placement (S.ends p) (S.wholeContext h) where
  used := univ
  active := {
    embeddings := S.sideEmbeddings p
    flow y := (S.sideEmbedding_flow p y).1
    disjoint_ranges := by
      rintro ⟨i, _⟩ ⟨j, _⟩ ne
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact S.lr
      · exact S.lr.symm
      · exact (ne rfl).elim
  }

theorem join_used : (S.join p).used = univ := rfl

private theorem here_run (z) :
    LocalDiffeoAt (Y.toOpenManifold.prod openBand) S.whole.toOpenManifold S.split.tube z :=
  S.splittingData.band.preservesOrientation.regular z

theorem look_join (y : Y.X) (u) :
    gaugePull (Y.toOpenManifold.prod openBand) S.split.tube 1 ((S.join p).active.actOnField u)
      (y, 0) =
    gaugePull (Y.toOpenManifold.prod openBand) Prod.fst 1 (labelField p) (y, 0) := by
  let f : Y.X × Band → Y.X × Band := Prod.map id contractProfile.bandMap
  have hf :
      LocalDiffeoAt (Y.toOpenManifold.prod openBand) (Y.toOpenManifold.prod openBand) f (y, 0) :=
    localDiffeoAt_id.prod (contractProfile.bandMap_pos.regular _)
  have ey : f (y, 0) = (y, 0) := Prod.ext rfl (Subtype.ext (mul_zero _))
  have hh : (S.wholeContext h).region.slot (y, 0) = S.splittingData.midsection y :=
    congrArg S.split.tube ey
  have he : (S.wholeContext h).region.slot (y, 0) ∉ (S.join p).active.covered := by
    rw [hh]
    intro hz
    obtain ⟨⟨i, _⟩, hz⟩ := mem_iUnion.mp hz
    change Fin 2 at i
    fin_cases i
    · exact S.heart_not false y hz
    · exact S.heart_not true y hz
  rw [← ey, ← gaugePull_cancel (g := 1) hf.bij.2,
    gaugePull_comp hf.smoothAt (S.here_run _).smoothAt, gaugePull_comp hf.smoothAt smoothAt_fst]
  rw [show ((1 : Y.X × Band → Circle) ∘ f) * 1 = 1 from one_mul _]
  exact (S.join p).active.gaugePull_actOnField_gap u he (S.sideEmbedding_flow p y).2

theorem join_zero : (S.join (0 : SurfacePoints h Y)).active.actOnField (fun _ => 0) = 0 := by
  funext z
  rcases S.cover z with ⟨y,rfl⟩ | ⟨b,w,rfl⟩
  · refine (gaugePull_cancel (g := 1) (S.here_run (y, 0)).bij.2).mp ?_
    rw [gaugePull_zero]
    exact (S.look_join 0 _ _).trans (congrFun (gaugePull_zero _) _)
  · cases b
    · exact ((S.join (h := h) 0).active.actOnField_apply_embedding (fun _ => 0) ⟨0, trivial⟩ w).trans (send_zero _)
    · exact ((S.join (h := h) 0).active.actOnField_apply_embedding (fun _ => 0) ⟨1, trivial⟩ w).trans (send_zero _)

end SeamAction.Cutting

end

end OAI.Geometry.Skein
