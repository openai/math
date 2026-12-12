import OAI.Geometry.ExoticSphere.CollarSlots.SplittingLegs
import OAI.Geometry.ExoticSphere.SlotAction.Compatibility
import OAI.Geometry.Skein.Collar.VacuumEvaluation

/-!
Restricting the collar model along the slot colors realizes the annular operations and commutes with
phase forgetting.
-/

/-! ## Raw geometry -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
set_option genInjectivity false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG ExoticSphere.SlotAction
open ExoticSphere.Decomposition Skein.EnhancedSewing ExoticSphere.CollarSlots

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh
variable {h : PhaseMode}

section
attribute [local instance] asGrammar
variable {C D : Type} [LinearGrammar C] [LinearGrammar D]
variable {p : C → D} {R : PhasedCategories}
variable {X : SplitDiagram (TermContext D) DGCat} {M : D → Manifold.Collars.CollaredPiece 2}

namespace ExoticSphere.SlotAction.GeometricRealization
open ContextPresentation

lemma representsAction_changeOfColors (k : GeometricRealization X R h M) (r : ChangeOfColors p)
    {a b : C} {f : (atom a).toInputs ⟶ (atom b).toInputs} (hf : Inputs.Total f)
    (e : Manifold.Collars.OrientedEmbedding (M (p a)).inside (M (p b)).inside)
    (d : k.RepresentsAction (p a) (p b) ((r.total_arrow f).mpr hf) e) :
    (k.changeOfColors r).RepresentsAction a b hf e := by
  rw [RepresentsAction, ← SplitDiagram.totalMap_recast]
  exact d

lemma pair_changeOfColors (k : GeometricRealization X R h M) (r : ChangeOfColors p)
    {a b c : C}
    {f : ((atom a).sum (atom b)).toInputs ⟶ (atom c).toInputs} (hf : Inputs.Total f)
    (e : Skein.TangleCategory.SplitPlace (M (p a)).inside (M (p b)).inside (M (p c)).inside)
    (d : k.Pair (p a) (p b) (p c)
      ((Inputs.total_sumToReindex p (atom a).toInputs (atom b).toInputs).comp ((r.total_arrow f).mpr hf)) e) :
    (k.changeOfColors r).Pair a b c hf e := by
  obtain ⟨i, sq, v, t, q, vt⟩ := d
  let x := atom a
  let y := atom b
  let z := atom c
  let u := X.totalMap ((x.post p).sum (y.post p)) ((x.sum y).post p)
    (Inputs.total_sumToReindex p x.toInputs y.toInputs)
  refine ⟨i ≫ MarkedDG.strict u, ?_, ?_, t, ?_, vt⟩
  · change (_ ≫ MarkedDG.strict u) ≫ MarkedDG.strict
      ((r.rename.preservesSlots.toPreservesCuts.pullObj X).splitSum x y) = _
    erw [assoc, ← MarkedDG.strict_comp, ← X.recast_splitSum r x y, ← assoc u]
    unfold u
    rw [SplitDiagram.totalMap_comp]
    simp only [Inputs.sumToReindex_reindexToSum, SplitDiagram.totalMap_id, id_comp]
    exact sq
  · change u.obj (i.obj _) = _
    rw [v]
    exact (X.map_distinguishedObj _).trans (SplitDiagram.distinguishedObj_pull
        r.rename.preservesSlots.toPreservesCuts X (x.sum y).ctx).symm
  · erw [assoc, ← MarkedDG.strict_comp,
        ← X.totalMap_recast r (x.sum y) z hf]
    unfold u
    rw [SplitDiagram.totalMap_comp]
    exact q

end ExoticSphere.SlotAction.GeometricRealization
end

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}

namespace Skein.Collar.EquivariantModel
open ExoticSphere.CollarSlots.Action

variable (m : EquivariantModel R) {W : SlotAtlas O}

lemma realizesUnary_slot {a c : SignedColor}
    {f : (ContextPresentation.atom a).toInputs ⟶ (ContextPresentation.atom c).toInputs}
      (hf : Inputs.Total f)
    {e : Manifold.Collars.OrientedEmbedding (chamberSpace O a.color) (chamberSpace O c.color)}
    (u : W.Realized (inOne a) c.color (fullReindexing.arrow f) (fun _ => e)) :
    (m.realization W h).signedColor.RepresentsAction a c hf e :=
  (m.realization W h).representsAction_changeOfColors GluingSquare.changeOfColors hf e
    (m.realizesUnary _ u)

private lemma relabel {I : Type} {c : Color} (v w : I → Color)
    (p : ∀ i, w i = v i)
    (f : (⟨I, v⟩ : Inputs Color) ⟶ (ContextPresentation.atom c).toInputs)
    (e : ∀ i, Manifold.Collars.OrientedEmbedding (chamberSpace O (v i)) (chamberSpace O c))
    (u : W.OrderedPlacements (f.term ()) (fun i _ => e i)) :
    W.OrderedPlacements (((Inputs.pick ⟨I, w⟩ ⟨I, v⟩ id Function.injective_id p) ≫ f).term ())
      (fun i _ => (p i ▸ e i : Manifold.Collars.OrientedEmbedding (chamberSpace O (w i)) (chamberSpace O c))) := by
  obtain rfl := funext p
  rw [Inputs.pick_id, id_comp]
  exact u

lemma realizesPair_slot {a b c : SignedColor}
    {f : ((ContextPresentation.atom a).sum (ContextPresentation.atom b)).toInputs ⟶
        (ContextPresentation.atom c).toInputs} (hf : Inputs.Total f)
    (e : TangleCategory.SplitPlace (chamberSpace O a.color) (chamberSpace O b.color) (chamberSpace O c.color))
    (u : W.Realized (inTwo a b) c.color (fullReindexing.arrow f)
      (pairOperation O a b c.color e.l e.r)) :
    (m.realization W h).signedColor.Pair a b c hf e := by
  let L := (ContextPresentation.atom a.color).sum (ContextPresentation.atom b.color)
  have p (i) : L.color i = (inTwo a b).color i := by cases i <;> rfl
  exact (m.realization W h).pair_changeOfColors GluingSquare.changeOfColors hf e
    (m.pair (z := fun i =>
    (p i ▸ pairOperation O a b c.color e.l e.r i : Manifold.Collars.OrientedEmbedding (chamberSpace O (L.color i)) (chamberSpace O c.color))) _
    (EquivariantModel.relabel (W := W) (c := c.color) _ _ p (fullReindexing.arrow f) (pairOperation O a b c.color e.l e.r) u) rfl rfl)

lemma annularRealization (W : SlotAtlas O) (b : CylinderOps) (h : PhaseMode) :
    CompatibilityLaws (m.realization W h) b W.slotActions where
  segal := fun _ _ _ _ _ c => DGCat.DKEquivalence.morita (m.restrictedDiagram_segal c)
  touch d := m.realizesUnary_slot _ (W.realized_touch d)
  intertwinesActions := {
    turn := fun t => m.realizesUnary_slot (h := h) (VertexActions.total_step t)
      (W.realized_step t _ (W.slotActions.chart t))
    stack := by
      let Y := ExoticSphere.AnnularWords.models.torus
      let f := ExoticSphere.AnnularWords.stackingOperation b Y h
      let e : TangleCategory.SplitPlace Y.cylinder.inside Y.cylinder.inside Y.cylinder.inside :=
        ⟨f.leftEmbedding, f.rightEmbedding, f.underlying.disjointRanges⟩
      let v := (m.realization W h).generatingComparisons.S
      change TensorCompatible v v v (R.diskAction.binaryOp
          (ExoticSphere.AnnularWords.stackingOperation b Y h)).markedMap VertexActions.total_stack
      rw [ExoticSphere.Holonomy.pair_split R.diskAction b Y h e (b.stack_maps ..).1
          (b.stack_maps ..).2]
      exact m.realizesPair_slot (h := h) VertexActions.total_stack e
        (W.realized_halves f.leftEmbedding f.rightEmbedding (b.stack_maps ..))
    placement := fun d => m.realizesPair_slot (h := h) (VertexActions.total_merge (ExoticSphere.SlotAction.vertex _) d)
      (W.slotActions.split d) (W.realized_merge d) }

/-- Raw faceplate erasure. -/
abbrev annularRealizationDim (W : SlotAtlas O) :=
  underlyingDiagram.map ((GluingSquare.rename.preservesSlots.toPreservesCuts.pull DGCat).map
      (m.forgetPhase W .lifted))

open ExoticSphere.SlotActions

lemma annularRealization_along (W : SlotAtlas O) (b : CylinderOps) :
    (m.annularRealization W b .lifted).coveredGenerators.Along
      (m.annularRealization W b .bare).coveredGenerators
      (m.annularRealizationDim W) (rawForgetPhase ExoticSphere.AnnularWords.models P
          R.forgetfulTransport) where
  S := SingletonComparison.along _ _ (m.annularRealization W b .lifted).pulse (m.annularRealization W b .bare).pulse
    _ _ (by obtain ⟨_, q, _⟩ := m.phaseCompatible W .band; exact q.unmarkedDG)
  V i := SingletonComparison.along _ _ (m.annularRealization W b .lifted).pulse (m.annularRealization W b .bare).pulse
    _ _ (by obtain ⟨_, q, _⟩ := m.phaseCompatible W (.vertex i); exact q.unmarkedDG)

end Skein.Collar.EquivariantModel

end

end OAI.Geometry
