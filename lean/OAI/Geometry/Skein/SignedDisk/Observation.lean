import OAI.Geometry.Skein.SignedDisk.Motion.Sliding
import OAI.Geometry.Skein.SignedDisk.TangleCategory
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Sliding

/-!
Sliding a closed input past fixed tangles reduces a closed observation to its value on states from
the empty boundary.
-/

namespace OAI.Geometry.Skein.SignedDisk.Observation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open TangleCategory TangleCategory.PairedCategories
open PlanarQuotient

variable (D : PairedCategories) {p q r s i j : OrderedConfig}

def onPair (L : Closure D.placements D.cubes p q) {a b : DiskTangle p q} (f : D.HomPair a b) :
    D.HomPair (L.obj a) (L.obj b) :=
  ⟨L.mapSkein f.1, L.mapModel f.2⟩

structure PreservesClear (L : Closure D.placements D.cubes p q) : Prop where
  one (a) : onPair D L (D.one a) = D.one _
  comp {a b c} (f : D.HomPair a b) (g : D.HomPair b c) :
    onPair D L (D.comp g f) = D.comp (onPair D L g) (onPair D L f)
  clear {a b} {f : D.HomPair a b} : D.RepresentedByMovie f → D.RepresentedByMovie (onPair D L f)

variable [D.Laws] {L : Closure D.placements D.cubes p q}

lemma preservesClear_pair (h : GeneratedClosure D.cylinders L) : PreservesClear D L := by
  induction h with
  | base => exact ⟨fun _ => rfl, fun _ _ => rfl, id⟩
  | @left p q r s i j L h m d ih =>
    constructor
    · intro a
      change onPair D L (D.act m (D.one _) (D.one _)) = _
      rw [act_one, ih.one]
      rfl
    · intro a b c f g
      change onPair D L (D.act m (D.comp g f) (D.one d)) = _
      rw [← D.one_comp (D.one d),
        D.act_comp _ _ _ _ _ (.inl (D.homogeneousAtZero_one _)), ih.comp]
      rfl
    · intro a b f hf
      exact ih.clear (hf.act (D.representedByMovie_one d) m)
  | @right p q r s i j L h m d ih =>
    constructor
    · intro a
      change onPair D L (D.act m (D.one _) (D.one _)) = _
      rw [act_one, ih.one]
      rfl
    · intro a b c f g
      change onPair D L (D.act m (D.one d) (D.comp g f)) = _
      rw [← D.one_comp (D.one d),
        D.act_comp _ _ _ _ _ (.inr (D.homogeneousAtZero_one _)), ih.comp]
      rfl
    · intro a b f hf
      exact ih.clear ((D.representedByMovie_one d).act hf m)

lemma preservesClear (h : GeneratedClosure D.cylinders L) : L.Functorial D.cylinders where
  unit a := congrArg Prod.fst ((preservesClear_pair D h).one a)
  unit' a := congrArg Prod.snd ((preservesClear_pair D h).one a)
  comp g f := congrArg Prod.fst ((preservesClear_pair D h).comp (f, 0) (g, 0))
  comp' g f := congrArg Prod.snd ((preservesClear_pair D h).comp (0, f) (0, g))

  clear w := by
    obtain ⟨v, hv⟩ := (preservesClear_pair D h).clear (D.representedByMovie_ofClearMovie w)
    exact ⟨v, congrArg Prod.fst hv.symm, congrArg Prod.snd hv.symm⟩

lemma split (m : Composition D.cubes.juxtaposition p q r s i j) :
    Factors (z := D.placements) (V := D.cubes) D.cylinders m :=
  ⟨fun x y => congrArg Prod.fst (D.act_split m (x, 0) (y, 0)),
   fun x y => congrArg Prod.snd (D.act_split m (0, x) (0, y))⟩

-- Move the closed slot z through a left or right x operation.
private lemma stack_right {R : DiagramSystem} (z a b : R.Class) (he : z.target = [])
    (h : a.target = b.source) :
    (z.tensor a).comp b = z.tensor (a.comp b) := by
  simpa only [DiagramSystem.nil_tensor, DiagramSystem.comp_id] using
    (R.cross z a (R.id []) b (he.trans (R.source_id _).symm) h (.inr (R.hasElementaryRep_id _)))

private lemma stack_left {R : DiagramSystem} (z a b : R.Class) (hw : z.source = [])
    (h : a.target = b.source) (ha : a.HasElementaryRep) :
    a.comp (z.tensor b) = z.tensor (a.comp b) := by
  simpa only [DiagramSystem.nil_tensor, R.id_comp [] z hw.symm] using
    (R.cross (R.id []) a z b ((R.target_id _).trans hw.symm) h (.inl ha))

variable {I : Type} {D} {T : D.StackCoherence} (S : D.LayoutModel T)
    {z : D.MorphismFamily I .nil .nil}

def SplitsClosedSlot (S : D.LayoutModel T) (z : D.MorphismFamily I .nil .nil)
    (w : D.MorphismFamily I p q) :
    Prop :=
  ∃ a : DiskTangle p q, S.classOf w = (S.classOf z).tensor (S.classOf (D.passive I a))

lemma splitsClosedSlot (z : D.MorphismFamily I .nil .nil) : SplitsClosedSlot S z z :=
  ⟨T.unit _, by rw [S.classOf_unit, row_nil, DiagramSystem.tensor_nil]⟩

variable {S}

lemma SplitsClosedSlot.right {w : D.MorphismFamily I p q} (h : SplitsClosedSlot S z w)
    (m : Composition D.cubes.juxtaposition p q r s i j) (b : DiskTangle r s) :
    SplitsClosedSlot S z (D.mapFamily m w (D.passive I b)) := by
  obtain ⟨a, h⟩ := h
  refine ⟨m.act a b, ?_⟩
  rw [← D.mapFamily_passive]
  cases m with
  | stack =>
    rw [S.classOf_x, S.classOf_x, h]
    exact stack_right _ _ _ rfl rfl
  | beside =>
    rw [S.classOf_y, S.classOf_y, h, DiagramSystem.tensor_assoc]

lemma SplitsClosedSlot.left {w : D.MorphismFamily I r s} (h : SplitsClosedSlot S z w)
    (m : Composition D.cubes.juxtaposition p q r s i j) (a : DiskTangle p q) :
    SplitsClosedSlot S z (D.mapFamily m (D.passive I a) w) := by
  obtain ⟨b, h⟩ := h
  refine ⟨m.act a b, ?_⟩
  rw [← D.mapFamily_passive]
  cases m with
  | stack =>
    rw [S.classOf_x, S.classOf_x, h]
    exact stack_left _ _ _ rfl rfl (S.classOf_pass (D.degreeZeroFamily_passive I _))
  | beside =>
    rw [S.classOf_y, S.classOf_y, h, ← DiagramSystem.tensor_assoc,
      ← S.classOf_slide z _ (.inr (D.degreeZeroFamily_passive I _)), DiagramSystem.tensor_assoc]

def observe (D : PairedCategories) (L : Closure D.placements D.cubes p q)
    (w : D.MorphismFamily I p q) :
    D.MorphismFamily I .nil .nil :=
  ⟨L.obj w.src, L.obj w.dst, fun i => onPair D L (w.arrows i)⟩

lemma SplitsClosedSlot.observe {L : Closure D.placements D.cubes p q}
    (o : GeneratedClosure D.cylinders L) {w : D.MorphismFamily I p q}
    (h : SplitsClosedSlot S z w) : SplitsClosedSlot S z (observe D L w) := by
  induction o with
  | base => exact h
  | left _ m b ih => exact ih (h.right m b)
  | right _ m a ih => exact ih (h.left m a)

lemma SplitsClosedSlot.finish {w : D.MorphismFamily I .nil .nil} (h : SplitsClosedSlot S z w) :
    ∃ a : ClosedTangle, D.EquivalentFamilies w (D.stackFamily z (D.passive I a)) := by
  obtain ⟨a, h⟩ := h
  refine ⟨a, S.classOf_eq.mp ?_⟩
  rw [S.classOf_x, h]
  let r := S.operations I
  simpa only [r.tensor_nil, r.id_comp [] (S.classOf (D.passive I a)) (by rfl)] using
    (stack_right (S.classOf z) (r.id []) (S.classOf (D.passive I a))
      rfl (r.target_id _)).symm

lemma match_observe {L : Closure D.placements D.cubes .nil .nil}
    (o : GeneratedClosure D.cylinders L)
    (S : D.LayoutModel T) (z : D.MorphismFamily I .nil .nil) :
    ∃ a : ClosedTangle, D.EquivalentFamilies (observe D L z) (D.stackFamily z (D.passive I a)) :=
  ((splitsClosedSlot S z).observe o).finish

variable {L : Closure D.placements D.cubes .nil .nil}

lemma extractable_dual (S : D.LayoutModel T) (o : GeneratedClosure D.cylinders L)
    (a : ClosedTangle)
    (w : UnlabelledFilm D.coefficients (T.unit .nil) (D.stack (T.unit .nil) (T.unit .nil)))
    (hw : w.val.val.w = 0) :
    ∃ b : ClosedTangle, ∃ v : UnlabelledFilm D.coefficients (L.obj (T.unit .nil)) b,
      ∃ u : UnlabelledFilm D.coefficients (D.stack a b) (L.obj a),
      ∀ (f : D.HomPair (T.unit .nil) a) (g : D.HomPair (T.unit .nil) (L.obj (T.unit .nil))),
        D.comp (onPair D L f) g =
          D.comp (D.ofClearMovie u)
            (D.comp (D.stackMaps f (D.comp (D.ofClearMovie v) g)) (D.ofClearMovie w)) := by

  obtain ⟨b, x, y, h⟩ := match_observe o S
    (I := D.HomPair (T.unit .nil) a) ⟨_, _, id⟩
  change D.GeometricIso (L.obj (T.unit .nil)) (D.stack (T.unit .nil) b) at x
  change D.GeometricIso (L.obj a) (D.stack a b) at y
  change ∀ f, Square x y (onPair D L f) (D.stackMaps f (D.one b)) at h
  obtain ⟨v, hv⟩ := (T.left b).representedByMovie.comp x.representedByMovie
  obtain ⟨u, hu⟩ := y.representedByMovieInv
  refine ⟨b, v, u, fun f g => ?_⟩

  have edge :
      D.comp (D.stackMaps (D.one (T.unit .nil)) (D.comp (D.ofClearMovie v) g)) (D.ofClearMovie w)
      = D.comp x.val g := by
    rw [← (T.left b).cancel_left, ← comp_assoc, (T.left_nat _).eqn,
      comp_assoc, T.empty_mapFamily w hw, GeometricIso.val_inv, comp_one, hv, comp_assoc]
  rw [← y.cancel_left, hu, y.val_inv_comp, ← comp_assoc, (h f).eqn]
  unfold stackMaps at edge ⊢
  rw [D.act_split _ f (D.comp (D.ofClearMovie v) g), comp_assoc, comp_assoc, edge]

lemma extractable (S : D.LayoutModel T) (o : GeneratedClosure D.cylinders L) :
    L.FactorsOnClosed D.cylinders := by
  have H := extractable_dual S o
  rw [T.empty] at H
  intro a w hw
  obtain ⟨b, v, u, h⟩ := H a w hw
  exact ⟨b, v, u,
    fun f g => congrArg Prod.fst (h (f, 0) (g, 0)),
    fun f g => congrArg Prod.snd (h (0, f) (0, g))⟩

theorem extract_slot (S : D.LayoutModel T) : ClosureLaws D.cylinders D.placements D.cubes where
  good := preservesClear D
  factors := split D
  loose := extractable S

end

end OAI.Geometry.Skein.SignedDisk.Observation

/-! Extraction using closed strand slide. -/

namespace OAI.Geometry.Skein.SignedDisk.Observation

noncomputable section

open TangleCategory.DiskModel

attribute [local instance]
  BallGerm.isotopyAndCompression BallGerm.ballRealization CylinderMovie.hasMovieOperations CylinderReparam.intervalActions
  model_respectsSide hasTraces stackIso laws

theorem all_observations_extract (S : Motion.ClosedSlide) :
    ClosureLaws cylinderCategory tanglePlacements tangleCategories.tangleAction :=
  extract_slot (model.layoutModel S)

end

end OAI.Geometry.Skein.SignedDisk.Observation

namespace OAI.Geometry.Skein.SignedDisk

theorem can_extract_closed_slot :
    ClosureLaws cylinderCategory tanglePlacements tangleCategories.tangleAction :=
  Observation.all_observations_extract Motion.closedSlideMaps

end OAI.Geometry.Skein.SignedDisk
