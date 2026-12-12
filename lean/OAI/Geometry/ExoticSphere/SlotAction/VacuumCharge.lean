import OAI.CategoryTheory.DG.BasedEndomorphism
import OAI.CategoryTheory.DG.ContextSums
import OAI.CategoryTheory.DG.HasObjectLabels

/-!
A charge of the band vacuum transports through tensor decomposition to individual inputs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option maxHeartbeats 40000

namespace SlotAction
open _root_.CategoryTheory Category MonoidalCategory BraidedCategory OAI.CategoryTheory.DG

attribute [local instance] asGrammar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

variable {C D : Type} [LinearGrammar C] [LinearGrammar D]
variable {F G : SplitDiagram (TermContext C) DGCat}

lemma idle_vacuum (F : SplitDiagram (TermContext C) DGCat) (x : ContextPresentation C) :
    F.unitValue x = DGCat.point (F.distinguishedObj x.ctx) := by
  apply DGCat.unit_ext
  rw [← F.map_distinguishedObj (ContextPresentation.nil.act x (SplitDiagram.from_nil x))]
  apply congrArg (F.totalMap ContextPresentation.nil x _).obj
  let := (HasObjectLabels.unique_obj F SplitDiagram.blank_nil).some
  exact Subsingleton.elim ..

private abbrev insertVacuum (F : SplitDiagram (TermContext C) DGCat)
    (x y : ContextPresentation C) :=
  F.totalMap x (x.sum y) (Inputs.total_left _ _)

private lemma insertVacuum_splitSum (F : SplitDiagram (TermContext C) DGCat)
    (x y : ContextPresentation C) :
    insertVacuum F x y ≫ F.splitSum x y = DGCat.rightPt _ (F.distinguishedObj y.ctx) := by
  rw [insertVacuum, F.left_splitSum, idle_vacuum, DGCat.rightPt, id_tensorHom]

/-- Power for operations with a `y` input at the vacuum mark. -/
structure VacuumCharge (F : SplitDiagram (TermContext C) DGCat) (y : ContextPresentation C) where
  segal : F.Segal
  t : DGCat.End₀ (F.obj y.ctx) (F.distinguishedObj y.ctx)

namespace VacuumCharge

variable {y : ContextPresentation C} (s : VacuumCharge F y)

abbrev cell : BasedEnd₀ (F.obj y.ctx) := ⟨_, s.t⟩

private lemma insertVacuum_site (x : ContextPresentation C) (i) :
    (F.splitSum x y).obj ((insertVacuum F x y).obj i) = (i, F.distinguishedObj y.ctx) :=
  DGCat.obj_congr (insertVacuum_splitSum F x y) i

include s in
lemma splitSum_ff (x z : ContextPresentation C) : DGCat.QuasiFullyFaithful (F.splitSum x z) :=
  (F.segal_splitSum s.segal x z).1

def liftCharge (x : ContextPresentation C) (i : (F.obj x.ctx).Obj) :
    BasedEnd₀ (F.obj (x.sum y).ctx) :=
  ⟨_, (BasedEnd₀.lift (s.splitSum_ff x y)
    ((BasedEnd₀.one i).pair s.cell) (insertVacuum_site x i)).choose⟩

lemma liftCharge_site (x : ContextPresentation C) (i) :
    (s.liftCharge x i).obj = (F.totalMap x (x.sum y) (Inputs.total_left _ _)).obj i := rfl

lemma liftCharge_splitSum (x : ContextPresentation C) (i) :
    (s.liftCharge x i).map (F.splitSum x y) = (BasedEnd₀.one i).pair s.cell :=
  (BasedEnd₀.lift (s.splitSum_ff x y)
    ((BasedEnd₀.one i).pair s.cell) (insertVacuum_site x i)).choose_spec

private lemma liftCharge_tracks (x : ContextPresentation C) :
    BasedEnd₀.NaturalAlong (MarkedDG.strict (insertVacuum F x y)) (s.liftCharge x) := by
  have ff : MarkedDG.QuasiFullyFaithful (MarkedDG.strict (F.splitSum x y)) :=
    (DGCat.qff_iff_quasiFunctor _).mp (s.splitSum_ff x y)
  refine BasedEnd₀.naturalAlong_of_qff ff (MarkedDG.strict (insertVacuum F x y))
    (fun i => (s.liftCharge x i).endo) ?_
  change BasedEnd₀.NaturalAlong _ (fun i => (s.liftCharge x i).map (F.splitSum x y))
  rw [← MarkedDG.strict_comp, insertVacuum_splitSum]
  simp_rw [liftCharge_splitSum]
  exact BasedEnd₀.naturalAlong_rightPt ..

section
variable (x z : ContextPresentation C) {f : (x.sum y).toInputs ⟶ z.toInputs}
    (hf : Inputs.Total f)

def transportCharge (i : (F.obj x.ctx).Obj) : BasedEnd₀ (F.obj z.ctx) :=
  (s.liftCharge x i).map (F.totalMap _ _ hf)

lemma transportCharge_congr {g : (x.sum y).toInputs ⟶ z.toInputs} (hg : Inputs.Total g)
    (i) (e : f = g) :
    s.transportCharge x z hf i = s.transportCharge x z hg i := by
  subst g
  rfl

lemma transportCharge_tracks :
    BasedEnd₀.NaturalAlong (MarkedDG.strict (F.totalMap x z ((Inputs.total_left _ _).comp hf)))
      (s.transportCharge x z hf) := by
  rw [← F.totalMap_comp _ (x.sum y) _ (Inputs.total_left _ _) hf, MarkedDG.strict_comp]
  exact (s.liftCharge_tracks _).post (MarkedDG.strict (F.totalMap _ _ hf))

lemma transportCharge_post (w : ContextPresentation C) {g : z.toInputs ⟶ w.toInputs}
    (hg : Inputs.Total g) (i) :
    (s.transportCharge x z hf i).map (F.totalMap z w hg) = s.transportCharge x w
      (hf.comp hg) i := by
  rw [transportCharge, ← BasedEnd₀.map_comp, F.totalMap_comp]
  rfl

end

lemma liftCharge_dual {y' : ContextPresentation C} (t : VacuumCharge F y')
    (x x' : ContextPresentation C)
    {f : x.toInputs ⟶ x'.toInputs} {g : y.toInputs ⟶ y'.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g)
    (h : s.cell.map (F.totalMap y y' hg) = t.cell)
    (i) :
    (s.liftCharge x i).map (F.totalMap _ _ (hf.sumMap hg)) =
      t.liftCharge x' ((F.totalMap x x' hf).obj i) := by
  apply BasedEnd₀.cancel (s.splitSum_ff x' y')
  · rw [BasedEnd₀.map_obj, liftCharge_site, liftCharge_site]
    refine DGCat.obj_congr (f := F.totalMap x (x.sum y) (Inputs.total_left _ _) ≫ _)
      (g := F.totalMap x x' hf ≫ F.totalMap x' (x'.sum y') (Inputs.total_left _ _)) ?_ i
    rw [F.totalMap_comp, F.totalMap_comp]
    exact F.totalMap_congr _ _ _ _ (Inputs.left_sumMap ..)
  · rw [← BasedEnd₀.map_comp, F.dual_splitSum _ _ _ _ hf hg, BasedEnd₀.map_comp,
        liftCharge_splitSum, liftCharge_splitSum, BasedEnd₀.pair_map, BasedEnd₀.map_one, h]

lemma transportCharge_sub {y' : ContextPresentation C} (t : VacuumCharge F y')
    (x x' z : ContextPresentation C)
    {f : x.toInputs ⟶ x'.toInputs} {g : y.toInputs ⟶ y'.toInputs}
    {k : (x'.sum y').toInputs ⟶ z.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g) (hk : Inputs.Total k)
    (h : s.cell.map (F.totalMap y y' hg) = t.cell)
    (i) :
    s.transportCharge x z ((hf.sumMap hg).comp hk) i =
      t.transportCharge x' z hk ((F.totalMap x x' hf).obj i) := by
  rw [transportCharge, ← F.totalMap_comp _ (x'.sum y') _ (hf.sumMap hg) hk, BasedEnd₀.map_comp,
      s.liftCharge_dual t _ _ hf hg h]
  rfl

lemma transportCharge_pre (x x' z : ContextPresentation C)
    {f : x.toInputs ⟶ x'.toInputs} {k : (x'.sum y).toInputs ⟶ z.toInputs}
    (hf : Inputs.Total f) (hk : Inputs.Total k)
    (i) :
    s.transportCharge x z ((hf.sumMap (.id _)).comp hk) i =
      s.transportCharge x' z hk ((F.totalMap x x' hf).obj i) :=
  s.transportCharge_sub s x x' z hf (.id _) hk (by rw [F.totalMap_id, BasedEnd₀.map_id]) i

section
variable (x : ContextPresentation C)
    {f : (x.sum y).toInputs ⟶ x.toInputs}
    (hf : Inputs.Total f) (e : Inputs.left _ _ ≫ f = 𝟙 x.toInputs)

include e in
lemma exists_center :
    ∃ c : (F.obj x.ctx).bundled.Center, ∀ i,
      s.transportCharge x x hf i = c.markedEnd i := by
  have t := s.transportCharge_tracks x x hf
  rw [F.totalMap_congr _ _ _ (.id _) e, F.totalMap_id, MarkedDG.strict_id] at t
  exact t.center

/-- Insertion when deleting the extra input yields identity. -/
def center : (F.obj x.ctx).bundled.Center :=
  (s.exists_center x hf e).choose

lemma transportCharge_center (i) :
    s.transportCharge x x hf i = (s.center x hf e).markedEnd i :=
  (s.exists_center x hf e).choose_spec i

end

section Split

lemma left_assoc (x z y : Inputs C) :
    Inputs.left (x.sum z) y ≫ Inputs.assoc x z y = Inputs.sumMap (𝟙 x) (Inputs.left z y) := by
  apply Inputs.sum_ext
  · rw [Category.assoc, Inputs.assoc_fst, Inputs.left_fst_assoc, Inputs.sumMap_fst, comp_id]
  · apply Inputs.sum_ext
    · rw [Category.assoc, Category.assoc, Inputs.assoc_snd_fst, Inputs.left_fst_assoc,
          Category.assoc, Inputs.sumMap_snd_assoc, Inputs.left_fst, comp_id]
    · rw [Category.assoc, Category.assoc, Inputs.assoc_snd_snd, Inputs.left_snd,
          Category.assoc, Inputs.sumMap_snd_assoc, Inputs.left_snd, Inputs.comp_zero]

variable (x z : ContextPresentation C)

lemma liftCharge_split (i) :
    (s.liftCharge (x.sum z) i).map
      (F.totalMap ((x.sum z).sum y) (x.sum (z.sum y)) (Inputs.total_assoc _ _ _) ≫
          F.splitSum x (z.sum y)) =
    (BasedEnd₀.one ((F.splitSum x z).obj i).1).pair
      (s.liftCharge z ((F.splitSum x z).obj i).2) := by
  have ff : DGCat.QuasiFullyFaithful (F.obj x.ctx ◁ F.splitSum z y) := by
    rw [← id_tensorHom]
    exact (DGCat.dk_iso (𝟙 _)).1.tensor (s.splitSum_ff z y)
  apply BasedEnd₀.cancel ff
  · change (F.totalMap (x.sum z) ((x.sum z).sum y) (Inputs.total_left _ _) ≫
            F.totalMap ((x.sum z).sum y) (x.sum (z.sum y)) (Inputs.total_assoc _ _ _) ≫ F.splitSum x (z.sum y)).obj i =
           (F.splitSum x z ≫ (𝟙 _ ⊗ₘ F.totalMap z (z.sum y) (Inputs.total_left _ _))).obj i
    rw [F.totalMap_comp_assoc, F.totalMap_congr _ _
         ((Inputs.total_left _ _).comp (Inputs.total_assoc _ _ _))
         ((Inputs.Total.id _).sumMap (Inputs.total_left _ _)) (left_assoc ..),
        F.dual_splitSum _ _ _ _ (.id _) (Inputs.total_left _ _), F.totalMap_id]
  · rw [BasedEnd₀.pair_whiskerLeft, s.liftCharge_splitSum,
        ← BasedEnd₀.map_comp, Category.assoc, ← F.assoc_splitSum,
        BasedEnd₀.map_comp, s.liftCharge_splitSum, BasedEnd₀.map_comp,
        BasedEnd₀.pair_whiskerRight, BasedEnd₀.map_one]
    exact BasedEnd₀.pair_assoc (BasedEnd₀.one _) (BasedEnd₀.one _) _

lemma transportCharge_split (u v : ContextPresentation C)
    {f : x.toInputs ⟶ u.toInputs} {g : (z.sum y).toInputs ⟶ v.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g) (i) :
    (s.transportCharge (x.sum z) (u.sum v)
        ((Inputs.total_assoc _ _ _).comp (hf.sumMap hg)) i).map (F.splitSum u v) =
    (BasedEnd₀.one ((F.totalMap x u hf).obj ((F.splitSum x z).obj i).1)).pair
      (s.transportCharge z v hg ((F.splitSum x z).obj i).2) := by
  rw [transportCharge, ← F.totalMap_comp _ (x.sum (z.sum y)) _ (Inputs.total_assoc _ _ _)
      (hf.sumMap hg),
      ← BasedEnd₀.map_comp, Category.assoc, F.dual_splitSum _ _ _ _ hf hg, ← Category.assoc,
      BasedEnd₀.map_comp, s.liftCharge_split, BasedEnd₀.pair_map, BasedEnd₀.map_one]
  rfl

end Split

lemma liftCharge_vacuum (x : ContextPresentation C) :
    s.liftCharge x (F.distinguishedObj _) =
      s.cell.map (F.totalMap y (x.sum y) (Inputs.total_right _ _)) := by
  apply BasedEnd₀.cancel (s.splitSum_ff x y)
  · change (F.totalMap x (x.sum y) (Inputs.total_left _ _)).obj (F.distinguishedObj _) =
      (F.totalMap y (x.sum y) (Inputs.total_right _ _)).obj (F.distinguishedObj _)
    exact (F.map_distinguishedObj (x.act _ (Inputs.total_left _ _))).trans
      (F.map_distinguishedObj (y.act _ (Inputs.total_right _ _))).symm
  · rw [← BasedEnd₀.map_comp, F.right_splitSum, idle_vacuum, ← tensorHom_id, s.liftCharge_splitSum]
    exact (BasedEnd₀.map_leftPt ..).symm

lemma transportCharge_vacuum (x z : ContextPresentation C) {f : (x.sum y).toInputs ⟶ z.toInputs}
    (hf : Inputs.Total f) :
    s.transportCharge x z hf (F.distinguishedObj _) =
      s.cell.map (F.totalMap y z ((Inputs.total_right _ _).comp hf)) := by
  rw [transportCharge, liftCharge_vacuum, ← BasedEnd₀.map_comp, F.totalMap_comp]

end VacuumCharge

end SlotAction

end

end OAI.Geometry.ExoticSphere
