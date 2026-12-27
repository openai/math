module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GaugeRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test

/-!
# Gauge action on ordinary scalar sections

Extend a mask to all seam twists via the gauge extension theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Mask.Test
open Probe Log P2

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type}

section

variable (k : I → ℝ)

def deck : I → Pole := fun i => t.band.baseline R.b (k i)

abbrev floor : Twist I Pole Seam := Twist.rectangle (t.deck k)

abbrev PMatch := t.band.slope.Match (t.deck k) (t.deck k)
abbrev TMatch := t.band.slope.Match (t.floor k) (t.floor k)

theorem match_nominal :
    t.TMatch k (Twist.rectangle fun _ => R.ref) (Twist.rectangle fun _ => R.ref) :=
  Slope.match_rect_iff.mpr <| Slope.match_pi.mpr fun _ => t.band.match_ref R.b_pos.le _

variable {k t} {s : Test R A U} (h : s.band.Refines t.band)
include h

theorem deck_eq : s.deck k = t.deck k := funext fun _ => h.baseline _ _

theorem floor_eq : s.floor k = t.floor k := congrArg Twist.rectangle (deck_eq h)

theorem PMatch.refine {x y} (a : t.PMatch k x y) : s.PMatch k x y := by
  rw [PMatch,deck_eq h]
  exact a.mono h.slope

theorem TMatch.refine {x y} (a : t.TMatch k x y) : s.TMatch k x y := by
  rw [TMatch,floor_eq h]
  exact a.mono h.slope

end

section Window
variable [Finite I] (k : I ↪ ℝ)

omit [Finite I] in
/-- Active coordinates. -/
def Lit (A : Finset ℝ) (k : I → ℝ) : Prop := ∀ i, k i ∈ A

variable (lit : Lit (pad A) k)
include lit

theorem lit_on (x : I → Pole) : On (pad A) .base (Box.window R.ref k x) :=
  on_base.mpr ((Box.window_live ..).trans <| by rintro _ ⟨i,rfl⟩; exact lit i)

theorem matches_window {x y} (h : t.PMatch k x y) :
    t.Matches (Box.window R.ref k x) (Box.window R.ref k y) := by
  refine ⟨lit_on k lit _,lit_on k lit _,fun a _ => ?_⟩
  by_cases ha : a ∈ Set.range k
  · obtain ⟨i,rfl⟩ := ha
    rw [Box.window_hit,Box.window_hit]
    exact Slope.match_pi.mp h i
  rw [Box.window_miss _ _ ha,Box.window_miss _ _ ha]
  exact t.band.match_ref R.b_pos.le _

end Window

attribute [local instance 2000] Preorder.smallCategory

/-- Action on labels. -/
def labelCross : Cross (R.labelDiagram (CoeffMod.cyc 0) ⋙ R.sat.over U)
    (R.labelDiagram (CoeffMod.cyc 0) ⋙ R.sat.over U) t.Matches where
  app _ _ := t.move
  naturality h i m m' := (t.move_inc m m' h i).symm

variable (R U) in
/-- Rectangular unit-frame iso. -/
def labelIso :
    R.rectW ⋙ R.gauge U 0 ≅ R.labelDiagram (CoeffMod.cyc 0) ⋙ R.sat.over U :=
  Functor.isoWhiskerRight (R.evalRectIso (CoeffMod.cyc 0)) (R.sat.over U)

/-- Rectangular motion. -/
def wireCross : Cross (R.rectW ⋙ R.gauge U 0) (R.rectW ⋙ R.gauge U 0) t.Matches :=
  t.labelCross.whisker (labelIso R U).hom (labelIso R U).inv

theorem wire_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op)
    {D E} (m : t.Matches D E) (h : ∀ i, (s i).Matches D E) :
    t.wireCross.app D E m = ∑ i, (s i).wireCross.app D E (h i) := by
  have he : t.labelCross.app D E m = ∑ i, (s i).labelCross.app D E (h i) :=
    t.move_sum s e m h
  simp only [wireCross,Cross.whisker_app,he,Preadditive.sum_comp,Preadditive.comp_sum]

@[reassoc]
theorem wire_label {D E} (m : t.Matches D E) :
    t.wireCross.app D E m ≫ (labelIso R U).hom.app E =
      (labelIso R U).hom.app D ≫ t.labelCross.app D E m := by
  simp [wireCross]

variable [Finite I]

variable (R U) in
abbrev tile (k : I ↪ ℝ) : (I → Pole) ⥤ SliceR U :=
  (Box.window_mono (r := R.ref) k).functor ⋙ R.rectW ⋙ R.gauge U 0

def tileCross (k : I ↪ ℝ) (lit : Lit (pad A) k) :
    Cross (tile R U k) (tile R U k) (t.PMatch k) :=
  t.wireCross.pull _ _ (fun _ _ => t.matches_window k lit)

variable [R.World] (B : AxBlock ℝ I)

variable (R U) in
abbrev filter (m : ℕ) :=
  Obj.change (RawOver.forget (R.palette B.s) ⋙ R.gauge U m)

variable (R U) in
abbrev baseΓ (m : ℕ) :=
  P2.Γ (R.frame.mat B) ⋙ filter R U B m

variable (R U) in
def tileIso :
    rects ⋙ baseΓ R U B 0 ≅ tile R U B.k ⋙ reps _ :=
  Functor.isoWhiskerRight (R.rectΓ B) (filter R U B 0)

variable (lit : Lit (pad A) B.k)

def face : Cross (rects ⋙ baseΓ R U B 0) (rects ⋙ baseΓ R U B 0) (t.PMatch B.k) :=
  ((t.tileCross B.k lit).map (reps _)).whisker (tileIso R U B).hom (tileIso R U B).inv

theorem face_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op)
    {x y} (m : t.PMatch B.k x y) (h : ∀ i, (s i).PMatch B.k x y) :
    (t.face B lit).app x y m = ∑ i, ((s i).face B lit).app x y (h i) := by
  have he : (t.tileCross B.k lit).app x y m =
      ∑ i, ((s i).tileCross B.k lit).app x y (h i) :=
    t.wire_sum s e _ _
  -- map sum in the crossed diagram
  have he' : ((t.tileCross B.k lit).map (reps _)).app x y m =
      ∑ i, (((s i).tileCross B.k lit).map (reps _)).app x y (h i) :=
    (congrArg _ he).trans ((reps _).map_sum ..)
  simp only [face,Cross.whisker_app,he',Preadditive.sum_comp,Preadditive.comp_sum]

theorem face_refinable : (t.face B lit).Refinable := by
  intro r r0 r1
  obtain ⟨ι,fin,s,e,g⟩ := t.refine
    (mul_pos (sub_pos.mpr r1) t.band.slope.pos)
  let K i := (s i).band.slope
  let C (i : ι) : Cross (rects ⋙ baseΓ R U B 0) (rects ⋙ baseΓ R U B 0)
      ((K i).Match (t.deck B.k) (t.deck B.k)) :=
    ((s i).face B lit).restrict (fun _ _ m => by
      rw [PMatch,deck_eq (g i).refines]
      exact m)
  let j := (Fintype.equivFin ι).symm
  refine ⟨_, (fun i => K (j i)), fun i => (g (j i)).refines.slope, fun i => C (j i), fun i => ?_, ?_⟩
  · have small := (g (j i)).short
    have mono := (g (j i)).refines.slope.1.trans (s (j i)).band.slope.le
    dsimp only [Function.comp_apply, K]
    unfold Slope.length at small
    linarith only [small, mul_le_mul_of_nonneg_left mono (sub_nonneg.mpr r1.le)]
  · rw [show _ = ∑ i, (C i).enlarge (g i).refines.slope from
        j.sum_comp (fun i => (C i).enlarge (g i).refines.slope)]
    apply Cross.ext
    intro x y m
    rw [Cross.sum_app]
    exact t.face_sum B lit s e m (fun i => m.refine (g i).refines)

theorem extend : ∃ c, Cross.rect c = t.face B lit :=
  R.rect_full_gauge B U 0 _ t.band.hi_le (t.face_refinable B lit)

/-- Scalar motion. -/
def scalar : Cross (baseΓ R U B 0) (baseΓ R U B 0) (t.TMatch B.k) :=
  (t.extend B lit).choose

theorem scalar_rect : (t.scalar B lit).rect = t.face B lit :=
  (t.extend B lit).choose_spec

theorem scalar_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op) (g : ∀ i, (s i).band.Refines t.band) :
    t.scalar B lit = ∑ i, ((s i).scalar B lit).restrict (fun _ _ => TMatch.refine (g i)) := by
  apply R.rect_faithful B B _ _
  apply Cross.ext
  intro x y m
  rw [scalar_rect, t.face_sum B lit s e m (fun i => PMatch.refine (g i) m)]
  simp_rw [← scalar_rect]
  rw [Cross.rect_app, Cross.sum_app]
  rfl


variable (R U) in
def tileAt (x : I → Pole) :
    (baseΓ R U B 0).obj (Twist.rectangle x) ≅
      (reps _).obj ((R.gauge U 0).obj (R.rectW.obj (Box.window R.ref B.k x))) :=
  (tileIso R U B).app x

variable (R U) in
/-- Iso to the probe label. -/
def labelAt (D : R.Rect) :
    (R.gauge U 0).obj (R.rectW.obj D) ≅ ((R.labels D ℤ : R.sat.RAb).over U) :=
  (labelIso R U).app D

def wireAt {D E} (m : t.Matches D E) :
    (R.gauge U 0).obj (R.rectW.obj D) ⟶ (R.gauge U 0).obj (R.rectW.obj E) :=
  t.wireCross.app D E m

omit [R.World] in
@[reassoc]
theorem wireAt_label {D E} (m : t.Matches D E) :
    t.wireAt m ≫ (labelAt R U E).hom =
      (labelAt R U D).hom ≫ t.move m :=
  t.wire_label m

@[reassoc]
theorem scalar_tile {x y} (m : t.PMatch B.k x y) :
    (t.scalar B lit).app _ _ m.rect ≫ (tileAt R U B y).hom =
      (tileAt R U B x).hom ≫ (reps _).map (t.wireAt (t.matches_window B.k lit m)) := by
  rw [← Iso.eq_comp_inv]
  exact (congrArg (fun c => c.app x y m) (t.scalar_rect B lit)).trans (Category.assoc _ _ _).symm

variable (R U) in
def tileAt' (x : I → Pole) (D : R.Rect) (e : Box.window R.ref B.k x = D) :
    (baseΓ R U B 0).obj (Twist.rectangle x) ≅
      (reps _).obj ((R.gauge U 0).obj (R.rectW.obj D)) :=
  tileAt R U B x ≪≫ (reps _).mapIso ((R.gauge U 0).mapIso (R.rectW.mapIso (eqToIso e)))

theorem tileAt'_rfl (x : I → Pole) : tileAt' R U B x _ rfl = tileAt R U B x := by
  simp [tileAt']

@[reassoc]
theorem scalar_tile' {x y} (m : t.PMatch B.k x y) (D E)
    (d : Box.window R.ref B.k x = D) (e : Box.window R.ref B.k y = E)
    (me : t.Matches D E) :
    (t.scalar B lit).app _ _ m.rect ≫ (tileAt' R U B y E e).hom =
      (tileAt' R U B x D d).hom ≫ (reps _).map (t.wireAt me) := by
  subst D E
  rw [tileAt'_rfl,tileAt'_rfl]
  exact scalar_tile t B lit m


section

def mascot : R.W.disc.over U ⟶ R.W.disc.over U := t.nom

variable (R U) in
def baseLabel :
    (R.gauge U 0).obj (R.rectW.obj .base) ≅ R.W.disc.over U :=
  ((R.gauge U 0).mapIso R.rep.unit.symm) ≪≫ R.gaugeUnit U 0

omit [R.World] in
theorem baseLabel_eq : baseLabel R U = labelAt R U .base := by
  apply Iso.ext
  change ((R.gauge U 0).mapIso R.rep.unit).inv ≫ _ = _
  rw [Iso.inv_comp_eq]
  exact (((R.sat.over U).map_comp _ _).symm.trans
    (congrArg _ (R.evalRect_unit (CoeffMod.cyc 0)))).symm

omit [R.World] in
@[reassoc]
theorem wire_baseLabel :
    t.wireAt t.matches_base ≫ (baseLabel R U).hom = (baseLabel R U).hom ≫ t.mascot := by
  erw [baseLabel_eq]
  exact wireAt_label t _

omit [R.World] in
theorem winBase {k : I ↪ ℝ} :
    Box.window R.ref k (fun _ => R.ref) = Box.base := by
  apply Box.ext
  intro a
  by_cases ha : a ∈ Set.range k
  · obtain ⟨i,rfl⟩ := ha
    rw [Box.window_hit]; rfl
  rw [Box.window_miss _ _ ha]; rfl

variable (R U) in
def unitTile :
    (baseΓ R U B 0).obj (Twist.rectangle fun _ => R.ref) ≅
      (reps _).obj (R.W.disc.over U) :=
  tileAt' R U B _ .base winBase ≪≫ (reps _).mapIso (baseLabel R U)


@[reassoc]
theorem scalar_unit :
    (t.scalar B lit).app _ _ (t.match_nominal B.k) ≫ (unitTile R U B).hom =
      (unitTile R U B).hom ≫ (reps _).map t.mascot := by
  rw [unitTile, Iso.trans_hom, scalar_tile'_assoc t B lit
    (Slope.match_rect_iff.mp (t.match_nominal B.k)) .base .base winBase winBase t.matches_base,
    Functor.mapIso_hom,Category.assoc, ← Functor.map_comp, wire_baseLabel,Functor.map_comp]

end

end BSD.P3.Mask.Test

end OAI.NumberTheory.BirchSwinnertonDyer
