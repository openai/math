module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso

/-!
# Arithmetic comparison of unary markers

* `Boot.lIso_viewer`: the Betti reader matches the marker rig with the
  archimedean band rig (film) built on amplified concrete bands.
* `viewer_trim`: shortening corresponds to crop.
* `viewer_score`: differential corresponds to integral matrix action.
* `image_showWire`: wire reading followed by viewer has image the plate.
* `lift_play`: Raw band arrows lift given support and plot bounds.

This compares after passing from `Seen` to `Ent`, faithful on represented
objects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P3 P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {P : Ctrl b.u Pole} {s t : Ctrl b.u ℝ} {z : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

section
variable {I : Type} {D : α → AxBlock ℝ I}

abbrev faded {X : Seen R b D} (u : Rig (saw R b D) X) := u.after (scrub R b D)

def snap (X : House R b D) :
    Rig (saw R b D ⋙ scrub R b D) ((House.observations R b D).obj X) :=
  ⟨(reps _).obj X, (House.compare R b D).symm.app X⟩

lemma snap_ap {X Y : House R b D} (f : X ⟶ Y) :
    (snap X).ap (snap Y) ((reps _).map f) = (House.observations R b D).map f :=
  (Rig.ap_eq_iff ..).mpr ((House.compare R b D).inv.naturality f)

lemma snap_lift {X Y : House R b D} (f : X ⟶ Y) :
    (snap X).Lift (snap Y) ((House.observations R b D).map f) :=
  ⟨_, snap_ap f⟩

lemma snap_compare (X : House R b D) :
    (snap X).LIso (faded (Rig.taut (saw R b D) ((reps _).obj X)))
      ((House.compare R b D).app X) := by
  refine .of_iso (.refl _) ((Rig.ap_eq_iff ..).mpr ?_)
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((scrub R b D).map_id _).trans (((House.compare R b D).app X).inv_hom_id).symm

end

lemma Fixed.room (hw : Fixed w) : b.HasRoom (fun i => (w i).ι) := by
  obtain ⟨m,h⟩ := hw
  rw [show (fun i => (w i).ι) = fun _ => m from funext h]
  exact b.room _

section
variable (R B) (hw : Fixed w) (s t : Ctrl b.u ℝ)

abbrev glass : House R b B :=
  (VP.total hw.room).obj ((VP.fan _).obj (R.archVP b B s t))

lemma glass_raw (a) :
    (glass R B hw s t).raw a = R.archL ((B a).k ()) (w a).ι (s a) (t a) := rfl

lemma glass_concrete : (glass R B hw s t).IsConcrete := by
  apply VP.IsConcrete.total
  rfl

def glassProj (i : ∀ a, (w a).ι) :
    glass R B hw s t ⟶ R.archVP b B s t :=
  (VP.reindex (fun a => (⟨a,i a⟩ : Σ a, (w a).ι))).map
    (VP.batchProj hw.room ((VP.fan _).obj (R.archVP b B s t)))

def glassIncl (i : ∀ a, (w a).ι) :
    R.archVP b B s t ⟶ glass R B hw s t :=
  (VP.reindex (fun a => (⟨a,i a⟩ : Σ a, (w a).ι))).map
    (VP.batchIncl hw.room ((VP.fan _).obj (R.archVP b B s t)))

end

/-! ## Viewer -/

section
variable (R B w) (s t : Ctrl b.u ℝ)

abbrev film : Ent R α :=
  fun k =>
  let k : Sonde R b B := k
  k.sense.eyeL (w k.i).ι (s k.i) (t k.i)

abbrev lamp : Ent R α :=
  (House.observations R b B).obj (R.archVP b B s t)

def shine (i : ∀ a, (w a).ι) :
    film R B w s t ⟶ lamp R B s t :=
  fun k =>
  let k : Sonde R b B := k
  k.sense.eyeProj _ _ _ (i k.i)

def catchRay (i : ∀ a, (w a).ι) :
    lamp R B s t ⟶ film R B w s t :=
  fun k =>
  let k : Sonde R b B := k
  k.sense.eyeIncl _ _ _ (i k.i)

lemma film_total {J : Type} [Fintype J] (e : ∀ a, J ≃ (w a).ι) :
    ∑ j, shine R B w s t (fun a => e a j) ≫ catchRay R B w s t (fun a => e a j) = 𝟙 _ := by
  funext k
  rw [Finset.sum_apply]
  let k : Sonde R b B := k
  exact ((e k.i).sum_comp (fun i => k.sense.eyeProj _ (s k.i) (t k.i) i ≫
    k.sense.eyeIncl _ _ _ i)).trans (k.sense.eye_total ..)

variable {w} (hw : Fixed w)

abbrev filmRig :
    Rig (saw R b B ⋙ scrub R b B) (film R B w s t) :=
  snap (glass R B hw s t)

lemma lift_shine (i : ∀ a, (w a).ι) :
    (filmRig R B s t hw).Lift (snap (R.archVP b B s t)) (shine R B w s t i) :=
  snap_lift (glassProj R B hw s t i)

lemma lift_catch (i : ∀ a, (w a).ι) :
    (snap (R.archVP b B s t)).Lift (filmRig R B s t hw) (catchRay R B w s t i) :=
  snap_lift (glassIncl R B hw s t i)

end

/-! Repack the reader at a possibly differently expressed
sensor twist and cut, to reduce repeated defeq costs. -/
section
variable {q : Nat.Primes}
variable (S : Sense R q Unit) (u : Wrd Unit) {a c : ℝ} {D : Pole}
variable {x : STw q Unit} {y : Cut (STw q Unit)} {ps : List (Cut (STw q Unit))}
variable (H : STw.Files q (AP a c) D y) (hx : x = STw.path q D) (hp : ps = [y])

def lens :
    S.apply.obj (QSlot.seat (S.X u) x ps) ≅ S.eyeL u.ι a c :=
  hx.symm.rec (hp.symm.rec (@asIso _ _ _ _ _ (S.isIso_reader u H)))

private def bulb :
    S.watch ((AP a c).obj (R.sWire S.dir)) ⟶ S.apply.obj (QSlot.seat (S.X 1) x ps) :=
  hx.symm.rec (hp.symm.rec (S.lit _ _ _))

private lemma lens_proj (i : u.ι)
    (r : S.Vote ps x x (WOp.readRow u i 0)) :
    (lens S u H hx hp).hom ≫ S.eyeProj _ a c i ≫ bulb S hx hp =
      S.apply.map r.arrow := by
  subst x ps
  exact S.reader_row_zero u H i

private lemma lens_image (j : QSlot.Step (S.X u) x [] x ps) :
    imageSubobject (S.apply.map j.arrow ≫ (lens S u H hx hp).hom) =
      imageSubobject (S.slide u a c D y) := by
  subst x ps
  unfold QSlot.Step.arrow
  rw [QSlot.Step.hom_eq_cut]
  rfl

private lemma lens_crop {c' : ℝ} {y' : Cut (STw q Unit)}
    (H' : STw.Files q (AP a c') D y') {ps' : List (Cut (STw q Unit))}
    (hp' : ps' = [y']) (l : y' ≤ y) (j : QSlot.Step (S.X u) x ps x ps') :
    (lens S u H hx hp).hom ≫
      S.beam _ (Pane.crop (.infinite ()) _ a c a c') =
    S.apply.map j.arrow ≫ (lens S u H' hx hp').hom := by
  subst x ps ps'
  rw [Pane.crop_move _ (R.binary_sWire _) le_rfl, QSlot.Step.arrow, j.hom_eq_shrink l]
  exact S.reader_shrink u H H' l

private lemma lens_chord (f : u.coeff ⟶ u.coeff)
    (hf : S.Rings u u f.matrix)
    (r : S.Vote ps x x (WAtom.coeff u u f.matrix).op) :
    (lens S u H hx hp).hom ≫ S.beamInt (x := u) a c f.matrix =
      S.apply.map r.arrow ≫ (lens S u H hx hp).hom := by
  subst x ps
  exact S.reader_chord (w := u) (x := u) f hf H
end

section
variable (P z)
omit [R.World] in
lemma sensorTw (k : Sonde R b B) : plate k (poleTw P) = STw.path k.p (P k.i) := rfl

omit [R.World] in
lemma sensorPanel (k : Sonde R b B) : (pinPanel z).on k = [sensorCut k z] := rfl
end

section
variable (R B w) (h : Aligned P s t z)

abbrev FrameEnt (x : OTb b Unit) (z : Cut (Ctrl b.u ℝ)) :=
  (scrub R b B).obj (Pin R B w x z)

/-- The arithmetic reader. -/
def viewer :
    FrameEnt R B w (poleTw P) z ≅ film R B w s t :=
  Pi.isoMk fun k =>
    let k : Sonde R b B := k
    lens k.sense (w k.i) (h.filed k) (sensorTw P k) (sensorPanel z k)

abbrev ignite :
    lamp R B s t ≅ FrameEnt R B (fun _ => 1) (poleTw P) z :=
  (House.compare R b B).app (R.archVP b B s t) ≪≫
    (scrub R b B).mapIso (scalarFlash R B h)

@[reassoc]
lemma viewer_shine (i : ∀ a, (w a).ι) :
    (viewer R B w h).hom ≫ shine R B w s t i ≫ (ignite R B h).hom =
      (scrub R b B).map (row R B (poleTw P) z i) := by
  funext k
  let k : Sonde R b B := k
  exact lens_proj k.sense (w k.i) (h.filed k) (sensorTw P k) (sensorPanel z k) (i k.i)
    (((pinOpen R B z).vote (pick i) (poleTw P)).on k)

end

lemma Boot.lIso_ignite (p : Boot C b B (fun _ => 1)) (h : Aligned P s t z) :
    (snap (R.archVP b B s t)).LIso (faded (p.seatRig (poleTw P) z)) (ignite R B h) :=
  (snap_compare _).trans ((p.lIso_flash h).after _)

lemma Boot.lIso_viewer (hw : Fixed w) (p : Boot C b B w) (h : Aligned P s t z) :
    (faded (p.rig (poleTw P) z)).LIso (filmRig R B s t hw) (viewer R B w h) := by
  obtain ⟨J,⟨e⟩⟩ := hw.labels
  constructor
  · rw [← Category.comp_id (viewer R B w h).hom, ← film_total R B w s t e,
      Preadditive.comp_sum]
    refine Rig.lift_fin_sum _ fun _ _ => ?_
    rw [show catchRay R B w s t _ = (ignite R B h).hom ≫
      (ignite R B h).inv ≫ catchRay R B w s t _ from (Iso.hom_inv_id_assoc ..).symm,
      viewer_shine_assoc]
    exact ((p.lift_row _ _ _).after _).comp
      ((p.one.lIso_ignite h).inv.comp (lift_catch R B s t hw _))
  · have E := ((scrub R b B).map_sum _ _).symm.trans
      (congrArg (scrub R b B).map (row_total R B (poleTw P) z e))
    rw [(scrub R b B).map_id] at E
    rw [← Category.comp_id (viewer R B w h).inv, ← E, Preadditive.comp_sum]
    refine Rig.lift_fin_sum _ fun _ _ => ?_
    rw [Functor.map_comp, ← viewer_shine R B w h, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc]
    exact (lift_shine R B s t hw _).comp
      ((p.one.lIso_ignite h).hom.comp ((p.lift_column ..).after _))

section
variable (R B w) (h : Aligned P s t z)

def showWire :
    (scrub R b B).obj (Wire R B w (poleTw P)) ⟶ film R B w s t :=
  (scrub R b B).map (read R B w (poleTw P) z) ≫ (viewer R B w h).hom

lemma image_showWire (k : Sonde R b B) :
    imageSubobject (showWire R B w h k) =
      R.plate ((B k.i).k ()) (w k.i) (P k.i) (s k.i) (t k.i) k.p k.n := by
  refine (lens_image k.sense (w k.i) (h.filed k) (sensorTw P k) (sensorPanel z k)
    ((step R B (rd () (poleTw P) z)).on k _)).trans ?_
  exact (R.plate_read (B k.i) k.p k.n (w k.i) (h.filed k)).symm

end

section

variable (R) in
abbrev project : (α → Raw R.A) ⥤ Ent R α :=
  Functor.pi' fun i => Pi.eval _ i.1 ⋙ R.eye i.2.1 i.2.2

variable (R B w)
abbrev filmRaw (s t : Ctrl b.u ℝ) : α → Raw R.A :=
  fun i => R.archL ((B i).k ()) (w i).ι (s i) (t i)

variable (s t) (s' t' : Ctrl b.u ℝ)

abbrev trimFilm : filmRaw R B w s t ⟶ filmRaw R B w s' t' :=
  fun _ => R.cropL ..

abbrev scoreFilm (δ : MatrixFamily w) :
    filmRaw R B w s t ⟶ filmRaw R B w s t :=
  fun i => R.archInt _ _ _ (δ i)

variable {R B w s t s' t'} {v : α → Wrd Unit}

/-- Raw movie. -/
abbrev play (f : filmRaw R B w s t ⟶ filmRaw R B v s' t') :
    film R B w s t ⟶ film R B v s' t' :=
  (project R).map f

lemma lift_play (hw : Fixed w) (hv : Fixed v)
    {f : filmRaw R B w s t ⟶ filmRaw R B v s' t'}
    (supp : ∀ i, (f i).over (R.live (B i).s)) (good : R.plot.Good b (fun i => (f i).matrix)) :
    (filmRig R B s t hw).Lift (filmRig R B s' t' hv) (play f) :=
  snap_lift (X := glass R B hw s t) (Y := glass R B hv s' t') ⟨f,supp,
    (VP.good_iff_concrete (glass_concrete ..) (glass_concrete ..) _).mpr good⟩

end

omit [R.World] in
lemma sensorCut_mono (k : Sonde R b B) {y : Cut (Ctrl b.u ℝ)} (l : y ≤ z) :
    sensorCut k y ≤ sensorCut k z :=
  (k.tw (.ord b Unit)).lin.monotone' (show (iarch () y).val ≤ _ from iarch_mono () l)

section
variable (R B w)
variable {y : Cut (Ctrl b.u ℝ)} {t' : Ctrl b.u ℝ}

@[reassoc]
lemma viewer_trim (h : Aligned P s t z) (h' : Aligned P s t' y) (l : y ≤ z) :
    (viewer R B w h).hom ≫ play (trimFilm R B w s t s t') =
      (scrub R b B).map (snip R B w (poleTw P) l) ≫ (viewer R B w h').hom := by
  funext k
  let k : Sonde R b B := k
  exact lens_crop k.sense (w k.i) (h.filed k) (sensorTw P k) (sensorPanel z k)
    (h'.filed k) (sensorPanel y k) (sensorCut_mono k l)
    ((step R B (short () (poleTw P) l)).on k _)

@[reassoc]
lemma viewer_score (h : Aligned P s t z) (d : Baton w) :
    (viewer R B w h).hom ≫ play (scoreFilm R B w s t d.δ) =
      (scrub R b B).map (d.onPin R B (poleTw P) z) ≫ (viewer R B w h).hom := by
  funext k
  let k : Sonde R b B := k
  let f : (w k.i).coeff ⟶ (w k.i).coeff := ⟨d.δ k.i,d.commute k.i⟩
  exact lens_chord k.sense (w k.i) (h.filed k) (sensorTw P k) (sensorPanel z k)
    f ((d.avail k.i).ready k.sense) (((openOn_empty R B _).vote d.brush (poleTw P)).on k)

end

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
