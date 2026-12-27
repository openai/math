module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.Atelier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Movie


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4 P2 Log Capture Germ Plane Short ShelfSpot

/-! ## Sensor display -/

section
variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

lemma show_slide {P : Ctrl b.u Pole} {s t : Ctrl b.u ℝ} {z : Cut (Ctrl b.u ℝ)}
    (w : α → Wrd Unit) (h : Germ.Aligned P s t z) (k : Sonde R b B) :
    showWire R B w h k = k.sense.slide (w k.i) (s k.i) (t k.i) (P k.i) (sensorCut k z) := by
  change k.sense.apply.map
    (((ShelfSpot.step R B (rd () (poleTw P) z)).on k (w k.i)).arrow) ≫ (lens k.sense (w k.i)
      (h.filed k) (sensorTw P k) (sensorPanel z k)).hom = _
  erw [QSlot.Step.arrow,QSlot.Step.hom_eq_cut]
  rfl

lemma snap_ap_send {x} (u : Rig (saw R b B ⋙ scrub R b B) x)
    {a c : House R b B}
    (p : RepBy u.rep a) (f : u.rep ⟶ (reps _).obj c) :
    (House.observations R b B).map (p.send (.refl c) f) =
      (snap a).ap u p.iso.inv ≫ u.ap (snap c) f := by
  rw [← snap_ap, ← Rig.ap_comp, RepBy.send]
  simp

end

namespace Atelier
variable {C : Context} (t : Atelier C)

abbrev r (a : t.A) (l : t.D) : t.F.Ray := ⟨a,l⟩

abbrev tear (a : t.A) (l : t.D) : Cut t.D :=
  ⟨(l - t.front a)⁺, posPart_nonneg _⟩

lemma aligned (a l) :
    Germ.Aligned (t.F.pole a) (t.r a l).s (t.r a l).t (t.tear a l) where
  aligned := (t.r a l).files.aligned
  eq := by
    rw [iarch_eq,Ray.t,Ray.s, sub_sub_sub_cancel_right]
    rfl

abbrev cup (a l) := t.bill.pane (t.r a l).s (t.r a l).t

abbrev dish (a l) := (ease ..).obj (t.cup a l)

abbrev display (a l) : t.F.E a ⟶ (reps _).obj (t.dish a l) :=
  t.bill.post (t.F.d a) (t.tear a l) ≫ (t.bill.window (t.aligned a l)).hom

variable {a : t.A} (ha : t.Full a) (l : t.D)

abbrev paint := (t.F.repE ha.high).send (.refl _) (t.display a l)

section
variable (k : t.W.Probe)

abbrev fading (a : t.A) := faded (t.bill.wireRig (t.F.d a))

lemma ap_rep :
    (snap _).ap (t.fading a) (t.F.repE ha.high).iso.inv k =
      (look k (l := t.F.light) ha.high).hom := by
  rw [← t.F.viewer_eq k ha.high rfl, Plane.viewer]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp]
  rfl

lemma ap_slide (a) :
    (t.fading a).ap (snap (t.dish a l)) (t.display a l) k =
      (t.r a l).slide k t.P 0 := by
  refine (congrFun (t.bill.ap_display (t.aligned a l)) k).trans ?_
  have e : sensorCut k (t.tear a l) = (t.r a l).cut k :=
    ((t.aligned a l).filed k).eq.trans ((t.r a l).filed k).eq.symm
  rw [show_slide,e]
  rfl

lemma eye_paint :
    (eye k).map ((t.paint ha l).raw k.i) =
      (look k (l := t.F.light) ha.high).hom ≫ (t.r a l).slide k t.P 0 := by
  rw [← ap_rep t ha k, ← ap_slide]
  exact congrFun (snap_ap_send (t.fading a) (t.F.repE ha.high) (t.display a l)) k

end

open Transfer

def tint : RawArrow (t.E a) (t.cup a l).raw :=
  fun i => (silk C).map ((t.paint ha l).raw i)

section
variable (a)

abbrev stone (a l) :=
  C.R.archVP t.b t.W.B
    (Ctrl.reindex id t.b.loose_lin (t.r a l).s)
    (Ctrl.reindex id t.b.loose_lin (t.r a l).t)

lemma cupConcrete : (t.cup a l).IsConcrete := glass_concrete _ _ t.bill.fixed _ _

lemma stoneConcrete : (t.stone a l).IsConcrete := C.R.concrete_archVP ..

variable (j : t.P.obj.ι)

abbrev chip : t.cup a l ⟶ t.stone a l :=
  glassProj _ _ t.bill.fixed _ _ (fun _ => j)

abbrev addChip : t.stone a l ⟶ t.cup a l :=
  glassIncl _ _ t.bill.fixed _ _ (fun _ => j)

def hue : RawArrow (t.cup a l).raw (t.Plain (t.front a) l) :=
  fun i => (silk C).map ((t.chip a l j).raw i) ≫ (silk C).map ((t.r a l).angle.inv.raw i)

def addHue : RawArrow (t.Plain (t.front a) l) (t.cup a l).raw :=
  fun i => (silk C).map ((t.r a l).angle.hom.raw i) ≫ (silk C).map ((t.addChip a l j).raw i)

lemma stampSilk {b : Budget t.I} {M N : House C.R b t.W.B} (f : M ⟶ N)
    (good : C.R.plot.Good t.b (VP.matrices f.raw)) :
    Stamp t.u t.s (fun i => (silk C).map (f.raw i)) :=
  let h := C.R.W.plotA_quick (F := f.raw) good
  ⟨fun i => silk_over (f.over i) Set.Subset.rfl,⟨silk_ordinary h.1,silk_afford (Affordable.subQ h.2)⟩⟩

lemma hue_stamp : Stamp t.u t.s (t.hue a l j) :=
  (t.stampSilk _ ((VP.good_iff_concrete (t.cupConcrete a l)
    (t.stoneConcrete a l) _).mp (t.chip a l j).good)).comp
      (t.stampSilk _ ((t.r a l).angle_good_any t.b t.b.loose_u.symm).2)

lemma addHue_stamp : Stamp t.u t.s (t.addHue a l j) :=
  (t.stampSilk _ ((t.r a l).angle_good_any t.b t.b.loose_u.symm).1).comp
    (t.stampSilk _ ((VP.good_iff_concrete (t.stoneConcrete a l)
      (t.cupConcrete a l) _).mp (t.addChip a l j).good))

lemma total (i) : ∑ j, t.hue a l j i ≫ t.addHue a l j i = 𝟙 _ := by
  have h : ∑ j, (t.chip a l j).raw i ≫ (t.addChip a l j).raw i = 𝟙 _ := Raw.sum_total _
  rw [← (silk C).map_id, ← h,(silk C).map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := ((VP.eval i).mapIso (t.r a l).angle).inv_hom_id
  rw [hue,addHue,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,
    Category.assoc]
  erw [← Category.assoc ((t.r a l).angle.inv.raw i), h,Category.id_comp]

end

lemma paint_chip (j i) :
    (t.paint ha l).raw i ≫ (t.chip a l j).raw i =
      Capstone.read (t.ctrl.valid i) (ha.each i) (l i) j ≫ (t.r a l).angle.hom.raw i := by
  refine C.R.joint_eye ⟨2,Nat.prime_two⟩ _ _ fun n => ?_
  let k : t.W.Probe := (i,⟨2,Nat.prime_two⟩,n)
  refine ((eye k).map_comp _ _).trans ?_
  erw [eye_paint,Category.assoc]
  exact ((t.r a l).view_ink k ha.high j).symm

lemma hue_eq (j i) :
    t.tint ha l i ≫ t.hue a l j i = t.β ha l j i := by
  erw [tint,hue,← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,paint_chip,
    Category.assoc]
  erw [((VP.eval i).mapIso (t.r a l).angle).hom_inv_id, Category.comp_id]

theorem bright (L : t.Loom)
    (h : ∀ a (ha : t.Full a) (l : t.D),
      ∃ m : Meter t.u t.s (t.cup a l).raw,
        Stamp t.u t.s m.run ∧ Stamp t.u t.s m.put ∧
        (L.page ha).Fare m (t.tint ha l) ∧
        (t.w a + t.w a ≤ l - t.front a → (L.page ha).HasRetract m (t.tint ha l))) :
    L.Bright where
  color {a} ha l j := by
    obtain ⟨_,run,_,fare,_⟩ := h a ha l
    refine (fare.stamp.comp (run.comp (t.hue_stamp a l j))).congr fun i => ?_
    rw [Category.assoc,Category.assoc,Meter.id_assoc,hue_eq]
  detector {a} ha l long := by
    obtain ⟨_,_,put,_,back⟩ := h a ha l
    obtain ⟨g,p,e⟩ := back long
    refine ⟨fun j i => t.addHue a l j i ≫ g i, fun j =>
      ((t.addHue_stamp a l j).comp (put.comp p.stamp)).congr (fun i => by rw [Meter.id_assoc,Category.assoc]),
      fun i => ?_⟩
    simp only [← hue_eq, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (t.hue a l _ i), ← Preadditive.sum_comp,total,Category.id_comp,e]

end Atelier
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge
