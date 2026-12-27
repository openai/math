module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PaintUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Captured
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Chord

/-! ## Picture -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Token
variable {w ps n} (x : h.Token u w ps n)

abbrev pic := (h.ink u).f.obj x.obj

abbrev pose : RepAt ((h.ink u).slot w ps) (h.tm u n) x.pic :=
  (h.ink u).rep x.rep

lemma pic_inc {m} (y : h.Token u w ps m) (l : n ≤ m) :
    x.pose.send y.pose
      ((Γ ((h.ink u).slot w ps)).map (homOfLE ((h.tm u).monotone l))) =
      (h.ink u).f.map (x.inc y l) :=
  Txn.viaTxn_send _ _ _ _ (((h.ink u).txn w ps).naturality _)

lemma pic_proj (x : h.Token u w [] n) (y : h.Token u w ps n) :
    x.pose.send y.pose
      ((Γmap (QSlot.π ((h.ink u).pa w) ps)).app _) =
      (h.ink u).f.map (x.proj y) :=
  Txn.viaTxn_send _ _ _ _ ((h.ink u).txn_π _)

abbrev slide (x : h.Token u w [] n) (r : J → I) (hr : Lin v (u ∘ r)) :=
  ((h.inkAlong r hr).model x.valid (h.step_word r hr w)).repIsoTo
    (h.step_tm r hr n) x.pose (x.pull r hr).pose

end Token

end BSD.P4.Context.Covers
end

/-! ## InkCalc -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open P3.Vol

variable (h u)

abbrev snap (X : (h.wx u).vp) :
    (h.wx u).arch.Snap ((h.wx u).album.obj X) ((h.ink u).f.obj X) :=
  (h.wx u).arch.snap _

variable {u}

lemma ink_send {X Y : (h.wx u).vp} (f : X ⟶ Y) :
    (h.snap u X).send (h.snap u Y) ((h.wx u).album.map f) = (h.ink u).f.map f :=
  Arch.Snap.snap_send _

lemma along_snap (X : (h.wx u).vp) (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.inkAlong r hr).iso.hom.app X =
      (((h.snap u X).pull (h.step r hr).archPass).cmp
        (h.snap v (((h.step r hr).pullG (.clear _)).obj X))).hom :=
  (h.step r hr).inkAlong_app X

variable {h}
namespace Token
variable {w n} (x : h.Token u w [] n)

lemma slide_eq (r : J → I) (hr : Lin v (u ∘ r)) :
    (x.slide r hr).hom = (h.inkAlong r hr).iso.hom.app x.obj ≫
      (h.ink v).f.map (x.cmp r hr).hom :=
  ((h.inkAlong r hr).model_square ..).repMap_via x.rep (x.pull r hr).rep _

end Token

end BSD.P4.Context.Covers
end

/-! ## Tone -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum P3.Vol

variable (h)

abbrev Look (X : (h.wx u).vp) :=
    (h.wx u).arch.Snap ((h.wx u).album.obj X)

abbrev wiring {X x} (p : h.Look (u := u) X x) :
    Circuit (A := h.base u) X.raw x :=
  fun i => (VP.eval i).mapIso p.iso

abbrev house {X x} (p : h.Look (u := u) X x) : Booth (A := h.base u) X.raw x :=
  board (h.wiring p)

abbrev booth (X : (h.wx u).vp) :=
  h.house (h.snap u X)

lemma fits_look {X Y x y} (p : h.Look (u := u) X x) (q : h.Look (u := u) Y y)
    (f : X ⟶ Y) :
    Fits (h.house p) (h.house q) f.raw (p.send q ((h.wx u).album.map f)) :=
  fits_board (h.wiring p) (h.wiring q) f.raw (p.send q ((h.wx u).album.map f)) (p.send_mat q ((h.wx u).album.map f))

lemma fits {X Y : (h.wx u).vp} (f : X ⟶ Y) :
    Fits (h.booth X) (h.booth Y) f.raw ((h.ink u).f.map f) := by
  rw [← ink_send]
  exact h.fits_look (h.snap u X) (h.snap u Y) f

variable (r : J → I) (hr : Lin v (u ∘ r))

abbrev rear (X : (h.wx u).vp) :
    h.Look (((h.step r hr).pullG (.clear _)).obj X)
      (((h.change r hr).reindex _).functor.obj ((h.ink u).f.obj X)) :=
  (h.snap u X).pull (h.step r hr).archPass

lemma pull_booth (X) : (h.booth X).pull (h.change r hr) = h.house (h.rear r hr X) := rfl

lemma from_send {X x} (p : h.Look (u := u) X x) {Y} (f : X ⟶ Y) :
    (p.cmp (h.snap u X)).hom ≫ (h.ink u).f.map f =
      p.send (h.snap u Y) ((h.wx u).album.map f) := by
  erw [← ink_send,Arch.Snap.cmp_hom,← Arch.Snap.send_comp,Category.id_comp]

lemma to_send {Y y} (p : h.Look (u := u) Y y) {X} (f : X ⟶ Y) :
    (h.ink u).f.map f ≫ ((h.snap u Y).cmp p).hom =
      (h.snap u X).send p ((h.wx u).album.map f) := by
  erw [← ink_send,Arch.Snap.cmp_hom,← Arch.Snap.send_comp,Category.comp_id]

lemma fits_link (X : (h.wx u).vp) {Y}
    (f : ((h.step r hr).pullG (.clear _)).obj X ⟶ Y) :
    Fits ((h.booth X).pull (h.change r hr)) (h.booth Y) f.raw
      ((h.inkAlong r hr).iso.hom.app X ≫ (h.ink v).f.map f) := by
  erw [along_snap, pull_booth, h.from_send (h.rear r hr X) f]
  exact h.fits_look _ _ f

end BSD.P4.Context.Covers
end

/-! ## Tuning -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum P3.Vol

variable (h u)

abbrev plain := vunit (h.wx u).vp

def plugLook : h.Look (h.plain u) (vunit _) :=
  ⟨(Vec.pushIso (h.wx u).album).symm⟩

lemma push_ink {X : (h.wx u).vp} (v : Vec X) :
    Vec.push (h.ink u).f v =
      Vec.push (h.wx u).arch.realize (Vec.push (h.wx u).album v) := rfl

lemma ink_unit_hom :
    (Vec.pushIso (h.ink u).f).hom = ((h.plugLook u).cmp (h.snap u (h.plain u))).hom := by
  have e := (Vec.push_one (h.ink u).f).symm.trans (h.push_ink u Vec.one)
  rw [← Arch.Snap.snap_sendVec,Vec.push_one] at e
  refine (congrArg Vec.hom e).trans ?_
  rw [Arch.Snap.cmp_hom]
  symm
  apply (Arch.Snap.send_eq ..).mpr
  erw [Arch.Snap.sendVec,Arch.Snap.map_send]
  change (Vec.pushIso _).inv ≫ (𝟙 _) ≫ (Vec.pushIso (h.wx u).album).hom ≫ _ = _
  erw [Category.id_comp,Iso.inv_hom_id_assoc,Category.id_comp]

abbrev unitBooth := h.house (h.plugLook u)

lemma fits_unit {X} (f : X ⟶ h.plain u) :
    Fits (h.booth X) (h.unitBooth u) f.raw
      ((h.ink u).f.map f ≫ (Vec.pushIso (h.ink u).f).inv) := by
  have e : (Vec.pushIso (h.ink u).f).symm = ((h.plugLook u).cmp (h.snap u (h.plain u))).symm :=
    congrArg _ (Iso.ext (h.ink_unit_hom u))
  have a := congrArg Iso.hom e
  rw [Iso.symm_hom] at a
  erw [a,h.to_send (h.plugLook u) f]
  exact h.fits_look _ _ f

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
