module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Read

/-!
# Viewing a ribbon band

The band viewer through literal sensor slot expressions; formulas
for transition, restriction, and a criterion from general `OnB`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : q.Lays Y)
    (s : W.Probe)

attribute [local irreducible] Γ Γmap

/-- Sensor signature pieces. -/
abbrev sCuts := s.cuts W.dial hx.box.ps

abbrev sTop (a) := s.tw W.dial (hx.top a)

abbrev sMark (v t) := (s.tw W.dial).cut (W.pin p.root v t) :: hx.sCuts s

abbrev bCuts (v k l) := hx.sMark s v (l-k)

abbrev bTop (v : W.Plc) (k) := hx.sTop s (v.single (-k))

abbrev sMarked (v a t) :=
  s.sense.sec (p.word X s.i) (hx.sMark s v t) (hx.sTop s a)

/-- Sensor band sections. -/
abbrev sBand (v k l) :=
  s.sense.sec (p.word X s.i) (hx.bCuts s v k l) (hx.bTop s v k)

lemma solidR (v a t) : (hx.wireBox.boxR v a t).Solid :=
  hx.spokes_mark hx.valid_word v t

lemma solidB (v k l) : (hx.wireBox.boxB v k l).Solid :=
  hx.solidR ..

lemma bandFilm (v k l i) :
    (hx.wireBox.boxB v k l).Film i (((X i).wire C).dressB (v i) (k i) (l i)) :=
  ⟨(hx.records.capturesB v k l).sees i,hx.solidB ..⟩

/-- Band viewer. -/
abbrev bandChart (v k l) :
    Viewer s.forget (hx.sBand s v k l)
      (s.raw.obj ((((X s.i).wide C).band (v s.i)).B (k s.i) (l s.i))) :=
  (hx.bandFilm v k l s.i).chart s

section Transition

variable (v : W.Plc) {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l)
include hk hl

lemma trStep :
    s.sense.Step (hx.bCuts s v k l) (hx.bTop s v k)
      (hx.bCuts s v k' l') (hx.bTop s v k') :=
  (hx.wireBox.refinesB v hk hl).towards s

lemma peer_tr :
    (hx.bandChart s v k l).peer (hx.bandChart s v k' l')
      ((hx.trStep s v hk hl).sec (p.word X s.i)) =
        s.raw.map ((((X s.i).wide C).band (v s.i)).tr (hk s.i) (hl s.i)) :=
  ((hx.bandFilm ..).peer_mail s (hx.bandFilm ..)
    (hx.wireBox.refinesB v hk hl)).trans
      (congrArg s.raw.map (((X s.i).wire C).tr_res _ (hk s.i) (hl s.i)).symm)

end Transition

section Restrict

variable (one : Subsingleton W.α) (h : (X s.i).Restrict (Y s.i))

include hx hy one h

lemma wireRestrict : hx.wireBox.Refines hy.wireBox :=
  .of_shows one hx.records.toShows hy.records.toShows
    (h.refines (hx.valid s.i) (hy.valid s.i))

lemma wireRestrict_w : p.word X = q.word Y :=
  (hx.wireRestrict hy s one h).base.w

lemma resStep (v k l) :
    s.sense.Step (hx.bCuts s v k l) (hx.bTop s v k)
      (hy.bCuts s v k l) (hy.bTop s v k) :=
  ((hx.wireRestrict hy s one h).boxB v k l).towards s

lemma peer_res (v : W.Plc) (k l : W.Depth)
    (al : ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).Allows (k s.i) (k s.i))
    (ah : ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).Allows (l s.i) (l s.i)) :
    (hx.bandChart s v k l).peer (hy.bandChart s v k l)
      ((hx.resStep hy s one h v k l).mail
        (congrFun (hx.wireRestrict_w hy s one h) s.i)) =
      s.raw.map (((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).app al ah) :=
  ((hx.bandFilm ..).peer_mail s (hy.bandFilm ..)
    ((hx.wireRestrict hy s one h).boxB v k l)).trans
      (congrArg s.raw.map (h.res_app (hx.valid s.i) (hy.valid s.i) ..).symm)

end Restrict

variable {hx hy} {v : W.Plc} {k l k' l' : W.Depth}

/-- Tracker criterion: read the band arrow on the sensor. -/
lemma peer_onB {m f}
    (h : hx.records.OnB hy.records v k l k' l' m f)
    {g : hx.sBand s v k l ⟶ hy.sBand s v k' l'}
    (t : Box.Tracks s (hx.solidB ..) (hy.solidB ..) f g) :
    (hx.bandChart s v k l).peer (hy.bandChart s v k' l') g =
      s.raw.map ((m s.i).app (h.start s.i) (h.stop s.i)) :=
  ((hx.bandFilm ..).peer_send s (hy.bandFilm ..) t).trans
    (congrArg s.raw.map (h.lifts s.i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
