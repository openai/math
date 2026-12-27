module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
# The captured wires and their splittings

In a window recording a family of wires we have all objects and
maps in the window's category of supported projectives, related
to the local calculations with sections. In particular we get
splittings there whenever the local calculations give exact sequences.
The underlying arrows are the actual raw arrows of the wide systems.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace WX.WireBox.Records

variable {C : Context} {W : WX C} {x y z : W.WireBox} {X Y Z : W.α → TreeWire C}
variable {v : W.Plc} {a b : W.Cap} {k l m k' l' : W.Depth}
variable (hx : x.Records X) (hy : y.Records Y) (hz : z.Records Z)

/-- Captured sections. -/
abbrev E (a : W.Cap) (ha : x.High a) := (hx.capturesE a ha).vp
/-- Captured bands. -/
abbrev B (v : W.Plc) (k l : W.Depth) := (hx.capturesB v k l).vp

/-- Lift of inclusion. -/
@[instance_reducible] def inc (ha : x.High a) (ab : a ≤ b) :
    hx.E a ha ⟶ hx.E b (ha.trans (Ctrl.deg_mono ab)) :=
  (hx.lifts_inc ha ab).hom

/-- Lift of transition. -/
@[instance_reducible] def tr (v : W.Plc) (hk : k' ≤ k) (hl : l' ≤ l) :
    hx.B v k l ⟶ hx.B v k' l' :=
  (hx.lifts_tr v hk hl).hom


/-- Lift of reading. -/
@[instance_reducible] def read (v : W.Plc) (l : W.Depth) (ha : x.High a) (hk : k ≤ -v.get a) :
    hx.E a ha ⟶ hx.B v k l :=
  (hx.lifts_read v l ha hk).hom


lemma splits_band (v : W.Plc) (hk : k ≤ l) (hl : l ≤ m) :
    Wide.Splits (hx.tr v hk le_rfl) (hx.tr v le_rfl hl) :=
  (hx.lifts_tr v hk le_rfl).splits (hx.lifts_tr v le_rfl hl) (hx.valid.ses_band v hk hl)

lemma splits_bump (ha : x.High a) (h : v.Bump a b) :
    Wide.Splits (hx.inc ha h.le) (hx.read v (-v.get a) (ha.trans (Ctrl.deg_mono h.le)) le_rfl) :=
  (hx.lifts_inc ha h.le).splits (hx.lifts_read v _ (ha.trans (Ctrl.deg_mono h.le)) le_rfl) (hx.valid.ses_bump ha h)

lemma detect_isSplitMono (ha : x.Low a) (hb : x.High b) (h : v.Bump a b) :
    IsSplitMono (hx.read v (-v.get a) hb le_rfl) :=
  (hx.lifts_read v _ hb le_rfl).mono.mp (hx.valid.mono_detect ha h)


include hx hy

lemma refines (r : x.Refines y) (i) : (X i).Refines (Y i).toTreeWireData :=
  r.shows hx.toShows hy.toShows i

lemma fits (r : x.Refines y) (i) : ((X i).res (Y i)).Fits 1 :=
  (hx.wires i).res_fits (hy.wires i) (hx.refines hy r i)


lemma send_onE (r : x.Refines y) (ab : a ≤ b) (i)
    (ha : (X i).High (a i)) (hb : (Y i).High (b i)) :
    (hx.seesE a i ha).send (hy.seesE b i hb) ((r.boxE a).trans (y.refinesE ab)).hom =
      ((X i).res (Y i)).onE ha hb ((hx.fits hy r i).le (ab i)) := by
  rw [Box.SeesG.send_res,(hx.wires i).res_onE (hy.wires i) (hx.refines hy r i) ha hb (ab i)]

lemma lifts_onE (r : x.Refines y) (ha : x.High a) (hb : y.High b) (ab : a ≤ b) :
    (hx.capturesE a ha).Lifts (hy.capturesE b hb)
      ((r.boxE a).trans (y.refinesE ab)).hom
      (fun i => ((X i).res (Y i)).onE ((hx.high _).mp ha i) ((hy.high _).mp hb i)
        ((hx.fits hy r i).le (ab i))) :=
  fun i => hx.send_onE hy r ab i _ _

lemma send_app (r : x.Refines y) (v : W.Plc) (k l) (i) :
    (hx.seesB v k l i).send (hy.seesB v k l i) (r.boxB v k l).hom =
      (((X i).res (Y i)).localMap (v i)).app ((hx.fits hy r i _).refl (k i))
        ((hx.fits hy r i _).refl (l i)) := by
  rw [Box.SeesG.send_res,(hx.wires i).res_app (hy.wires i) (hx.refines hy r i)]


lemma lifts_app (r : x.Refines y) (v : W.Plc) (k l : W.Depth) :
    (hx.capturesB v k l).Lifts (hy.capturesB v k l) (r.boxB v k l).hom
      (fun i => (((X i).res (Y i)).localMap (v i)).app
        ((hx.fits hy r i _).refl (k i)) ((hx.fits hy r i _).refl (l i))) :=
  hx.send_app hy r v k l


/-- Lift to captured sections of restriction. -/
@[instance_reducible] def resE (r : x.Refines y)
    (ha : x.High a) (hb : y.High b) (ab : a ≤ b) :
    hx.E a ha ⟶ hy.E b hb :=
  (hx.lifts_onE hy r ha hb ab).hom

/-- Lift to captured bands of restriction. -/
@[instance_reducible] def resB (r : x.Refines y) (v : W.Plc) (k l : W.Depth) :
    hx.B v k l ⟶ hy.B v k l :=
  (hx.lifts_app hy r v k l).hom


lemma splits_segmentE (h : x.Segment y z)
    (hx' : x.High a) (hy' : y.High a) (hz' : z.High a) :
    Wide.Splits (hx.resE hy h.fst hx' hy' le_rfl)
      (hy.resE hz h.snd hy' hz' le_rfl) :=
  (hx.lifts_onE hy h.fst hx' hy' le_rfl).splits (hy.lifts_onE hz h.snd hy' hz' le_rfl)
    ((h.boxE a).ses (hx.valid.soundE hx') (hy.valid.blankE ..) (hz.valid.blankE ..))

lemma splits_segmentB (h : x.Segment y z) (v : W.Plc) (k l : W.Depth) :
    Wide.Splits (hx.resB hy h.fst v k l) (hy.resB hz h.snd v k l) :=
  (hx.lifts_app hy h.fst v k l).splits (hy.lifts_app hz h.snd v k l)
    ((h.boxB ..).ses (hx.valid.band ..) (hy.valid.blankB ..) (hz.valid.blankB ..))

end WX.WireBox.Records
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
