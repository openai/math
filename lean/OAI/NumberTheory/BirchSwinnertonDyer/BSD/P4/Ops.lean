module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes

/-!
# The operations on a tree wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log
variable {C : Context}

namespace TreeWire

/-- Compute reading via the common marked slot. -/
def playRead (X : TreeWire C) (v : Place ℚ) (k l : ℝ)
    (a : Wide.Pole (Place ℚ)) : Play C :=
  (PlayG.res C (.clear _)).div (X.readCell v k l a) (PlayG.res C (.clear _))

/-- The three operations. -/
def playOps (X : TreeWire C) : X.shape.Ops where
  inc {a b} _ _ := (X.dressE a).res (X.dressE b)
  read v {k} l {a} _ _ :=
    (X.playRead v k l a).arrow (X.dressE a) (X.dressB v k l)
  tr v {k l k' l'} _ _ := (X.dressB v k l).res (X.dressB v k' l')

end TreeWire

variable {W : WX C} {x : W.WireBox} {X : W.α → TreeWire C}
variable {a b : W.Cap} {k l k' l' : W.Depth}

lemma WX.WireBox.Records.runs_read (h : x.Records X)
    (v : W.Plc) (l) (hk : k ≤ -v.get a) (i) :
    ((X i).playRead (v i) (k i) (l i) (a i)).Runs i (h.valid.read v l hk) := by
  have := h.valid.iso_readB v l hk
  exact PlayG.runs_div (h.addr_read v k l a i) (h.valid.blankR ..)
    (by rw [Valid.read_sup]; exact PlayG.runs_refines (x.refines_readE v k l a) _ _)
    (PlayG.runs_refines (x.refines_readB v k l a) _ _)


lemma WX.WireBox.Records.hit_read (h : x.Records X)
    (v : W.Plc) (l : W.Depth) (hk : k ≤ -v.get a) (i) :
    ((X i).playRead (v i) (k i) (l i) (a i)).Hit ((X i).dressE (a i)).cell
      ((X i).dressB (v i) (k i) (l i)).cell W i :=
  PlayG.hit _ (h.addrE i a) (h.addrB i v k l) (h.valid.blankE a) (h.valid.blankB v k l)
    (h.runs_read v l hk i)

lemma TreeWire.Valid.works_read {X : TreeWire C} (h : X.Valid)
    (v : Place ℚ) {k} (l) {a : Wide.Pole (Place ℚ)} (hk : k ≤ -a v) :
    (X.playRead v k l a).Works (X.dressE a).cell (X.dressB v k l).cell := by
  apply PlayG.works_of_covers _ h.block
  intro W i c
  obtain ⟨x,g⟩ := h.exists_records c
  exact g.hit_read (a := Ctrl.const _ a) (k := Ctrl.const _ k)
    (Places.const _ v) (Ctrl.const _ l) (fun _ => hk) i

namespace WX.WireBox.Records
variable (h : x.Records X)
include h


lemma seesB (v : W.Plc) (k l : W.Depth) (i) :
    (x.boxB v k l).Sees i ((X i).dressB (v i) (k i) (l i)) :=
  (h.capturesB v k l).sees i

lemma send_inc_ops (ab : a ≤ b) (i) (ha : (X i).High (a i)) :
    (h.seesE a i ha).send (h.seesE b i (ha.trans (Wide.deg_mono (ab i))))
      (x.refinesE ab).hom = (X i).playOps.inc ha (ab i) :=
  Box.SeesG.send_res _ _ _

lemma lifts_inc_ops (ha : x.High a) (ab : a ≤ b) :
    (h.capturesE a ha).Lifts (h.capturesE b (ha.trans (Ctrl.deg_mono ab)))
      (x.refinesE ab).hom (fun i => (X i).playOps.inc ((h.high _).mp ha i) (ab i)) :=
  fun i => h.send_inc_ops ab i _

lemma send_tr_ops (v : W.Plc) (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (h.seesB v k l i).send (h.seesB v k' l' i) (x.refinesB v hk hl).hom =
      (X i).playOps.tr (v i) (hk i) (hl i) :=
  Box.SeesG.send_res _ _ _

lemma lifts_tr_ops (v : W.Plc) (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.capturesB v k l).Lifts (h.capturesB v k' l') (x.refinesB v hk hl).hom
      (fun i => (X i).playOps.tr (v i) (hk i) (hl i)) :=
  h.send_tr_ops v hk hl

lemma send_read_ops (v : W.Plc) (l) (hk : k ≤ -v.get a) (i)
    (ha : (X i).High (a i)) :
    (h.seesE a i ha).send (h.seesB v k l i) (h.valid.read v l hk) =
      (X i).playOps.read (v i) (l i) ha (hk i) :=
  ((h.wires i).works_read _ _ (hk i)).arrow _ _ (h.runs_read v l hk i)

lemma lifts_read_ops (v : W.Plc) (l) (ha : x.High a) (hk : k ≤ -v.get a) :
    (h.capturesE a ha).Lifts (h.capturesB v k l) (h.valid.read v l hk)
      (fun i => (X i).playOps.read (v i) (l i) ((h.high _).mp ha i) (hk i)) :=
  fun i => h.send_read_ops v l hk i _

end WX.WireBox.Records
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
