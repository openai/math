module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk

/-!
# Reindexing wire and pane

For a reindexing of scrolls, the wire and pane representatives
match by the ordinary Step transactions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead.Scroll.Batch

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {S : Scroll C} (f : S.Batch)

abbrev pull : S.W.vp ⥤ f.dst.W.vp := f.step.pullG (.clear _)

abbrev little : S.small ⥤ f.dst.small := VP.pull f.r f.linLe.le (fun _ => le_rfl)

theorem pull_wire (P : Width) : f.pull.obj (S.wireVP P) = f.dst.wireVP P := rfl

theorem pull_pane (n : S.Run) (h : ℝ) :
    f.pull.obj (n.paneVP h) = (f.run n).paneVP h := rfl

end BSD.P4.Bead.Scroll.Batch

namespace BSD.P2.RepBy

open SharedCat _root_.CategoryTheory CategoryTheory

universe w
variable {P Q : Type*} [Category.{w} P] [Category.{w} Q]
  [Preadditive P] [Preadditive Q] [HasVectors P] [HasVectors Q]
  [VectorSpan P] [VectorSpan Q]

variable {X : Obj P} {Y : Obj Q} {x : P}

abbrev atVec (r : RepBy X x) (v : Vec x) : Vec X :=
  (Vec.push (reps P) v).ap r.iso.inv

set_option backward.isDefEq.respectTransparency false in
lemma transported_eq
    (F : P ⥤ Q) [F.Additive] [Vec.Push F] [Vec.SpanPush F]
    (i : (Obj.change F).obj X ≅ Y) (r : RepBy X x) (s : RepBy Y (F.obj x))
    {t : Set (Vec x)} (ht : Vec.Span t)
    (e : ∀ v ∈ t, (Vec.push (Obj.change F) (atVec r v)).ap i.hom = atVec s (Vec.push F v)) :
    (r.change F).pre i.symm = s := by
  apply RepBy.ext
  apply Iso.ext_inv
  have h := (ht.push F).push (reps Q)
  apply h.ext (h.iso s.iso.symm).spanned
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [pre_iso, change_iso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Vec.ap_comp, ← Obj.vec_change_reps, Vec.push_ap]
  exact (e v hv).trans (congrArg (Vec.ap s.iso.inv) (Obj.vec_change_reps F v).symm)

end BSD.P2.RepBy

namespace BSD.P4.Bead.Scroll.Batch

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {S : Scroll C} (f : S.Batch)

open Scan RepBy

section
variable {X : Room C.R S.W.B S.W.dial} {Y : Room C.R f.dst.W.B f.dst.W.dial}

lemma push_little {A : S.small} (v : Vec A) :
    Vec.push f.pull (Vec.push S.enlarge v) =
      Vec.push f.dst.enlarge (Vec.push f.little v) :=
  rfl

lemma eq_from_pt (u : Txn (Obj.change f.pull) f.step.tm X Y)
    {d d'} (ed : f.step.tm d = d') {A : S.small}
    (r : RepBy ((Γ X).obj d) (S.enlarge.obj A))
    (s : RepBy ((Γ Y).obj d') (f.dst.enlarge.obj (f.little.obj A)))
    (h : ∀ v : Vec A, u.pt (fromSmall r.iso.inv v) =
      fromSmall s.iso.inv (Vec.push f.little v)) :
    (r.change f.pull).pre (u.appTo ed).symm = s := by
  subst d'
  rw [Txn.appTo_rfl]
  apply transported_eq _ _ _ _ ((Vec.span_univ A).push S.enlarge)
  rintro _ ⟨v, _, rfl⟩
  exact Pt.mk_eq_mk.mp (h v)

end

abbrev pass {X : S.W.Tray} {Y : f.dst.W.Tray}
    (hx : X.Solid) (hy : Y.Solid) (e : f.step.MatchTray X Y) :=
  f.step.slotTxnG hx.blank hy.blank e

theorem sheetMatch (P) : f.step.MatchBox (S.sheet 1 P) (f.dst.sheet 1 P) where
  w := rfl
  ps := .refl _
  d := step_twist f.step P

theorem paneMatch (n : S.Run) (P) :
    f.step.MatchBox (n.paneBox 1 P) ((f.run n).paneBox 1 P) where
  w := rfl
  ps := by simpa using f.cut_z n
  d := step_twist f.step P

abbrev transfer :=
  f.step.txnToG (.clear _) (S.valid 1)
    (rfl : f.step.word (fun _ => 1) = fun _ => 1)

theorem sheetTrayMatch : f.step.MatchTray (S.sheetTray 1) (f.dst.sheetTray 1) :=
  (f.sheetMatch 0).toMatchTray

theorem paneTrayMatch (n : S.Run) :
    f.step.MatchTray (n.paneTray 1) ((f.run n).paneTray 1) :=
  (f.paneMatch n 0).toMatchTray

abbrev sheetPass := f.pass (S.sheetSolid _) (f.dst.sheetSolid _) f.sheetTrayMatch
abbrev panePass (n : S.Run) := f.pass (n.paneSolid _) ((f.run n).paneSolid _) (f.paneTrayMatch n)


private abbrev hop (k : f.dst.W.Probe) :=
  f.step.probeTxn k (rfl : f.step.word (fun _ => 1) = fun _ => 1)

private theorem hop_pt (k : f.dst.W.Probe) (x : Pt ((f.step.probe k).sense.X 1)) :
    (f.hop k).pt x = x :=
  Sense.Mirror.eq ((f.step.probe k).sense.grow_self (f.step.probe_sub k) x)

theorem push_transfer (k : f.dst.W.Probe) (x : Pt (S.room 1)) :
    f.dst.testWire k (f.transfer.pt x) = S.testWire (f.step.probe k) x :=
  ((f.step.push_txn (S.valid 1) (f.dst.valid 1) rfl k).pt x).trans (f.hop_pt k _)

theorem transfer_sheet (x : Pt (S.room 1)) :
    f.transfer.pt x = f.sheetPass.pt x := by
  have h := (f.step.slotTxnG_π (S.sheetSolid _).blank
    (f.dst.sheetSolid _).blank f.sheetTrayMatch).pt x
  change (f.transfer.pt x).ap (𝟙 _) = f.sheetPass.pt (x.ap (𝟙 _)) at h
  rw [Pt.ap_id, Pt.ap_id] at h
  exact h

theorem push_sheet (k : f.dst.W.Probe) (x : Pt (S.room 1)) :
    f.dst.testWire k (f.sheetPass.pt x) = S.testWire (f.step.probe k) x :=
  (congrArg (f.dst.testWire k) (f.transfer_sheet x).symm).trans (f.push_transfer k x)

private abbrev hopPane (n : S.Run) (k : f.dst.W.Probe) :=
  f.step.probeSlotTxn (n.paneSolid 1) ((f.run n).paneSolid 1) (f.paneTrayMatch n) k

private theorem push_pane (n : S.Run) (k : f.dst.W.Probe)
    (x : Pt (n.paneTray 1).slot) :
    (f.run n).testPane k ((f.panePass n).pt x) =
      (f.hopPane n k).pt (n.testPane (f.step.probe k) x) :=
  (f.step.push_slotTxn (n.paneSolid 1) ((f.run n).paneSolid 1) (f.paneTrayMatch n) k).pt x

variable {P : Width} {h : ℝ}

private theorem push_fp (n : S.Run) (k : f.dst.W.Probe) (he : P infinity = h)
    (v : Vec (n.smallPane h)) :
    (f.hopPane n k).pt ((f.step.probe k).sense.breeze.fp (pane h (n.j (f.step.probe k).i))
      (totalPole P) (n.cut (f.step.probe k)) (n.sample (h := h) (f.step.probe k) v)) =
      k.sense.breeze.fp (pane h ((f.run n).j k.i)) (totalPole P) ((f.run n).cut k)
        ((f.run n).sample (h := h) k (Vec.push f.little v)) := by
  have hh := @Through.txn_fp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (f.step.probe k).sense.breeze (f.hop k) _ _ _ _ _ _ _ _
    (inferInstance : Vec.Push (Obj.toReps (f.step.probe k).sense.breezeOver))
    (inferInstance : Vec.Push (Obj.change (f.step.probePull k))) _
    (inferInstance : Vec.Push (Obj.toReps k.sense.breezeOver)) _ k.sense.breeze
    (fun _ _ => f.hop_pt k _) (n.filed he (f.step.probe k)) ((f.run n).filed he k)
    (f.step.descends_probe (n.paneSolid 1) ((f.run n).paneSolid 1) (f.paneTrayMatch n) k)
    (n.sample (h := h) (f.step.probe k) v)
  exact hh

theorem sheetPass_wire (hp : nominal C ≤ P) (v : Vec (S.smallWire P)) :
    f.sheetPass.pt (S.wirePt hp v) = f.dst.wirePt hp (Vec.push f.little v) := by
  refine f.dst.eq_testWire (step_twist f.step P) (fun k => ?_)
  exact (f.push_sheet k (S.wirePt hp v)).trans
    ((S.test_wire' hp (f.step.probe k) v).trans
      (f.dst.test_wire' hp k (Vec.push f.little v)).symm)

theorem panePass_pt (n : S.Run) (he : P infinity = h) (v : Vec (n.smallPane h)) :
    (f.panePass n).pt (n.pt he v) = (f.run n).pt he (Vec.push f.little v) := by
  refine (f.run n).eq_testPane (step_twist f.step P) (fun k => ?_)
  rewrite [f.push_pane, n.paneTest, (f.run n).paneTest]
  exact f.push_fp n k he v

theorem stepRep_wire (hp : nominal C ≤ P) :
    f.step.stepRep (S.sheetSolid 1).blank (f.dst.sheetSolid 1).blank
      (f.sheetMatch P) (S.wireRep hp) = f.dst.wireRep hp :=
  f.eq_from_pt f.sheetPass (step_twist f.step P)
    (A := S.smallWire P) (S.wireRep hp) (f.dst.wireRep hp) (f.sheetPass_wire hp)

theorem stepRep_pane (n : S.Run) (he : P infinity = h) :
    f.step.stepRep (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank
      (f.paneMatch n P) (n.paneRep he) = (f.run n).paneRep he :=
  f.eq_from_pt (f.panePass n) (step_twist f.step P)
    (A := n.smallPane h) (n.paneRep he) ((f.run n).paneRep he) (f.panePass_pt n he)

theorem wire_along (hp : nominal C ≤ P) :
    (S.wireRep hp).Along f.pull (f.dst.wireRep hp)
      (f.step.skip (S.sheetSolid 1).blank (f.dst.sheetSolid 1).blank (f.sheetMatch P)) :=
  (f.stepRep_wire hp) ▸
    f.step.along_step (S.sheetSolid 1).blank (f.dst.sheetSolid 1).blank (f.sheetMatch P) _

theorem pane_along (n : S.Run) (he : P infinity = h) :
    (n.paneRep he).Along f.pull ((f.run n).paneRep he)
      (f.step.skip (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank (f.paneMatch n P)) :=
  (f.stepRep_pane n he) ▸
    f.step.along_step (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank (f.paneMatch n P) _

end BSD.P4.Bead.Scroll.Batch

end OAI.NumberTheory.BirchSwinnertonDyer
