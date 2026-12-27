module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Page
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan.ScanRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn

/-!
# Integral slots with detectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

structure Sheet {C : Context} (W : WX C) where
  ps : List (Cut W.T)
  solid (x : Wrd W.I) : W.station.Slot ps (fun _ => x)

class Airy {C : Context} (W : WX C) : Prop where
  light : W.b.Light

instance {C : Context} {W : WX C} [Subsingleton W.α] : Airy W :=
  ⟨W.b.light_finite⟩

namespace Sheet

variable {C : Context} {W : WX C}

def ofForest [Airy W] (ps) (h : W.Forest false ps) : Sheet W :=
  ⟨ps,fun _ => (W.loose_ord _).slot
    (C.model.valid (Airy.light (W := W)) W.allows (.const ..)) h⟩

variable (p q : Sheet W) (x y : Wrd W.I) (t u : W.T)

abbrev tray (x : Wrd W.I) : W.Tray where
  ps := p.ps
  w _ := x

abbrev page (s : W.Probe) : Page s.sense := ⟨s.cuts W.dial p.ps⟩

abbrev sec (t : W.T) (x : Wrd W.I) : Seen C.R W.b W.B :=
  fun s => (p.page s).sec (s.tw W.dial t) x

abbrev scan (x) := (p.solid x).scan

abbrev rig (t : W.T) (x : Wrd W.I) : Rig (saw ..) (p.sec t x) :=
  (p.scan x).rig t

abbrev Edge := W.station.Restr p.ps q.ps


structure Turn (p : Sheet W) (t) (q : Sheet W) (u) : Prop where
  step (x : Wrd W.I) :
    QSlot.Step (W.station.X fun _ => x) t p.ps u q.ps
  sense (s : W.Probe) :
    (p.page s).Turn (s.tw W.dial t) (q.page s) (s.tw W.dial u)

def read (t : W.T) {x y} (f : ∀ s : W.Probe, (p.page s).slot x ⟶ (p.page s).slot y) :
    p.sec t x ⟶ p.sec t y :=
  fun s => (p.page s).read _ (f s)

variable {p q t u}

lemma Turn.of_stamp (h : QSlot.Stamp t p.ps u q.ps) : p.Turn t q u :=
  ⟨fun _ => h.step,fun _ => .of_stamp (h.map _)⟩

lemma Turn.up (p : Sheet W) (l : t ≤ u) : p.Turn t p u := .of_stamp (.inc l)

lemma Edge.sense (e : p.Edge q) (s : W.Probe) : (p.page s).Edge (q.page s) := e s

lemma Edge.turn (e : p.Edge q) (t : W.T) : p.Turn t q t :=
  ⟨fun x => QSlot.Step.self.mpr ((q.solid x).restr e),fun s => (e.sense s).turn _⟩

lemma Turn.trans {r v} (h : p.Turn t q u) (k : q.Turn u r v) : p.Turn t r v :=
  ⟨fun _ => (h.step _).trans (k.step _),fun _ => (h.sense _).trans (k.sense _)⟩

namespace Turn

variable (h : p.Turn t q u)

def hom (x : Wrd W.I) : p.sec t x ⟶ q.sec u x :=
  fun s => (h.sense s).hom x

def ink (x : Wrd W.I) : (p.rig t x).rep ⟶ (q.rig u x).rep :=
  (sections _ _).map (h.step x).hom

lemma ap_ink (x : Wrd W.I) :
    (p.rig t x).ap (q.rig u x) (h.ink x) = h.hom x := by
  apply ((p.scan x).ap_eq_iff (q.scan x) _ _).mpr
  intro s
  exact (Txn.rel_qslot_move (s.rays_tw W.dial) ((q.scan x).pmSense s).toIsWeak
    (W.station.scan (p.solid x).valid).pm.conc_high (p.solid x).reg
    ((p.solid x).natRel_π s) ((q.solid x).natRel_π s)
    (h.step x).move ((h.sense s).step x).move
    (by rw [(s.tw W.dial).sub_apply])).comm t u (add_sub_cancel ..).le

@[reassoc]
lemma hom_trans {r v} (k : q.Turn u r v) (x : Wrd W.I) :
    h.hom x ≫ k.hom x = (h.trans k).hom x :=
  funext fun s => (h.sense s).hom_trans (k.sense s) _

@[reassoc]
lemma ink_trans {r v} (k : q.Turn u r v) (x : Wrd W.I) :
    h.ink x ≫ k.ink x = (h.trans k).ink x := by
  exact ((sections ..).map_comp (h.step x).hom (k.step x).hom).symm.trans
    (congrArg _ ((h.step x).hom_trans (k.step x)))

end Turn

lemma Turn.lift (h : p.Turn t q u) (x : Wrd W.I) :
    (p.rig t x).Lift (q.rig u x) (h.hom x) :=
  ⟨_,h.ap_ink _⟩

lemma Turn.sensor_mono {x} (h : p.Turn t q u) (m : Mono (h.ink x)) (s : W.Probe) :
    Mono ((h.sense s).hom x) := by
  change Mono (h.hom x s)
  rw [← h.ap_ink]
  change Mono ((Pi.eval _ s).map ((p.rig t x).ap (q.rig u x) (h.ink x)))
  unfold Rig.ap
  infer_instance

lemma Turn.stripe_mono (h : p.Turn t q u) (r : Sheet W)
    (e : QSlot.Stripe t u p.ps q.ps r.ps) (x : Wrd W.I) :
    Mono (h.ink x) := by
  have : Mono (h.step x).hom := (e.ses (r.solid x).reg).mono
  exact inferInstanceAs (Mono ((sections _ _).map (h.step x).hom))

lemma Edge.turn_ink (e : p.Edge q) (t : W.T) (x : Wrd W.I) :
    (e.turn t).ink x = (Γmap ((q.solid x).res e)).app t := by
  unfold Turn.ink
  rw [QSlot.Step.hom_eq_res]
  rfl


variable (p)

/-- A lifted integral operation. -/
abbrev Has (d) {x y : Wrd W.I} (f : WOp x y) :=
  W.station.Has p.ps d (fun _ => f)

variable {p x y}

lemma lift_sendUp {d} {f : WOp x y} (a : p.Has d f)
    (l : t + d ≤ u) :
    (p.rig t x).Lift (p.rig u y) (fun s =>
      (p.page s).sendUp _ _ (f.eval s.sense _) ((a.rel s).fee l)) :=
  ⟨_,((p.scan x).ap_eq_iff (p.scan y) _ _).mpr fun s => (a.rel s).comm t u l⟩

lemma lift_read {f : WOp x y} (a : p.Has 0 f) (t : W.T) :
    (p.rig t x).Lift (p.rig t y) (p.read t fun s =>
      ((f.eval s.sense _).relax (by simpa using (a.rel s).fee (x := 0) (y := 0) (by simp))).nat) :=
  lift_sendUp a (by simp)

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
