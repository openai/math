module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsReindex

/-!
# Transport setup

Our goal: each trip (single letter, positive sign) is `Good` in a
full model on a light allowed plot. We can fix a valid right load
and show it then lifts on the track. This file sets up these notions
and gluing from covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory P2 SharedCat BSD.Bound Log

variable {α β I : Type} {b : Budget α}

/-- A transport request (positive letter `A` across the track `y → x`). -/
structure Trip (b : Budget α) (I : Type) extends Track b I where
  A : Primary
  c : α → ℝ
  d : α → ℝ
  lc : Lin b.u c
  ld : Lin b.u d
  forward (i : α) : Forward (e.val i) (c i) (d i)
  atX : Bool
  P : Ctrl b.u Pole
  pays (i : α) : Pays A (e.val i) atX (P i)

namespace Trip

variable (t : Trip b I)

def payee := if t.atX then t.x else t.y

def fee : OTb b I := Twist.unary t.payee t.P

lemma fee_nonneg : 0 ≤ t.fee :=
  Twist.unary_nonneg _ (fun i => (t.pays i).nonneg)

@[instance_reducible] def src (i : α) := Wrd.ins (.plus t.A) t.y (t.d i)
@[instance_reducible] def tgt (i : α) := Wrd.ins (.plus t.A) t.x (t.c i)


def op (i : α) : WOp (t.src i) (t.tgt i) :=
  .tranSign (.plus t.A) t.x t.y (t.c i) (t.d i) (t.e.atIndex i) t.atX (t.P i)

variable (w : α → Wrd I)

abbrev srcW := fun i => t.src i * w i
abbrev tgtW := fun i => t.tgt i * w i
def opW (i : α) : WOp (t.srcW w i) (t.tgtW w i) := (t.op i).right (w i)

lemma single (i) : (t.op i).Single (t.gate.key i) := by
  simp [op,WOp.Single, WOp.keys_tranSign_plus, Track.gate]

lemma avail (i) : (t.op i).Avail :=
  WOp.tranSign_avail t.ne (t.forward i) (t.pays i)

lemma cost (i) : (t.op i).cost ≤ (Dial.ord b I).eval i t.fee := by
  simp [op, fee, payee]
  exact le_rfl

lemma mat_opW (i p l) :
    (t.opW w i).mat p l = Matrix.kronecker (t.A.obj.act p (l t.x / l t.y)) 1 := by
  simp [opW, op]

@[simps!] def pull (r : β → α) : Trip (b.comp r) I where
  toTrack := t.toTrack.pull r
  A := t.A
  c := t.c ∘ r
  d := t.d ∘ r
  lc := t.lc.comp _
  ld := t.ld.comp _
  atX := t.atX
  P := Ctrl.reindex r (.refl _) t.P
  pays _ := t.pays _
  forward _ := t.forward _

end Trip


variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

/-- Allowed light plot. -/
structure Permit (M : Model R) (b : Budget α) (B : α → AxBlock ℝ I) : Prop where
  light : b.Light
  allows : ∀ i, M.Allows (B i)

/-- Also a valid load. -/
structure Load (M : Model R) (b : Budget α) (B : α → AxBlock ℝ I) (w : α → Wrd I) : Prop
    extends Permit M b B where
  valid : M.Valid b B w

variable (t : Trip b I) {w : α → Wrd I}

omit [Finite I] [LinearOrder I] [M.Full] in
lemma Permit.pull (h : Permit M b B) (r : β → α) : Permit M (b.comp r) (B ∘ r) :=
  ⟨h.light.comp r, fun _ => h.allows _⟩

omit [Finite I] [LinearOrder I] [M.Full] in
lemma Load.pull (h : Load M b B w) (r : β → α) : Load M (b.comp r) (B ∘ r) (w ∘ r) :=
  ⟨h.toPermit.pull r, h.valid.comp r⟩

omit [Finite I] [LinearOrder I] in section

lemma Permit.accept (h : Permit M b B) (hw : WrdCtrl b.u w) : M.Valid b B w :=
  M.valid h.light h.allows hw

lemma Permit.src (h : Permit M b B) : M.Valid b B t.src := h.accept (.ins _ _ t.ld)
lemma Permit.tgt (h : Permit M b B) : M.Valid b B t.tgt := h.accept (.ins _ _ t.lc)

lemma Load.srcW (h : Load M b B w) : M.Valid b B (t.srcW w) :=
  (h.src t).mul h.valid

lemma Load.tgtW (h : Load M b B w) : M.Valid b B (t.tgtW w) :=
  (h.tgt t).mul h.valid

end


omit [M.Full] in
lemma Track.slot (t : Track b I) (hw : M.Valid b B w) :
    (M.station b B).Slot t.cuts w :=
  (M.station b B).gate t.wf hw

omit [M.Full] in
lemma Track.marked_slot (t : Track b I) {v} (hv : v ∈ t.ends) (s : Span b)
    (hw : M.Valid b B w) :
    (M.station b B).Slot (t.marked v s) w :=
  (t.safe hv s).slot M.catalog hw

lemma Load.pledge (h : Load M b B w) :
    (M.station b B).Pledge t.cuts t.fee (t.opW w) where
  src := t.slot (h.srcW t)
  tgt := t.slot (h.tgtW t)
  cost i := by rw [Trip.opW, WOp.cost_right]; exact t.cost i
  admits s := by
    change WOp.Admits _ _ (s.cuts (.ord b I) (t.gate.cuts (.ord b I)))
    rw [s.cuts_gate]
    exact ((t.single s.i).right _).admits (((t.avail _).right _).ready _)

namespace Trip

abbrev Carries (t : Trip b I) (M : Model R) (B : α → AxBlock ℝ I) (w : α → Wrd I) :=
  (M.station b B).Has t.cuts t.fee (t.opW w)

abbrev Good (t : Trip b I) (M : Model R) (B : α → AxBlock ℝ I) :=
  (M.station b B).Works t.gate t.fee t.op


lemma good (hb : Permit M b B) (h : ∀ w, Load M b B w → t.Carries M B w) :
    t.Good M B :=
  .mk' t.wf (hb.src t) (hb.tgt t) t.single t.avail (fun w hw => h w ⟨hb,hw⟩)

omit [Finite I] [LinearOrder I] in
lemma pull_fee (r : β → α) :
    (t.pull r).fee = (Twist.reindexMap r (.refl _)) t.fee := by
  symm; exact Twist.reindex_unary ..

omit [M.Full] in
lemma reindex (M : Model R) (B : α → AxBlock ℝ I) (r : β → α) :
    (M.station b B).Reindex r .rfl (M.station (b.comp r) (B ∘ r))
      (Twist.reindexMap r (.refl _)) where
  eval _ _ := rfl
  rays := Twist.reindexMap_rays _ _
  valid h := ModelPlan.Valid.comp h r
  fits hw := ⟨M.reindex hw r .rfl, M.reindex_test hw r .rfl⟩

lemma carries_cover (h : Load M b B w)
    {κ : Type*} [Finite κ] (A : κ → Set α) (hc : ∀ i, ∃ j, i ∈ A j)
    (hr : ∀ j, (t.pull (Subtype.val : A j → α)).Carries M
      (B ∘ Subtype.val) (w ∘ Subtype.val)) :
    t.Carries M B w := by
  apply Station.has_cover A hc (h.pledge t).src (h.pledge t).tgt
  intro j
  apply (reindex M B _).pullHas_gate (k := t.gate)
  exact Station.Has.relax (S := M.station (b.comp _) (B ∘ _)) (hr j)
    (t.pull_fee (Subtype.val : A j → α)).le

end Trip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
