module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LegScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.PlainArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

/-!
# Lanterns: wire and pane realizations on a scroll

The characterizing properties specify the effect at every probe.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (S : Scroll C)

/-- Constant-word room. -/
abbrev roomG (g : Glass C.R) (w : Wrd Unit) :=
  S.W.XG g (fun _ => w)

abbrev room (w : Wrd Unit) := S.roomG (.clear _) w

theorem valid (w) : S.W.Valid (fun _ => w) :=
  C.model.valid S.light S.W.allows (.const ..)

/-- Section room box. -/
abbrev sheetTray (w : Wrd Unit) : S.W.Tray := ⟨fun _ => w, []⟩
abbrev sheet (w : Wrd Unit) (P : Width) := (S.sheetTray w).box (S.twist P)

theorem sheetSolid (w) : (S.sheetTray w).Solid :=
  S.W.station.slotNil (S.valid w)

theorem pin_rooted (p : Cut S.W.P) :
    S.W.Rooted false [LegTwist.pinCut () p] [()] :=
  ⟨fun _ => 0, .cons (.mark (.pin p)) (by simp) .nil⟩

theorem pin_forest (p : Cut S.W.P) : S.W.Forest false [LegTwist.pinCut () p] :=
  P2.Rooted.forest (S.pin_rooted p)

namespace Run

variable {S} (n : S.Run)

/-- Room at arch slot. -/
abbrev paneTray (w : Wrd Unit) : S.W.Tray := ⟨fun _ => w, [n.z]⟩
abbrev paneBox (w : Wrd Unit) (P : Width) := (n.paneTray w).box (S.twist P)

theorem paneSolid (w) : (n.paneTray w).Solid :=
  (S.W.loose_ord _).solid (S.valid w) (S.pin_forest n.H)

theorem paneSound (w P) : (n.paneBox w P).Sound :=
  (S.W.loose_ord _).soundG_of_length (S.valid w) (S.pin_forest n.H)
    (by change 1 = Nat.card Unit; simp)

end Run

abbrev scalarScan := S.W.scan (S.valid 1)

private theorem archCut_forest (s t : Ctrl S.b.u ℝ) :
    S.W.Forest false [S.W.dial.cut (Scan.archCut s t)] :=
  S.pin_forest ⟨(t-s)⁺ • Ctrl.const _ Pole.H,
    fun _ => smul_nonneg (posPart_nonneg _) Pole.H_nonneg⟩

attribute [local instance] Vec.pushId in
theorem hasArch : S.scalarScan.HasArch := by
  apply (Plain.hasArch C.R S.b S.W.B).transfer (S := S.scalarScan) S.W.scalar.txn
  · intro k v
    exact (congrArg (S.scalarScan.test k).pt (S.W.scalar.txn_pt v)).trans (S.W.scan_scalar k v)
  · intro s t
    exact ⟨_, (S.W.scalar.rel_π [Scan.archCut s t]).txn⟩
  · intro s t k
    have h := (S.W.loose_ord _).slot (S.valid 1) (S.archCut_forest s t)
    exact S.scalarScan.descends h.reg h.regSense k

theorem mass_nonneg {P} (hp : nominal C ≤ P) : 0 ≤ mass (S.pole P) :=
  map_nonneg _ (le_trans (by rw [S.pole_nominal]; exact fun _ => smul_nonneg C.R.b_pos.le Pole.H_nonneg) (S.pole_mono hp))

variable {P : Width} {h : ℝ}

/-- Representation of the scalar sheet by the wire. -/
def wireRep (hp : nominal C ≤ P) : RepBy (S.sheet 1 P).sec (S.wireVP P) :=
  ⟨(S.hasArch.wire (S.pole P) (S.mass_nonneg hp)).choose.symm⟩

abbrev smallWire (P : Width) := C.R.smallWireVP S.b S.W.B (S.pole P)

def wirePt (hp : nominal C ≤ P) (v : Vec (S.smallWire P)) : Pt (S.room 1) :=
  Scan.fromSmall (d := S.twist P) (S.wireRep hp).iso.inv v

lemma test_wire (hp : nominal C ≤ P) (k : S.W.Probe) (v : Vec (S.smallWire P)) :
    (S.scalarScan.test k).pt (S.wirePt hp v) =
      k.sense.breeze.pt (totalPole P) (k.sampleWire v) :=
  (S.hasArch.wire _ (S.mass_nonneg hp)).choose_spec k v

namespace Run

variable {S} (n : S.Run)

abbrev scan := (n.paneSolid 1).scan
abbrev smallPane (h : ℝ) := C.R.smallArchVP S.b S.W.B (S.start h) (n.stop h)

/-- Representation at arch pin by pane. -/
def paneRep (he : P infinity = h) :
    RepBy (n.paneBox 1 P).sec (n.paneVP h) :=
  ⟨(S.hasArch.arch (n.files he)).choose.symm⟩

def pt (he : P infinity = h) (v : Vec (n.smallPane h)) : Pt (n.paneTray 1).slot :=
  Scan.fromSmall (d := S.twist P) (n.paneRep he).iso.inv v

abbrev cut (k : S.W.Probe) := (k.tw S.W.dial).cut n.z

abbrev sample (k : S.W.Probe) (v : Vec (n.smallPane h)) :
    Vec ((pane h (n.j k.i)).obj (C.R.sWire k.sense.dir)) :=
  k.sampleArch (s := S.start h) (t := n.stop h) v

lemma test_pane (he : P infinity = h) (k : S.W.Probe) (v : Vec (n.smallPane h)) :
    (n.scan.test k).pt (n.pt he v) =
      k.sense.breeze.fp (pane h (n.j k.i)) (totalPole P) (n.cut k) (n.sample (h := h) k v) :=
  (S.hasArch.arch (n.files he)).choose_spec k v

lemma filed (he : P infinity = h) (k : S.W.Probe) :
    (pane h (n.j k.i)).Filed (TMap.ofHom (STw.path k.p)) (totalPole P) (n.cut k) :=
  (n.files he).filed k

end Run

abbrev small := C.R.SmallHouse S.b S.W.B
abbrev enlarge : S.small ⥤ S.W.vp := C.R.enlargeHouse S.b S.W.B

open Scan

variable {X Y : Room C.R S.W.B S.W.dial}
variable {A B : S.small} {d e : S.W.T}
variable (r : RepBy ((Γ X).obj d) (S.enlarge.obj A))
variable (q : RepBy ((Γ Y).obj e) (S.enlarge.obj B))

/-- Vector criterion for a map from small support. -/
lemma rel_small (f : A ⟶ B) {u : (Γ X).obj d ⟶ (Γ Y).obj e}
    (h : ∀ v : Vec A, (fromSmall r.iso.inv v).val.ap u =
      (fromSmall q.iso.inv (v.ap f)).val) :
    r.Rel q u (S.enlarge.map f) := by
  apply (fromSmall_span r.iso.symm).ext (Vec.span_univ B |>.push S.enlarge
    |>.push (reps _) |>.spanned)
  rintro _ ⟨v, rfl⟩
  simp only [Iso.symm_hom, fromSmall] at *
  rw [Vec.ap_comp, h, Vec.ap_comp]
  simp [enlarge]

lemma rel_go {e : S.W.T} (q : RepBy ((Γ X).obj e) (S.enlarge.obj B))
    (f : A ⟶ B)
    (h : ∀ v, fromSmall r.iso.inv v ≤ fromSmall q.iso.inv (v.ap f)) (de : d ≤ e) :
    r.Rel q ((Γ X).go de) (S.enlarge.map f) :=
  S.rel_small r q f (fun v => Pt.val_ap_of_le (h v))

lemma rel_section (q : RepBy ((Γ Y).obj d) (S.enlarge.obj B))
    (f : A ⟶ B) (g : X ⟶ Y)
    (h : ∀ v, (fromSmall r.iso.inv v).ap g = fromSmall q.iso.inv (v.ap f)) :
    r.Rel q ((Γmap g).app d) (S.enlarge.map f) :=
  S.rel_small r q f (fun v => Pt.mk_eq_mk.mp (h v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll
