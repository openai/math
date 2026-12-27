module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Receiver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtGate

/-!
# Arithmetic draw

We want to draw, in the station's unary room, an arithmetic map of
VP's from the sheet to the arch pin. This uses the wire + arch axiom
for the scan (lanterns).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open Bead (Scroll)
open _root_.CategoryTheory CategoryTheory Log P2 P3 SharedCat Columns BSD.P4.Seed

variable {C : Context} (S : Scroll C)


section

variable {R : Realization} [R.World] {q : Nat.Primes} (s : Sense R q Unit)
variable {D : Pole} {A : Pane arch} {t : STw q Unit} {z : Cut (STw q Unit)}

abbrev sharp (D : Pole) :
    RepBy ((blank s).sec (τ q D) 1)
      (s.breezeOver.obj ((wire s).obj D)) :=
  ⟨(front s D).symm⟩

abbrev bright (h : A.Filed (τ q) D z) :
    RepBy ((⟨[z]⟩ : Page s).sec (τ q D) 1)
      (s.breezeOver.obj (A.obj (wire s))) :=
  ⟨(s.breeze.flashIso h).symm⟩

lemma draw_send (h : A.Filed (τ q) D z) (et : t = τ q D)
    {u : RepBy ((blank s).sec t 1) (s.breezeOver.obj ((wire s).obj D))}
    {v : RepBy ((⟨[z]⟩ : Page s).sec t 1) (s.breezeOver.obj (A.obj (wire s)))}
    (hu : u ≍ sharp s D) (hv : v ≍ bright s h)
    (f : (wire s).obj D ⟶ A.obj (wire s)) :
    u.send v (draw s z et f) = s.breezeOver.map f := by
  subst t
  rw [eq_of_heq hu, eq_of_heq hv]
  exact RepBy.send_back (sharp s D) (bright s h) (s.breezeOver.map f)

end


variable {D : S.W.P} (hw : 0 ≤ mass D)
variable {s t : Ctrl S.b.u ℝ} {z : Cut S.W.T} (h : S.W.dial.FilesArch s t D z)
variable (sz : S.W.station.Slot [z] (fun _ => 1))

abbrev wide := S.W.dial.axis

lemma tw (D : S.W.P) (k : S.W.Probe) :
    k.tw S.W.dial (wide S D) = τ k.p (D k.i) :=
  k.tw_unary ..

variable {S}

abbrev aerial (hw : 0 ≤ mass D) : Addr (S.W.station.wireRig (S.valid 1) (wide S D)) :=
  ⟨C.R.wireVP S.b S.W.B D, ⟨(S.hasArch.wire D hw).choose.symm⟩⟩

abbrev dish (h : S.W.dial.FilesArch s t D z)
    (sz : S.W.station.Slot [z] (fun _ => 1)) : Addr (sz.rig (wide S D)) :=
  ⟨C.R.archVP S.b S.W.B s t, ⟨(S.hasArch.arch h).choose.symm⟩⟩

lemma aerial_pt (k : S.W.Probe) :
    (aerial hw).pt k ≍ sharp k.sense (D k.i) :=
  S.lampRep_match k (A := C.R.smallWireVP S.b S.W.B D)
    (x := (S.sheetTray 1).box (wide S D)) (S.sheetSolid 1)
    (aerial hw).rep (tw S D k) (sharp k.sense (D k.i)) ((S.hasArch.wire D hw).choose_spec k)

lemma dish_pt (k : S.W.Probe) :
    (dish h sz).pt k ≍ bright k.sense (h.filed k) :=
  S.lampRep_match k (A := C.R.smallArchVP S.b S.W.B s t)
    (x := (⟨fun _ => 1, [z]⟩ : S.W.Tray).box (wide S D)) sz
    (dish h sz).rep (tw S D k) (bright k.sense (h.filed k)) ((S.hasArch.arch h).choose_spec k)


abbrev dir (S : Scroll C) (i : S.α) := realAxis ((S.W.B i).k ())

abbrev PathRaw (S : Scroll C) (s t : Ctrl S.b.u ℝ) (D : S.W.P) :=
  ∀ i, (C.R.sWire (dir S i)).obj (D i) ⟶
    (archBand (s i) (t i)).obj (C.R.sWire (dir S i))

def drawWide (z : Cut S.W.T) (f : PathRaw S s t D) :
    Bare C.R S.W.B S.W.dial (fun _ => 1) (wide S D) ⟶
      cabin C.R S.W.B S.W.dial [z] (fun _ => 1) (wide S D) :=
  fun k => draw k.sense ((k.tw S.W.dial).cut z) (A := archBand (s k.i) (t k.i)) (tw S D k) (f k.i)

include h hw in
lemma lift_draw {f : PathRaw S s t D} (ok : C.R.plot.GoodOver S.b f) :
    (S.W.station.wireRig (S.valid 1) (wide S D)).Lift (sz.rig (wide S D)) (drawWide z f) := by
  let a : C.R.smallWireVP S.b S.W.B D ⟶ C.R.smallArchVP S.b S.W.B s t :=
    ⟨fun i => (f i).raw, fun i => (f i).raw_over, (VP.good_iff_concrete
      (C.R.concrete_smallWireVP S.b S.W.B D)
      (C.R.concrete_smallWireVP S.b S.W.B (s.τArch t)) _).mpr ok⟩
  refine (Addr.lift_iff (aerial hw) (dish h sz) _).mpr ⟨S.enlarge.map a, fun k => ?_⟩
  exact draw_send k.sense (h.filed k) (tw S D k) (aerial_pt hw k) (dish_pt h sz k) (f k.i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
