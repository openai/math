module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Seal
public import OAI.NumberTheory.EllipticRank.Bisq.Plate
public import OAI.NumberTheory.EllipticRank.Bisq.Local

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

def tips : Pad z (Chip z.E) := ⟨n.dot,by legal⟩

end Needle

namespace Needle.Cast

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {n : Needle z} (p : n.Cast)

def inkpad : Pad z (Ramp.Ink z.E) := ⟨p.fleck,by legal⟩

theorem inkpad_box (u) : (p.inkpad.dust u).Box (steps 999) :=
  (p.lump_band u).low

variable {E : EC.Env}

abbrev CoatFilm (E) := Film E (Coat E)
abbrev ChipFilm (E) := Film E (Chip E)
abbrev InkFilm (E) := Film E (Ramp.Ink E)

@[internal] def noteFilm (x : CoatFilm E) (i : Beat) (j : Pipe) : ChipFilm E :=
  ★(fun a => x a i j)

@[internal] def partOne (v : InkFilm E) : CoatFilm E :=
  opack fun a => ifst (v a)

@[internal] def partTwo (v : InkFilm E) : ChipFilm E :=
  opack fun a => isnd (v a)

variable (x : CoatFilm z.E)

def field (r : StageRow) (j : Pipe) : Pile z :=
  ⟨fun a => p.bud (x a) r j, by legal⟩

@[legal] theorem legal_field : Legal p.field := by unfold field; legal

theorem grain (r j a) : ((p.field x r j).grain a).val = p.blob (x a) r j := rfl

def cell (r j) := (p.field x r j).plant

@[legal] theorem legal_cell : Legal p.cell := by unfold cell; legal

theorem start (r j) (b : count r = 0) : p.cell x r j = 0 :=
  (p.field x r j).blank fun a => Subtype.ext ((p.band (x a) r j).blank b)

theorem box_cell (r j) : (p.cell x r j).box (topS.res (Q 999)) :=
  (p.field x r j).plant_box 999 (by decide) (fun a => (p.band (x a) r j).low)

theorem feed_cell (i j) :
    p.cell x (jobRow i full) j =
      p.cell x (row (hval i) 0) j + n.tips.showreel (noteFilm x i j) := by
  apply Pile.plus
  intro a
  apply Dust.of_add
  rw [grain,grain,Pad.grain,
    show noteFilm x i j a = x a i j by standardize; rfl]
  exact p.rise ..

theorem branch_cell (i k j) (l : k < full) :
    p.cell x (jobRow i k) j =
      (p.cell x (jobRow i (k+1)) (below j)).seg
        (p.cell x (jobRow i (k+1)) (above j)) (1/2) := by
  apply Pile.segment _ _ _ (by rtrop) (by rtrop)
  intro a
  apply Dust.of_halve (side j)
  rw [grain,grain,grain]
  exact p.step _ _ _ l _

theorem result (v : InkFilm z.E) :
    p.inkpad.showreel v = p.cell (partOne v) last lip + n.tips.showreel (partTwo v) := by
  apply Pile.plus
  intro a
  apply Dust.of_add
  rw [Pad.grain, grain, Pad.grain,
    show partOne v a = ifst (v a) by standardize; rfl,
    show partTwo v a = isnd (v a) by standardize; rfl]
  rfl
