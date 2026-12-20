module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Spot
public import OAI.NumberTheory.EllipticRank.Bisq.Baking
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Horn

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

/-- Tape for global performance, with one letter at each Span. -/
abbrev Film (E : EC.Env) (I : NSA.Obj.{0}) := Span E ⟶ᵢ I

/-- Playable inventory. -/
structure Pad (z : Archive) [z.Paver] (I : NSA.Obj.{0}) where
  piece : I → Pebble z
  legal : Legal piece

attribute [legal] Pad.legal

variable {I : NSA.Obj.{0}} {E : EC.Env}

/-- Fill the actor axis using the observed ear. -/
@[internal] def stageFilm (v : OnEar E I) : Film E I :=
  opack fun i => v (listen i)

@[simp] theorem stageFilm_eval (v : OnEar E I) (i) :
    stageFilm v i = v (listen i) := by standardize; rfl

def Uniform (v : Film E I) := ∀ i j, isnd i = isnd j → v i = v j

namespace Pad

variable [z.Paver]

section
variable (p : Pad z I)

def pile (v : Film z.E I) : Pile z := ⟨fun i => p.piece (v i), by legal⟩

def spot (v : OnEar z.E I) : Spot z := ⟨fun i => p.piece (v i), by legal⟩

def dust (u : I) := (p.piece u).val

def value (u) := (p.dust u).valPt

@[legal] theorem legal_pile : Legal p.pile := by unfold pile; legal
@[legal] theorem legal_spot : Legal p.spot := by unfold spot; legal
@[legal] theorem legal_dust : Legal p.dust := by unfold dust; legal
@[legal] theorem legal_value : Legal p.value := by unfold value; legal

@[simp] theorem grain (v i) : (p.pile v).grain i = p.dust (v i) := rfl
@[simp] theorem ear (v i) : (p.spot v).grain i = p.dust (v i) := rfl

end

variable [z.Ukulele] [z.PaverOK] (p : Pad z I)

/-- Performance. With only ear dependence, see `dab`. -/
def showreel (v) := (p.pile v).plant

def dab (v) := (p.spot v).play

@[legal] theorem legal_showreel : Legal p.showreel := by unfold showreel; legal
@[legal] theorem legal_dab : Legal p.dab := by unfold dab; legal

theorem reel (v) : p.showreel (stageFilm v) = p.dab v := by
  unfold showreel dab Spot.play
  congr 1
  apply Subtype.ext; funext i
  change p.piece (stageFilm v i) = p.piece (v (listen i))
  rw [stageFilm_eval]

end Pad

/-- Seam around Middle. Lower supplies this: a horn as input to Middle,
with the pad interpretation that Upper needs. The last property uses
RawBaking, an assumption Upper gets to discharge at use sites. -/
structure Plate (z : Archive) [z.Ukulele] [z.Paver] [z.PaverOK] where
  horn : Horn z.E z.Z
  act : horn.action = action z
  wiped : horn.coat (opack fun _ => wash z.E) = 0
  pad : Pad z (Ramp.Ink z.E)
  box (u) : (pad.dust u).Box (steps 999)
  dab (v) : pad.dab v = horn.voice v
  heat (f : Fire) {p : (f.chamber z).Pt → Prop}
    (k : Arena.Kiln p) (b : z.RawBaking (fun x => p (f.shed z x)))
    (v) (h : Uniform v) : p (f.shed z (pad.showreel v))
