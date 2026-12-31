module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set
open scoped FastCol

variable [Scale] [p : Params]

open FrameRegistration

/-! ## Tape through slot life -/

section
omit [Params]
variable {t : Tm}

lemma during (ht : t ∈ Age.life) : t.ProjectsTo t.col :=
  (Age.slow_of_life ht).moderate.represents

lemma life_last : Age.C.last = Slot.last := rfl

lemma during_slot (ht : t ∈ Age.life) : t.col ∈ Icc 0 Slot.last :=
  ⟨(during ht).moderate.col_nonneg ht.1, (during ht).le Age.projectsTo_last ht.2.le⟩

lemma during_child (ht : t ∈ Age.life) : (Age.up t).col = Slot.psi t.col :=
  (Age.projectsTo_up (during ht)).col

lemma during_parent (ht : t ∈ Age.life) : (Age.dn t).col = Slot.phi t.col :=
  (Age.projectsTo_dn (during ht)).col

lemma one_le_col (ht : t ∈ Ico 1 Age.last) : 1 ≤ t.col :=
  Age.projectsTo_one.le (during ⟨zero_le_one.trans ht.1, ht.2⟩) ht.1

end

def tape (f : Line) : Fields := MCad.ofCurve 0 Slot.last f

structure Scroll [Coupon] (f : Line) (A : ℝ) : Prop where
  hist : MovingDomain.PathExtensionBound Coupon.dial.clock f A
  norm : ‖tape f‖ ≤ A
  value {t} (ht : t ∈ Age.life) : tape f t = f t.col

/-! ## Pose for trial apertures -/

def diffuse (h j : Line) (c : AsymptoticVector3) (u : 𝓡) (t : Tm) : FeedAt 𝓡 FieldsAt :=
  Mask.feed Age.last Tests.right t (resize (h t.col)) (h t.col) 0 u u c (child j t.col) u

open Mask in
lemma diffuse_shift (h j k l : Line) (c : AsymptoticVector3) (u s : 𝓡) (t : Tm) :
    diffuse (h + s • k) (j + s • l) c u t = diffuse h j c u t + s • diffuse k l 0 0 t := by
  have hs {X : Type} [AddMonoid X] [SMulZeroClass 𝓡 X] (a b : Tm) (x y : X) :
      cut a b t (x + s • y) = cut a b t x + s • cut a b t y := by
    unfold cut
    split <;> simp
  have hc : child (j + s • l) t.col = child j t.col + s • child l t.col := by
    unfold child
    split <;> simp
  have hz {X : Type} [Zero X] : cut 1 Age.last t (0 : X) = 0 := by simp [cut]
  simp [diffuse, feed, hs, hc, hz]

section

open Coupon

variable [Coupon]

def hDot (c : Code) := (bid c).h
def jDot (c : Code) := (bid c).j ∘ Slot.warp

/-- Feed dot payload. -/
def draft (c : Code) : Feed.X :=
  (rest (tape (hDot c)) (tape (jDot c))).1.1.2 - (rest 0 0).1.1.2

variable [Repinning.Base]

def regular (x : Pack) := x.H
def shadow (x : Pack) := x.J ∘ Slot.warp

/-- Pose bundle for trial aperture histories. -/
def post (x : Pack) :=
  rest (tape (regular x)) (tape (shadow x))

/-- Main feed therein. -/
abbrev dispatch (x : Pack) := (post x).1.1.2

class Slate : Prop where
  h {x : Pack} (hx : Stamp x) : Scroll (regular x) (tier 299)
  j {x : Pack} (hx : Stamp x) : Scroll (shadow x) (tier 299)
  exterior {x : Pack} : Stamp x →
    MovingDomain.PathExtensionBound dial.clock x.J (tier 299) ∧ Mute x.J startup
  norm {x : Pack} (hx : Stamp x) : ‖post x‖ ≤ tier 300
  main {x : Pack} (hx : Stamp x) (t) :
    lookFeed (dispatch x) t = diffuse x.H x.J (Slot.center t.col) 1 t
  dot (c t) : lookFeed (draft c) t = diffuse (hDot c) (bid c).j 0 0 t

/-- Affine identity on coupon chords. -/
lemma Slate.shift [Slate] {x : Pack} (hx : Stamp x) {c : Code} {s : 𝓡}
    (hy : Stamp (x + s • bid c)) : dispatch (x + s • bid c) = dispatch x + s • draft c := by
  apply feedReads.ext
  intro t
  have e : (x + s • bid c).H = x.H + s • hDot c :=
    (add_assoc Base.regular x.h _).symm
  have f : (x + s • bid c).J = x.J + s • (bid c).j :=
    (add_assoc Base.outgoing x.j _).symm
  simp only [feedReads.add, feedReads.smul, Slate.main hx, Slate.main hy, Slate.dot, e, f,
    diffuse_shift]

end

/-!
## Through poses to atmosphere

These are trials at issued apertures. They do not use the final
choice to be made for pose, nor the return bookings.
On these paths the weather payloads resolve into

* two fixed Hall states for Minus and Main through writing;
* a Main environment for activation.

We also use the pushed environment along a ticket column.
-/

section

variable [Repinning.Base]

/-- Pre-burning Main Hall weather. -/
abbrev sunrise : CapsuleExposure.Sky.X := (0, 1, 1)

def toFog (x : Pack) : FrameRegistration.Jet.X × 𝓡 :=
  ((post x).2.1.1, 0)

def toSky (x : Pack) : FrameRegistration.Feed.X × AmbientField.Wall.X :=
  (dispatch x, 0)

variable [AmbientField.StageMaps]
open AmbientField.StageMaps

def env (x : Pack) := (main.out (toSky x)).2

variable [Coupon]

def envDot (x : Pack) (c) :=
  (main.push (toSky x) (draft c, 0)).2

class Vacuum : Prop where
  minus_ok {x} : Stamp x → minus.Ok (toFog x)
  fog {x} : Stamp x → minus.out (toFog x) = 0
  main_ok {x} : Stamp x → main.Ok (toSky x)
  clear {x} : Stamp x → (main.out (toSky x)).1 = sunrise

end

/-!
## Nominal apertures after stationing

Fix the score (for later pose modulation)
at the two histories finally chosen by Hinge.
-/

open Score

/-- Score agreement with station. -/
class Script [Width] [Home] [Repinning.Base] [Score] : Prop where
  rest_eq : rest H J = post Home.address.1
  reads {t} : t ∈ Age.life →
    H t = Home.address.1.H t.col ∧ J t = shadow Home.address.1 t.col ∧
    H' t = deriv Home.address.1.H t.col ∧ J' t = deriv (shadow Home.address.1) t.col

open AmbientField

/-- On the entire fog clip at regular score, no black correction. -/
class Blackboard [Score] [Vent] [Rig] : Prop where
  black (t) (ht : t ∈ Set.Ico 0.02 0.055) : Read.black (Score.H, 0) t = 0

end StableCascade.ReturnCalibration

/-!
## Rig through trial pulses

We identify the aperture baselines in the pieces where the trial
should play a pure pulse. In Minus this is the entire span; in Main,
through the preparation layer. Their agreement with the pulse
polynomials themselves is only up to the frozen correction.
-/

namespace StableCascade.AmbientField

open Analysis.AsymptoticField Set FrameRegistration ReturnCalibration Repinning
open Main (Downbeat)
open scoped FastCol

variable [Scale] [p : Params] [Repinning.Base] [Coupon] [Rig] [Downbeat]

class Dock : Prop where
  stop : Rig.stop = Hyper.mk Downbeat.stop
  fog {x} : Stamp x → ∀ t ∈ Ico 0.02 0.055,
    Rig.fogBase t = resizeMinus (x.H t.col)
  main {x} : Stamp x → ∀ t ∈ Ico 0.13 Rig.stop,
    Rig.narrowBase t = resize (x.H t.col)

end StableCascade.AmbientField

end

end OAI.MathematicalPhysics.NavierStokes
