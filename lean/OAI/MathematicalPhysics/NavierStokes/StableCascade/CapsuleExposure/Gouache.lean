module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Moors
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CabinSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-! # Calibration receipts and pricing: Minus

Paper IV §§CA, GI. These are for plays which may include deletion
and arbitrary signing. Use alongside `Law`, in particular
`Legacy` (`Reading`) when it is the actual reader that is needed,
not just its calibration. The `Prints` prices are qualitative
(journalability); `Payola` is quantitative (dose). They include
claims at invisibility (`f.vis = 0`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol

open MemoryGeometry LocalizedVorticity
open scoped FastVector

open Cost
open AssayBounds (cargo)

section
variable [Params] [Scale] [Width] [Activation.Screens]

/-- Invisible paystub. -/
structure Stub (f : Film) : Prop where
  glint : Glint (cargo 4.15) f.fog
  enter : ProxyFee (cargo 4.15) f.enter.vel
  flash : ProxyFee (cargo 4.15) f.flash.vel
  tray : ‖f.tray.vel‖ ≤ cargo 4.15
  mic : ‖f.mintMic.val‖ ≤ P
  sign : ‖f.exit.r.val‖ ≤ P
  side : ‖f.side.vel‖ ≤ cargo 5.2
  direct : ‖f.direct.vel‖ ≤ cargo 5.2
  report : ∀ t, ‖PortObservation.outside (SmTime.trace f.minus.vel) t‖ ≤ AssayBounds.collected.inner

variable {f : Film}

lemma Stub.mic_vel (h : Stub f) : ‖f.mintMic.vel‖ ≤ cargo 5.2 :=
  (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h.side).1).2).1

lemma Stub.sign_vel (h : Stub f) : ‖f.exit.r.vel‖ ≤ cargo 5.2 :=
  (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h.side).1).2).2

end

wvariable Running

/-- Minus invisible stub: clearance on pose and landed packets
suffices. -/
class Payola : Prop where
  stub {m f} : Valid m f → f.vis = 0 → ‖f.pose.vel‖ ≤ FrameRegistration.stepFee 695 →
    ‖f.land.vel‖ ≤ cargo 6.2 → Stub f

/-- Sharp packet records on plays. -/
class Prints : Prop where
  mic {m f} : Valid m f → ∀ j, ChronologicalExpansion.Journal
    (cget f.mintMic.val j, cget f.mintMic.vel j)
  sign {m f} : Valid m f → f.vis = 0 →
    ∀ j, ChronologicalExpansion.Journal (cget f.exit.r.val j, cget f.exit.r.vel j)

open Bridge

abbrev viewVF {m : ℕ} {R : ℝ} (p : Pkt m R) : VF :=
  fun x => ofRealVec ℂ (p x)

/-- Calibration, to ordinary infinitesimal error.

* Mic pilot: shifted unit shape.
* Sign departure at invisibility and constant pigment lane:
  the appropriate dipole.
* Readout on Mic packets in a test class: the ideal functional.

All on representatives; the estimates apply also to lanes varying
with scale. -/
class Portrait [Roster] : Prop where
  mic {m f} (h : Valid m f)
    (j : ∀ i, Idx .mic i) {p} (hp : Represents p (cget f.mintMic.val (Ultra.mk j))) (ε : ℝ) :
    0 < ε → Ev i, SupLe
      (viewVF (p i) - shift
        (Cabin.skew ((Roster.manifest i).scan ((Width.table i).receiver (j i))))
        (shape (unitVec 0))) ε
  sign {m f} (h : Valid m f) (hv : f.vis = 0)
    (j : ∀ i, Idx .sign i) {p} (hp : Represents p (cget f.exit.r.val (Ultra.mk j))) (r : ℝ) :
    Represents (fun _ => r) (cget f.pigment.val (Ultra.mk j)) →
    ∀ ε : ℝ, 0 < ε → Ev i, ‖dipole (p i) - r • unitVec (j i).1‖ ≤ ε
  read {m f} (h : Valid m f) (x : Dot (Batch .accept .mic).X)
    (j : Ultra (Idx .mic)) {p y} (hp : Represents p (cget x.val j))
    (hy : Represents y (cget ((Gates.read .late .mic).run ⦗f.fog, f.enter, f.flash, x⦘).val j)) :
    (Ev i, bcNorm 2 (p i) ≤ tripWidth i ^ (0.05 : ℝ)) →
    ∀ ε : ℝ, 0 < ε → Ev i, ‖(y i : ℂ) - readChi (viewVF (p i))‖ ≤ ε

end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
