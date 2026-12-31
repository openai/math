module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalCommandsAsSolidHarmonics
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Playback

The pair of polynomial programs of the accelerating stage (Paper II A3),
played out in slot time. Interface to the meridian geometry, commands and
axial strain, for continuation and the guard return.

* `Track`: the harmonic commands with estimates.
* `Tempo`: signed program clock.
* `Playback`: compatibility with the session.
* `Threaded`: winding presentation at disk entry.
* `Contraction`: horizontal shrink factor on the axis.
* `Strain`: compatibility with loop and command field.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set Meridian

variable [Scale]

section
variable [Score]

/-- Harmonic commands, independent of stress. Each entry specifies a degree
of *velocity*. Here we expose their estimates in sharp norm;
see `Time` and `Motion` for the more quantitative timing. -/
class Track where
  tone : 𝓡 → Fin (voice + 1) → 𝓡
  regular_tone : Regular tone
  jet_tone (t) : JetBound {d | ‖d‖ ≤ 1} tone t 1
  off_tone {t} (h : t ≤ ChargingGeometry.entry ∨ ChargingGeometry.calm ≤ t) : tone t = 0

export Track (tone regular_tone jet_tone off_tone)

variable [Wind] [Track]

/-- Commands induce the actual field. -/
class TrackMatches : Prop where
  eval_tone (t) :
    Analysis.Harmonic.SolidHarmonic.VJet.ceval
      (zjet (tone t)) = cgrad univ (fun y => potential (t, y))

export TrackMatches (eval_tone)

end

/-- Common bound for times needed on either program. Large numerical
factor in view of `Ex.N` (see `Time`). -/
abbrev boundTime : 𝓡 := fixed (1e102 : ℝ) * clogN

/-- Dial for the two programs. Signed clock; zero at join. -/
class Tempo where
  play : 𝓡 → 𝓡
  regular_play : Regular play
  jet_play (t) : JetBound {d | ‖d‖ ≤ 1} play t 1
  mono_play : Monotone play
  bound_play (t) : |play t| ≤ boundTime
  play_join : play ChargingGeometry.join = 0

export Tempo (play regular_play jet_play mono_play bound_play play_join)

section
variable [Tempo]

/-- Playback rate. -/
def beat (t : 𝓡) : 𝓡 := dirDerivWithin univ 1 play t

theorem regular_beat : Regular beat := regular_play.cd uniqueDiffOn_univ 1

theorem jet_beat (t) : JetBound {d | ‖d‖ ≤ 1} beat t 1 := (jet_play t).cd (by simp)

theorem beat_nonneg (t) : 0 ≤ beat t := by
  rw [beat, dirDerivWithin_univ]
  exact mono_play.deriv_nonneg

end

/-- Track implements the chosen programs. Disk is played backwards. -/
class Playback [Score] [Session] [Track] [Tempo] : Prop where
  tone_disk {t} (h : t ≤ ChargingGeometry.join) :
    tone t = (-beat t) • Session.dp.cmd (-play t)
  tone_neck {t} (h : ChargingGeometry.join ≤ t) :
    tone t = beat t • Session.np.cmd (play t)

/-! ## Initial strand -/

namespace Loom

/-- Log gain per disk turn. -/
abbrev gain := clog Long.base

abbrev target : 𝓡 := clog (ns 1.1)

/-- Number of disk turns. -/
def rounds := cceil (target / gain)

end Loom

/-- Torus strand giving the loop at disk entry, matching the packing construction. -/
class Threaded [Base] [MovingLoop] where
  wire : 𝓡 → Plane
  wind : Long.Winding wire Loom.rounds
  placed (x) :
    ((r (ChargingGeometry.entry, x)) ^ 2 / 2, (Y (ChargingGeometry.entry, x)).2) =
    Base.atlas.place (Base.atlas.pillow.proj (wire x))

/-! ## Axial strain for the guard return graph of A18 -/

variable [Params]

class Contraction where
  /-- Horizontal contraction factor on the axis. -/
  shrink : 𝓡 → 𝓡
  pos (t) : 0 < shrink t
  reg : Regular shrink
  jet (t) : JetBound {x | ‖x‖ ≤ 1} shrink t ‖shrink t‖
  anti : Antitone (fun t => ‖shrink t‖)
  disk {t} (h : t ≤ ChargingGeometry.join) : ‖shrink t‖ = 1
  terminal {t} (h : ChargingGeometry.calm ≤ t) : ‖shrink t‖ = ‖Slot.rStar‖

export Contraction (shrink)

variable [Contraction]

theorem shrink_upper (t) : ‖shrink t‖ ≤ 1 := by
  rcases le_total t ChargingGeometry.join with h | h
  · exact (Contraction.disk h).le
  · exact (Contraction.anti h).trans (Contraction.disk le_rfl).le

theorem shrink_lower (t) : ‖Slot.rStar‖ ≤ ‖shrink t‖ := by
  rcases le_total ChargingGeometry.calm t with h | h
  · exact (Contraction.terminal h).ge
  · exact (Contraction.terminal le_rfl).ge.trans (Contraction.anti h)

def tube (d : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := ![d * x 0, d * x 1, x 2]
def strainRate (t : 𝓡) : 𝓡 := deriv shrink t / shrink t

variable [Score] [Track]

/-- Command field in the contracted chart. -/
def thinWind (p : 𝓡 × AsymptoticVector3) : AsymptoticVector3 :=
  tube (shrink p.1)⁻¹ (Analysis.Harmonic.SolidHarmonic.VJet.ceval
    (zjet (tone p.1)) (tube (shrink p.1) p.2))

class Strain [MovingLoop] : Prop where
  le (p) : ‖shrink p.1‖ ≤ ‖r p‖
  regWind : Regular thinWind
  jetWind (t) {x} (h : ‖x‖ ≤ 1) : JetBound {v | ‖v‖ ≤ 1} thinWind (t, x) 1
  linear (t) {x} (h : ‖x‖ ≤ 1) :
    ‖thinWind (t, x) - strainRate t • ![x 0, x 1, -(2 * x 2)]‖ ≤ ‖x‖ ^ 2

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
