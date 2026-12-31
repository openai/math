module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Premises
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BandClass.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LightHouse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Wave
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Activate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Acoustic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Disjoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Technicolor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PulseEcho
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Spindle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Intercept
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Encoder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Flush
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LightClosure

/-!
# From installation to production
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Compression
open EN ArithmeticIntersections Meters

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower}


variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [N.Good] [N.Grouped]
variable [Digit.API] [Panel] [Fr.Observation] [BandClass] [GaugeRefineAPI]
variable {M : Sky.Screen B N (Physical.script T)} (E : GField) [Source E] {w : ℝ}

theorem premises (h : M.Valid Set.univ Physical.rate w) : Premises M E w := by
  let := lightAPI
  let H := hall M E w
  have l : H.Lit := lit_house E T
    (fun _ ω => Physical.valid (h.good_eval trivial ω) h.pos (h.rate_fiber ω))
    (fun _ _ _ _ _ => ⟨h.reg trivial _, fun _ => rfl⟩)
  have := l.good
  have a : H.D.Acoustic := H.D.acoustic
  refine ⟨l,a,?_,?_⟩
  · intro _ _ _ _ _ piece e
    exact Arena.disjoint (House.reels l piece) Arena.binds e
  intro ins
  change H.D.Installed at ins
  have lev {hor} (hz : Horizontal B N E hor) : H.D.Level hor :=
    ⟨⟨hz.closed,hz.clear,hz.dilate,hz.tens,hz.push,hz.interp,hz.erase⟩,
      H.horizontal ins a hz⟩
  have f : H.D.Fuse := Arena.Thermal.fuse (House.thermal l)
  let := braidAPI
  let := diagramAPI
  let := encoderAPI
  let := filmAlbum
  have act := activate l
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hor hz
    exact lag act (lev hz).toStable a ins Width.nonempty
      (by intro _ _ _ _ _ _ _ W _ _; exact ins.shows f (lev hz) W)
  · intro hor hz
    exact film act (lev hz) ins Width.nonempty f
  · intro _ hor hz
    exact rush act (lev hz) ins Width.nonempty f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
