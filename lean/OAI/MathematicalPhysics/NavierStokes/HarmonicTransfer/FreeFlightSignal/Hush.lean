module

public import OAI.Analysis.AsymptoticField.FourierTransform.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# The free-flight map for quiet control

See Paper II A6.7, A6.8.
We solve for reserve density at a little family of speeds. Our input
variable stores **speed squared times density**, so in the stress moment
this appears bare. The reserve speed depends on a cell coordinate `q`;
our choices are independent of which cell in the reserve block. In these
normalized units all-cell contributions yield the same formula as a
single interval of velocities.

In this file time `t` for `sweep` is relative to slot time one.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

abbrev axis := Tile.full 1 one_pos
abbrev Seed := TrigonometricField (axis.prod axis)

/-- Budget for reserve programming. -/
abbrev seedCost : ℝ := scalePowerNorm (-10000.01)

theorem regular_seed (f : Seed) : Regular f :=
  f.reg.mono (fun _ _ => ⟨trivial, trivial⟩)

theorem jet_seed (f : Seed) (x) : JetBound {v | ‖v‖ ≤ 1} f x ‖f‖ :=
  (TrigonometricField.jet f (x := x) ⟨trivial, trivial⟩).mono_set (fun v hv =>
    max_le_iff.mp (show max ‖v.1‖ ‖v.2‖ ≤ 1 from hv))

section

variable [Params] [Layout]

/-- The prototype reserve speed. -/
abbrev speed := lab .reserve .ld

/-- Evaluation point in free flight. -/
def samplePoint (t s q : 𝓡) := (q, s - speed q * t)

variable [MovingLoop]

abbrev lap := MovingLoop.len ChargingGeometry.calm
abbrev curve := MovingLoop.byArc ChargingGeometry.calm

/-- Reserve admissibility at a given cost. Input normalized by *multiplying*
by speed squared. Only the real part enters. -/
structure Usable [ChargingGeometry.Selected] (f : Seed) (a : ℝ) : Prop where
  norm : ‖f‖ ≤ a
  period : Function.Periodic f (0, lap)
  window : ∀ q X, f (q, X) ≠ 0 → ReserveWindow q

def part (f : Seed) (i : ℕ) (t s : 𝓡) :=
  test curve i s * intervalIntegral qBand.lo qBand.hi (fun q => cre (f (samplePoint t s q)))

/-- Free-flight effect, including cell integral but not background reserve
width. The moment index is zero-based (degree `i+2`). -/
def sweep (f : Seed) (i : ℕ) (t : 𝓡) : 𝓡 :=
  intervalIntegral 0 lap (part f i t)

end

/-! ## Basic estimates -/

section

open MovingLoop Function

variable [MovingLoop]

def charm (p : 𝓡 × 𝓡) (k : ℕ) := hess k (MovingLoop.Y p) (tangent p) (tangent p)

theorem lap_pos : 0 < lap := MovingLoop.len_pos _

theorem test_eq (i s) : test curve i s = charm
    (ChargingGeometry.calm, label (ChargingGeometry.calm, s)) (i + 1) := by
  rw [test, curve, deriv_as_dirDerivWithin, dirDerivWithin_byArc]
  rfl

theorem regular_test (i) : Regular (test curve i) := by
  rw [funext (test_eq i)]
  have h := regularOn_hess (i + 1) regular_Y regular_tangent regular_tangent
  exact h.after ((RegularOn.const _).prod (regular_label.after ((RegularOn.const _).prod .id)))

variable [Params] [Wind] [Room]

lemma charm_cost (p k) : ‖charm p k‖ ≤ 1 :=
  (norm_hess k (Room.jet_Y p).norm (tangent p) (tangent p)).trans (by trop [(jet_tangent p).norm])

theorem norm_lap : ‖lap‖ = 1 :=
  Room.len_neck ChargingGeometry.join_lt_calm.le

theorem norm_test (i s) : ‖test curve i s‖ ≤ 1 :=
  test_eq i s ▸ charm_cost _ _

end

section

variable [Params] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

theorem regular_speed : Regular speed := SkylineLaw.lab_regular _ _

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
variable [NormedSpace 𝓡 X] {S : Set X}

theorem reg_point {t s q : X → 𝓡} (ht : RegularOn t S) (hs : RegularOn s S) (hq : RegularOn q S) :
    RegularOn (fun x => samplePoint (t x) (s x) (q x)) S :=
  hq.prod (hs.sub ((regular_speed.after hq).mul ht))

variable [MovingLoop]

theorem regular_part (f i) : Regular (Function.uncurry (part f i)) := by
  have r : Regular (fun p : 𝓡 × 𝓡 => intervalIntegral qBand.lo qBand.hi fun q =>
      cre (f (samplePoint p.1 p.2 q))) :=
    RegularOn.intervalIntegral_const_open ((regular_seed f).cre.after
      (reg_point RegularOn.id.fst.fst RegularOn.id.fst.snd RegularOn.id.snd)) isOpen_univ
  exact ((regular_test i).after RegularOn.id.snd).mul r

lemma ni_part (f i t) : NearlyInternal (part f i t) :=
  have left {g : 𝓡 → 𝓡 → 𝓡} (hg : NearlyInternal (Function.uncurry g)) : NearlyInternal (g t) :=
    hg.after ((NearlyInternalOn.const t).prod .id)
  left (regular_part f i).ni

theorem regular_sweep (f i) : Regular (sweep f i) :=
  RegularOn.intervalIntegral_const_open (regular_part f i).onSet isOpen_univ

theorem disc_sweep {f : 𝓡 → Seed} (hd : Disc f) (i t) :
    Disc (fun z => sweep (f z) i t) := by
  refine Disc.ci (fun s _ => (Disc.const _).mul
    (Disc.ci (fun q _ => ?_) (fun z _ => ?_))) (fun z _ => ?_)
  · exact (TrigonometricField.disc_iff.mp hd (samplePoint t s q) ⟨trivial, trivial⟩).map cre
  · exact ((regular_seed _).cre.after (reg_point (.const _) (.const _) .id)).ni
  · exact (ni_part (f z) i t).onSet

end

/-!
## Synthesis for quiet control

We supply the reserve programming as a function of a desired signal (to
be solved for in quieting). We realize the signal through free flight,
modulo a slow error.

Time `t` relative to slot time one throughout.
-/

variable [Params]

/-- Symbol period for the clips: clipped distance to focus. -/
def tick (t : 𝓡) : ℝ := max ‖Slot.t0‖ ‖t‖

theorem tick_pos (t) : 0 < tick t :=
  (norm_pos_iff.mpr Slot.t0_pos.ne').trans_le (le_max_left _ _)

theorem le_tick (t) : ‖t‖ ≤ tick t := le_max_right _ _

abbrev playback : Tile 𝓡 := Tile.full ‖Slot.t0‖ (norm_pos_iff.mpr Slot.t0_pos.ne')

variable [Capacity]

/-- Signals for all exterior moment channels. -/
abbrev Clip := Fin degree → TrigonometricField playback

/-- Admissibility at cost `a`. -/
structure Tape (g : Clip) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  real : star g = g
  short : ∀ i, Short (g i) (Real.exp (-0.1))
  jet : ∀ i t, JetBound {v | ‖v‖ ≤ tick t} (g i) t a

class Synth where
  /-- Encode a signal as a reserve input. -/
  cut : Clip → Seed
export Synth (cut)

variable [Layout] [MovingLoop]

/-- Jets at low-pass rate. -/
def hushCap : Set 𝓡 := {v | ‖v‖ ≤ Real.exp (-0.1)}

/-- Realization up to slow frequencies. -/
def Hushed (g : Clip) (f : Seed) (a : ℝ) : Prop :=
  ∀ (i : Fin degree) t,
    JetBound hushCap (fun s => cre (g i s) - sweep f i.val s) t a

variable [ChargingGeometry.Selected] [Synth]

class SynthLaw : Prop where
  make {g a} : Tape g a → Usable (cut g) a ∧ Hushed g (cut g) a
  rig (a) : RigOn cut {g | Tape g a}

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
