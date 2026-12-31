module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
import OAI.Analysis.AsymptoticField.Sequence

/-!
# Pulse realization in a real chamber

For the main chamber we want the emitted velocity to agree with a model
supplied by the palette for the writing phase and for preparation,
separately. In particular, we arrange in application that
after periodization, the discrepancy on the relevant interval
is the restriction of a rapidly small periodic field.

For the minus chamber we invoke the flare (motion extraction),
linking the extracted real wave to the actual writing program issued.
This supplies the minus wave and exterior license.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField
open StableCascade Program LocalizedVorticity Set Filter

namespace Main

/-- Link to the reference velocity `u`: the emitted velocity equals
its paid witness on this interval; `H` agrees with the periodized reference. -/
def Realizes (s : ControlBudget) (a b : ℝ) (w : SeedWave) (H : ℝ → R3 → R3) : Prop :=
  ∃ u v, s.PaidBy a b u v ∧ EqOn w.V v (Icc a b) ∧
    EqOn H (fun t => periodize s.L (u t)) (Icc a b)

namespace Downbeat

open LayerGeneration

variable [Scale] [Downbeat]

class Writes [Params] [MemoryGeometry.Rental] [Overture] : Prop where
  writes : Ev i, Realizes (MemoryGeometry.Rental.caps .early i).pay
    0.130 0.18 (seed i) (Overture.main i).H

class Prepares [LayerGeneration.Premiere] [LayerGeneration.Cache] [Venue] : Prop where
  stop_eq : stop = fun i => (Premiere.program i).f
  length : Ev i, (Premiere.program i).L = (Venue.pay i).L
  prepares : Ev i, Realizes (Venue.pay i)
    0.18 (stop i) (seed i) (Premiere.program i).H

end Downbeat

variable [Scale] [p : Params]

lemma Flare.extract {core rate vest t} (h : Flare core rate vest t)
    {a b : RepresentativeSequence ℝ} {a₀ b₀ : 𝓡} (ha : Represents a a₀) (hb : Represents b b₀)
    (ha' : Ev i, 0 ≤ a i) (hb' : Ev i, b i ≤ 1)
    {s : RepresentativeSequence MotionSchedule}
      (hp : Ev i, (s i).a = a i ∧ (s i).b = b i ∧ (s i).Performs (t i)) :
    ∃ w : RepresentativeSequence SeedWave, ∃ v : Wave 2,
      (Ev i, Realizes (t i) (a i) (b i) (w i) (s i).H) ∧
      (Ev i, (w i).Nice (scalePower (p.S core) i)
        (scalePower (p.S 218.5) i) (scalePower (p.S rate) i) (a i) (b i)) ∧
      Emits w v ∧ TwoRegionControl.Active a₀ b₀ v (TwoRegionControl.e rate) ∧ vest a₀ b₀ v := by
  have hu : Ev i, ∃ u, (t i).Paid (a i) (b i) u ∧
      ∀ r ∈ Icc (a i) (b i), (s i).H r = periodize (t i).L (u r) := by
    filter_upwards [hp] with i hs
    rw [← hs.1, ← hs.2.1]
    exact hs.2.2.2
  obtain ⟨u, hu⟩ := holds_exists.mp hu
  obtain ⟨w, v, hw, hv⟩ := h (u := u) ha hb (ha'.and (hb'.and (hu.mono fun _ => And.left)))
  refine ⟨w, v, ?_, hw.mono (fun _ => And.right), hv⟩
  filter_upwards [hw, hu] with i hw hu
  exact ⟨_, _, hw.1, fun _ _ => rfl, fun _ => hu.2 _⟩

end Main

/-! ## Minus program -/

namespace PacketTravel

open MemoryGeometry Main

class Prelude where
  w : RepresentativeSequence SeedWave

class Prelude.Notes [Scale] [p : Params] [Prelude] [Minus] : Prop where
  nice : Ev i, (Prelude.w i).Nice (scalePower (p.S 219) i) (scalePower (p.S 218.5) i)
    (scalePower (p.S 145.2) i) 0.020 0.055
  emits : Emits Prelude.w Minus.wave

class Prelude.Record [Scale] [Params] [Rental] [Overture] [Prelude] : Prop where
  linked : Ev i, Realizes (Rental.caps .late i).pay
    0.020 0.055 (Prelude.w i) (Overture.minus i).H

end PacketTravel

open MemoryGeometry

/-! In the chamber construction for paper III alone (`Exact`), there
is no need to lay out the computer. Both its chamber scores can be
idle. Thus we do not require dyadic scale (needed for the layout in
the `Solo` construction, which proves the later results). -/

theorem idle :
    WStep (Rental.Sound) (Overture : Overture.Ready) := by
  filter_upwards
  intros
  let cue : Overture :=
    ⟨fun _ => ⟨0.020, 0.055, 0⟩, fun _ => ⟨0.130, 0.180, 0⟩⟩
  refine ⟨cue, ?_, ?_⟩
  · filter_upwards [Rental.Sound.funds] with i h
    exact ⟨rfl, rfl, MotionSchedule.performs_zero
      (h .late).paid (show (0.020 : ℝ) ≤ 0.055 by norm_num)
      (fun _ _ => rfl)⟩
  · filter_upwards [Rental.Sound.funds] with i h
    exact ⟨rfl, rfl, MotionSchedule.performs_zero
      (h .early).paid (show (0.130 : ℝ) ≤ 0.180 by norm_num)
      (fun _ _ => rfl)⟩

namespace PacketTravel

open Guard

theorem playOverture :
    WStep (Overture.Ready Rental.Shines)
      (Minus GoodMinus Prelude Prelude.Notes : Prelude.Record) := by
  filter_upwards
  intros
  have ha : Represents (fun _ => 0.020) Guard.sStart := Represents.ofScientific ..
  have hb : Represents (fun _ => 0.055) Guard.sEnd := Represents.ofScientific ..
  obtain ⟨w, v, hk, hn, he, ha, hv⟩ :=
    Rental.Shines.minus.extract ha hb
      (Eventually.of_forall (by intros; norm_num))
      (Eventually.of_forall (by intros; norm_num))
      Overture.Ready.neg
  let minus : Minus := ⟨v⟩
  let pre : Prelude := ⟨w⟩
  exact ⟨minus, ⟨ha, hv⟩, pre, ⟨hn, he⟩, ⟨hk⟩⟩

end PacketTravel
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
