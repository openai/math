module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Rigging
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Signal
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Layers on both sides of the straight cylinder

The Tip and RT stages of packing (from folded data through
turn tips; then from the straight cylinder through deep winding).
Always traversing backwards in slot time. Both are given the same
Tip entrance data (`Season`), including the trim to be used during
Tip (the RT controls are uniform). In particular they meet at
exactly the same straight data — the output of Tip.

Each law presents, in physical coordinates, the solution with this
input. On top of the equations and seam data it includes ambient
stability and far-field readouts for matching.

Here also: `Season.Test`, testing analytic dependence on the input.
See also `Addendum` for more on the early and late segments of winding.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField

variable [Scale] [Params]

class Tale where
  layer : Season → Vortex

class TaleLaw [Cmd] [Rigging] [Tale] : Prop where
  ambient : ∀ ⦃s : Season⦄, s.Valid →
    HyperfiniteJoining.Ambient (HyperfiniteJoining.stage BufferedCylinder.tEnd Slot.flip)
      (fun t => VJet.ceval (Cmd.wave s.trim t)) (fun _ => 1)
      HyperfiniteJoining.budget (pe (-1000)) 1 (Tale.layer s)
  input : ∀ ⦃s : Season⦄, s.Valid → ∀ σ, ‖σ‖ < Slot.tiny →
    Tale.layer s (Slot.flip, σ) = (s.input σ).state.raw
  output : ∀ ⦃s : Season⦄, s.Valid → ∀ σ, ‖σ‖ < Slot.tiny →
    Tale.layer s (BufferedCylinder.tEnd, σ) = (s.output σ).raw
  glow : ∀ ⦃s⦄, Season.Plot s → (∀ z, ‖z‖ < 1 → (s z).Valid) →
    HyperfiniteJoining.Glow
      (HyperfiniteJoining.stage BufferedCylinder.tEnd Slot.flip) (Tale.layer ∘ s)

end HarmonicTransfer.Tip

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField HyperfiniteJoining
open Program (Percent)

variable [Scale] [p : Params]

class Tale where
  layer : Tip.Season → Vortex

variable [Tale] [Signal] [Percent] [Tip.Rigging]

abbrev command (t) := VJet.ceval (Signal.total t)
abbrev gamma (t) := 1 - Signal.dip t * Percent.frac

class TaleLaw : Prop where
  ambient {s} : Tip.Season.Valid s →
    Ambient (stage Signal.launch tEnd) command gamma (Real.exp (p.B 901))
      (pe (-1000)) 1 (Tale.layer s)
  seam {s} : Tip.Season.Valid s →
    ∀ σ, ‖σ‖ < Slot.tiny → Tale.layer s (tEnd, σ) = (s.output σ).raw
  glow {s} : Tip.Season.Plot s → (∀ z, ‖z‖ < 1 → (s z).Valid) →
    Glow (stage Signal.launch tEnd) (Tale.layer ∘ s)

end HarmonicTransfer.BufferedCylinder

namespace HarmonicTransfer.Tip.Season

open Analysis.AsymptoticField

variable [Scale] [p : Params]

lemma zero_bound : ‖(0 : 𝓡)‖ ≤ seasonRadius := by
  rw [norm_zero]
  exact Real.exp_nonneg _

lemma tiny_bound [FarApart] {σ : 𝓡} (h : ‖σ‖ < Slot.tiny) : ‖σ‖ ≤ seasonRadius :=
  h.le.trans (Real.exp_le_exp.mpr (by separate))

variable [Rigging]

/-- Disc on which to test dependence of a quantity on Tip entrance
data and stress. -/
structure Test (s : 𝓡 → Season) (σ : 𝓡 → 𝓡) : Prop where
  valid (z) : ‖z‖ < 1 → (s z).Valid
  plot : Plot s
  stress : Disc σ
  bound (z) : ‖z‖ < 1 → ‖σ z‖ ≤ seasonRadius

lemma horizontal [FarApart] {s} (hp : Plot s)
    (v : ∀ z, ‖z‖ < 1 → (s z).Valid) {σ} (hσ : ‖σ‖ < Slot.tiny) :
    Test s (fun _ => σ) :=
  ⟨v, hp, Disc.const _, fun _ _ => tiny_bound hσ⟩

lemma vertical {s} (hs : Valid s) :
    Test (fun _ => s) (fun z => cpowN (-p.B 261) * z) :=
  ⟨fun _ _ => hs, hs.plot, (Disc.const _).mul Disc.id, fun _ hz =>
    um_mul_right (norm_cpowN _).le hz.le⟩

/-- A test estimate after shrinking the input parameter applies
to the pure stress response (on a correspondingly smaller disc). -/
lemma restrict {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {s} (hs : Valid s) {f : Season → 𝓡 → X}
    {a : 𝓡} {r : ℝ} (ha : ‖a‖ < seasonRadius * r)
    (h : ∀ ⦃s σ⦄, Test s σ → ∀ b : 𝓡, ‖b‖ < r →
      Disc (fun z => f (s (b*z)) (σ (b*z)))) :
    Disc (fun z => f s (a*z)) := by
  have hb : ‖a / cpowN (-p.B 261)‖ < r := by
    rw [norm_div, norm_cpowN, div_lt_iff₀ (Real.exp_pos _), mul_comm]
    exact ha
  simpa only [← mul_assoc, mul_div_cancel₀ _ (cpowN_pos _).ne'] using h (vertical hs) _ hb

end HarmonicTransfer.Tip.Season

end

end OAI.MathematicalPhysics.NavierStokes
