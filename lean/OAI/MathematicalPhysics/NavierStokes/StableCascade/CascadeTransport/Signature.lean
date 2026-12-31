module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend

/-!
# Water emission stages

Each in-transit crew emits near water (feeds back into its own
group of cradles), a far velocity proxy in ambient coordinates,
and a return proxy in Main coordinates. These stages operate
on entire histories, clipped to the leg. Costs in `Wet.Price`;
pointwise raw formulas including exact agreements with Biot–Savart
in `Wet.SnapLaw`.

Near water is in **unposed** cradles, and depends linearly on
the track only. To contribute to drift it must also be multiplied by
the slot rate over squared pose length.
The return proxy **already includes** the rate and pose length factors.
Emissions are per-unit visibility. In the usage, visibility
scaling applies to deliveries.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure

variable [Scale] [Params] [Width]

abbrev Harvest := Fax ×ₚ AmbientField.Wall

/-- Supplies local and remote delivery stages for legs and crews. -/
class Wet where
  /-- Local water at each seat, **unscaled**. -/
  lab (l : Leg) (k : Crew) : (Track l k).X →L[𝓡] (Near (route l)).X
  /-- Contributions to far velocity proxy and Main return velocity. -/
  cast (l : Leg) (k : Crew) : Steam ×ₚ Track l k ⇝ Harvest
  rawLab (l : Leg) (k : Crew) (i : ℕ) : (Track l k).raw i → (Near (route l)).raw i
  rawCast (l : Leg) (k : Crew) (i : ℕ) :
    Steam.raw i → (Track l k).raw i → Harvest.raw i

/-!
## Costs of the water emissions

Local delivery works at any magnitude, without posing.
The nonlinear proxy delivery stage only charges regularity on capped tracks.
Pose qualifications are required only on the leg itself.
No occupancy assumptions about the packet dynamics.
-/

open Budget

variable [Wet]

/-- Descent of local and remote deliveries with prices and clipping. -/
class Wet.Price : Prop where
  desc (l k) : LinDesc (Wet.lab l k) (Wet.rawLab l k) (fee 900)
  reg (l k) : (Wet.cast l k).Reg (fee 929.35)
  ok {l k} (x) : (Wet.cast l k).Ok x ↔ Warm l x.1 ∧ ‖x.2‖ ≤ fee 929.34
  fee_out {l k x} : (Wet.cast l k).Ok x → ‖(Wet.cast l k).out x‖ ≤ fee 929.35
  clip {l k x} : (Wet.cast l k).Ok x → ∀ t : Hyper ℝ,
    t ∉ l.active → SmTime.trace ((Wet.cast l k).out x).1 t = 0
  blend {l k x} : (Wet.cast l k).Ok x → AmbientField.Blend ((Wet.cast l k).out x).1
  represents_cast {l k p w P W} : (Wet.cast l k).Ok (p, w) →
    Represents P p → Represents W (w : (Track l k).X) →
    Represents (fun i => Wet.rawCast l k i (P i) (W i)) ((Wet.cast l k).out (p, w))

lemma Wet.Price.blend_push [Wet.Price] {l k x} (hx : (Wet.cast l k).Ok x) (v) :
    AmbientField.Blend ((Wet.cast l k).push x v).1 :=
  AmbientField.blend_proj_push (Wet.Price.reg l k) (.fst ..) (fun _ => Wet.Price.blend) hx v

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
