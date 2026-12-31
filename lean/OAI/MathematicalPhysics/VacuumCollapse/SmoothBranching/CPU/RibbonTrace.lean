module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Bind ribbons with the chamber readings

`ColorsTrace` connects the clean ribbons to the Hb optical markings
at the station. These identifications are literal at cycle zero. At
other cycles use the literal echo laws instead of assuming any global
periodicity of coordinate functions. The expansion on the aligned
chart works verbatim at **every** cycle.

Cf. Ck, Ci, Cn for calendar and impulse uses; V.F1 for zoom coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Code Stab Ultra Param
open Colors (face mark red frame)
open Stab.Venue (site)
open Stab.Display (cmd)
open Stab.Scope (rates)

namespace Colors

variable [Bench] [Display]

/-- Spatial slots, with `θ := turf`. -/
abbrev slot (θ : Turf) (s : Station) (t : ℝ) : Frame.Slot θ.a :=
  (Display.slots s θ t).1

/-- Aligned chart. -/
abbrev chart (θ : Turf) (s : Station) : V 4 → V 4 :=
  Frame.chart (slot θ s)

variable [Venue]

/-- Hb mark sample, using the venue interior metric. -/
abbrev sample (s : Station) : Hb.Sample :=
  (cmd s).kit.sample (cmd s).job (site s).i (cmd s).knobs (cmd s).slip

variable [Scope]

/-- Comoving zoom labels (before scaling to a write event). -/
abbrev labels (θ : Turf) (s : Station) : V 4 → V 3 :=
  Frame.coords (site s).i (rates s) (slot θ s)

end Colors

open Colors (sample chart labels)

/-- Exact alignment and calibration of a write fuse with a chart.
`tg` in the formulas is the (absolute) event time `p 0`. -/
structure RedFuse.Aligned (w : RedFuse) (a : ℕ) (r : Frame.Rates)
    (C : SmoothBranching.V 4 → SmoothBranching.V 4) (p : SmoothBranching.V 4) : Prop where
  center : C (tx (p 0) 0) = p
  V_zero (t : ℝ) : w.V (C (tx t (tx 0 0))) = 0
  pure (t : ℝ) : jnorm a (fun y => w.V (C (tx t (tx 0 y)))) 0 = 0
  V_rate (t : ℝ) : deriv (fun v => w.V (C (tx t (tx v 0)))) 0 = Real.exp ((p 0 - t) * r.κ)
  Y_zero (t : ℝ) : w.Y (C (tx t (tx 0 0))) = 0
  Y_rate (t : ℝ) (y : SmoothBranching.V 2) (i : Fin 2) :
    fderiv ℝ (fun z => w.Y (C (tx t (tx 0 z)))) 0 y i = Real.exp ((p 0 - t) * r.b i) * y i

class ColorsTrace [Built] [Cal.Device] [Cal.Program]
    [Bench] [Stock] [Colors] [Scope] [Venue] [Display] : Prop where
  center : Ev (∀ s x, (face s x 0).center = (sample s).event x.cord)
  phase : Ev (∀ s x, (face s x 0).phase = (sample s).U x)
  link : Ev (∀ s e d x, (face s (.link e d) 0).side x =
    Hb.linkLat (cmd s).job.d (cmd s).knobs e (x - sp ((sample s).event (.link e))))
  mark_eq : Ev (∀ s g, mark s g 0 = (sample s).gate g)
  frame_eq : Ev (∀ s, frame s = (sample s).frame)
  scale_eq : Ev (∀ s, Colors.scale s = (sample s).scale)
  coords : Ev (∀ s g x, tx ((red s g 0).V x) ((red s g 0).Y x) =
    (rates s).dil (mark s g 0 0) * labels turf s x)

  aligned_generic : Ev (∀ g ∈ circuit.writes, ∀ i,
    (red generic g i).Aligned turf.a (rates generic) (chart turf generic) (mark generic g i))
  aligned {q : Hy Req} (h : IsTiny q) : Ev (∀ g ∈ circuit.writes, ∀ i,
    (red (factory q) g i).Aligned turf.a (rates (factory q))
      (chart turf (factory q)) (mark (factory q) g i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
