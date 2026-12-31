module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope

/-!
# Tone prescription for use in scores

The pilot depends only on the page and scene, not on the badge
or the grading machinery. It uses the vacuum and optical symbols via

* the `Axis` Fourier contraction and recovery machinery;
* a `Lucid` microscope, testing all sufficiently short arcs.

See `Tuning.Theory` for certification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

/-- Cost bound in the oscillator analysis. -/
abbrev Page.cost (d : Page) := d.s 500000

section

variable (d : Page) (s : Scene)

/-- The microscope. Use any probe in a small disc, with
demodulator such that the full wave factor passes the test. -/
def microscope : Lucid.Scope Key where
  freq := (plan d s).range
  miss k := {z | ¬ OnFace d s k z.1}
  test k z := {p | Set.MapsTo p.γ delta (disc (d.s 160000) z) ∧
    Arc (fun t => p.u t * s.wave k (p.γ t).1)}

def pilot : Score.Pilot Key where
  ops := (horn d s).ops
  zone := (plan d s).zone
  wt := (plan d s).wt d.cost
  strict := (plan d s).FineM
  device := Lucid.Scope.device (response d s) (χ d s) 0
  guard := (microscope d s).guardOn (zone d s)

end

namespace Film

variable {t : Tune} {σ β ρ ι : Type} (c : Film t σ β ρ ι)

/-- Nominal head, complexified. -/
def metric (b : Score.Cases β ρ) : MF :=
  (c.scene b.2).metric

/-- Single-note part. We only accept the zero seed. -/
def part : Score.Part σ β ρ c.seat.packet := fun _ =>
  { pilot := fun b _ => pilot c.page (c.scene b.2)
    accepts := fun g => ∀ b x, Price (c.page.s 100000) (g b x - c.metric b x)
    takes := fun m => ∀ b n, m b n = 0 }

abbrev line : Score.Line σ β ρ c.note := c.part (0 : Fin 1)

theorem accepts : c.line.accepts c.metric := by
  intro b x
  rw [sub_self]
  exact Price.zero

def room : Score.Room β ρ where
  entry := c.page.s 160000
  fee := c.page.s 800000
  area := c.air

end Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
