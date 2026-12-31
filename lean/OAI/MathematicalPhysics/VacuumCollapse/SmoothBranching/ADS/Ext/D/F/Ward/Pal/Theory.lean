module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.PalPlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Amber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Carmine

/-!
# Quadratic calibration

ADS `demit`. Balance launch and quadratic reading given observation
conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Forecast] [Zoom]

/-- Balance launch. (The launches at `shoot` are not used.) -/
structure Launcher (f : Gateway) where
  cast : WardRow f → Rail f
  pedestal : f.Glider → K

structure Launcher.Valid {f : Gateway} (L : Launcher f) (q : Glider.Book f) : Prop where
  cast {x} : WardRow.Path f x → Rail.Ready (fun t => L.cast (x t))
  pin {x} : WardRow.Valid f x → Price 0 x → FlatPin f (L.cast x).pin
  pedestal : Lifts L.pedestal
  bright : Bright f q
  paints {x} : WardRow.Valid f x → Price 0 x →
    Paints f q L.pedestal x (L.cast x).pin (L.cast x).trace

/-- Availability of calibrated launch data. -/
theorem launch [ArcTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    [SW.Theory] [Geo.MeridianTheory]
    {b : Pict.House} {u : Fan.Ash b.active} {f : Gateway}
    {q : Glider.Book f} {w : Sweep b f} (v : w.Valid u q) :
    ∃ L : Launcher f, L.Valid q := by
  have V := v.prepped.usable
  have S : Amber.Sun q := ⟨V, v.prepped.ok.pilot⟩
  refine ⟨⟨fun x => ⟨Amber.pin q x, Carmine.launch f x, fun _ _ => 0⟩,
    Amber.pedestal q⟩, ?_, fun _ => S.pin_flat, S.lift_pedestal,
      ⟨S.wave_price, fun u j h _ => Amber.shaft_budget V u j h,
        fun _ _ => Carmine.wireK V⟩,
      fun h p => ⟨Carmine.sharp V p, S.time h p, Carmine.flow V h p⟩⟩
  intro x X
  refine ⟨fun t => ?_, S.lift_pins X, Carmine.lift_launches V X, .const _,
    Amber.pin_hol X q, Carmine.launch_hol X,
    fun _ _ _ _ => .const _⟩
  have h := X.valid t
  have p := X.price t
  exact ⟨⟨Amber.pin_beats h q, Carmine.trace_at V h,
      fun l => ⟨fun n => (n rfl).elim, fun n => (n rfl).elim, fun _ _ _ _ _ => .const _,
        fun _ _ => rfl⟩, fun _ _ _ _ => rfl, S.lift_pin h, Carmine.lift_launch V h, .const _⟩,
    S.pin_price p, Carmine.launch_price V p, fun _ _ => Price.zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal
