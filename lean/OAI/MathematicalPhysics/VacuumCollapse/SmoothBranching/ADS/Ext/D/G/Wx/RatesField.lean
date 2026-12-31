module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesNative

/-!
# The field of weather probes

For the variable-width steps in ADS `dann`. Basic properties of probe
geometry and rates. This file doesn't require the particular roofs:
in particular, movement within activation zones isn't treated here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

structure Airspace (y : Slip) (b : Ann K) : Prop where
  /- Field and cartesian transfer -/
  le_kappa {x} : x ∈ field y → y.nextDialPrices.W ≤ kappa y x
  widen {x} : x ∈ field y → disc y.nextDialPrices.W x ⊆ field y
  band {p} : p 2 ∈ field y → p ∈ b.pocketBand
  tube {X} : b.level X ∈ field y → X ∈ b.tube

  /- Warm -/
  warm_legit {x} : x ∈ field y → Legit y (warmGauge y (warmRate y x)) x
  warm_eq {x} : x ∈ field y → ∀ z ∈ disc (warmWidths y x 2) x,
    z ∈ field y ∧ warmRate y z = warmRate y x ∧ warmWidths y z = warmWidths y x
  warm_box_chart {p} : p 2 ∈ field y →
    Hol b.pocketChart (box (warmWidths y (p 2)) p) ∧
    Set.MapsTo b.pocketChart (box (warmWidths y (p 2)) p)
      (disc (0.759 * y.nextDialPrices.W) (b.pocketChart p))

  /- Active and day. No roof hypotheses. -/
  active_move {down s A p} : s ∈ active y down → Probe b s A p →
    Arc (b.pocketChart ∘ p) ∧
    let z := fun t => (A t, b.pocketChart (p t))
    Set.MapsTo z delta (disc (y.x * y.page.v 230) (z 0))
  day_legit {T B} : Day y T B → ∀ x, Legit y (dayGauge y T B) x
  active_day {T B} : Day y T B → ∀ down, Covers (active y down) (day y T B)

class SkyTheory : Prop where
  air [Request] [Design] [Forecast] [Zoom] {y b} : Climate y b → Airspace y b

namespace Climate
export SkyTheory (air)
end Climate

section

variable [SkyTheory]
  {X S : Type} [Arcs X] [Reps X S]
  {y : Slip} {b : Ann K}

theorem Climate.active_of_uniform (h : Climate y b)
    {f : KV 3 → KV 4 → X}
    (hf : UniformZ (y.x * y.page.v 230) (Function.uncurry f)) (down) :
    Test b (active y down) f := by
  intro s hs A p hp
  obtain ⟨cart,move⟩ := h.air.active_move hs hp
  exact hf.hol _ (hp.fair.arc.pair cart) move

theorem Climate.warm_of_uniform (h : Climate y b) {f : KV 4 → X}
    (hf : UniformZ (0.759 * y.nextDialPrices.W) f) :
    Test b (warm y) (fun _ => f) := by
  refine warmOn_test.mpr ?_
  intro A p hp
  obtain ⟨cart,move⟩ := h.air.warm_box_chart hp.zone.1.1
  exact hf.hol _ (cart hp.arc hp.move) (move.comp hp.move)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
