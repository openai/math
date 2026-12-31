module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Kino
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp.PatchPrism

/-!
# Core optics in a private year

Here keep the core phase-space representation (ADS `tprivate`),
with sharp dependence, as well as the numerical certificate.
The atmosphere is parametrized by three spectators, but drops
the third; fiber frequencies below use the first two.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Glide Bow Duhamel

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Net]

/-- Ring coordinates aligned with cylinder frequency axes. -/
structure Casting (l : Lamp) (d : Seat) (o : Bool) (c : Duhamel.Chart) : Prop where
  a : c.a = d.axis.e
  b : c.b = d.axis.f
  ℓ : c.ℓ = d.radius
  j : c.j = (d.mount o).b
  az (U) : c.α * U 1 = d.az U
  wind : c.wind = l.wind
  phase (U) : c.phase U = l.phase (d.time U) (d.az U)

def couple (γ : (Fin 3 → K) → Metric K) (p : Point) : Square K :=
  γ (Lamp.addSeat 0 p.1) p.2.1

structure Reel (m : Mount K) (c : Duhamel.Chart) (γ : (Fin 3 → K) → Metric K) :
    Prop where
  kino (v) : Kino m (γ v)
  coast {U} : mer U ≤ 3.6 → 1.25 * m.ℓ ≤ mer U →
    ∀ v i j, Price (0.62*hVal) (Bow.pd i (Bow.pd j (γ v)) U)
  rate {U} : mer U ≤ 3.6 → ∀ v h, Price 0 h → Price 0 (difZ (γ · U) v h)
  rate_deriv {U} : mer U ≤ 3.6 → ∀ i v h, Price 0 h →
    Price 0 (difZ (fun s => Bow.pd i (γ s) U) v h)

  metric : c.Metric (fun p => (couple γ p)⁻¹)
  rigid {U U'} : mer U ≤ 3.6 → c.mer U = c.mer U' →
    ∀ v v', Lamp.hue v + c.phase U = Lamp.hue v' + c.phase U' → γ v U = γ v' U'
  soft {U} : mer U ≤ 3.6 → ¬ Luma.Ring (c.mer U) → ∀ v v', γ v U = γ v' U

def Plays (l : Lamp) (b : Belt) (g : (Fin 3 → K) → Metric K) : Prop :=
  ∀ (d : Seat), d.belt = b → ∀ o, ∃ c,
    Casting l d o c ∧ Reel (d.mount o) c (fun v => d.metric (g v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
