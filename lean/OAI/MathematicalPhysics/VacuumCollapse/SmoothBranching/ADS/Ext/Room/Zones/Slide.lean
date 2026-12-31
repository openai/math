module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Extending motion tests in a stationary solve

See ADS `rell`. To use the elliptic slide argument with prescribed
aperture, we have to extend our probe motion over a neighborhood,
remaining within the allowed motion.

* `Chamber`: probes constrained by radial pace.
* `Hush`: through a thin shoulder, pay attention also to the quiet
  level coordinate. The test region here avoids a terminal.
* `SlideTheory`: for using the stationary machinery with these probes.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

section
variable [Zoom]

structure Chamber.OK (c : Chamber) (h : K) : Prop where
  nonneg : 0 ≤ c.frame.T
  sigma : c.frame.σ ≠ 0
  shell : ∀ x ∈ c.region, |radius x - 3| ≤ 0.5
  stable : ∀ x ∈ c.region, disc c.frame.T x ⊆ c.region
  patch : ∀ x ∈ c.region, Ell.Patch h c.frame.T x

namespace Hush

/-- Good motion aperture at rate p. -/
structure Clear (z : Hush) (p : ℝ) : Prop where
  width : 0 < z.width
  edge : 0 ≤ z.edge
  room : 1000*z.edge ≤ p
  ann : ∃ b : T.Glide.Ann K, b.Regular z.edge ∧ z.level = b.level
  stable : ∀ x ∈ z.away, disc (p/2) x ⊆ z.away

structure OK (z : Hush) (h : K) (p : ℝ) : Prop extends z.Clear p where
  low : Low p h

def series (z : Hush) (p step : ℝ) : Weather :=
  ⟨fun i => z.quiet (p + i*step)⟩

variable {z : Hush} {h : K} {p q : ℝ}

theorem Clear.mono (h : z.Clear p) (hp : p ≤ q) : z.Clear q :=
  ⟨h.width, h.edge, h.room.trans hp, h.ann,
    fun _ hx _ hy => h.stable _ hx (disc_anti (by gcongr) hy)⟩

theorem Clear.nonneg (h : z.Clear p) : 0 ≤ p :=
  le_trans (mul_nonneg (by norm_num) h.edge) h.room

theorem OK.mono (hz : z.OK h p) (hp : p ≤ q) : z.OK h q :=
  ⟨hz.toClear.mono hp, hz.low.mono hp⟩

theorem quiet_anti (z : Hush) : Antitone z.quiet :=
  fun _ _ e _ ha => ⟨ha.1, ha.2.1, fun _ ht => (ha.2.2.1 _ ht).mono e,
    fun hn _ ht => (ha.2.2.2 hn _ ht).mono e⟩

end Hush

def contractPath (u : K) (a : K → Pin) : K → Pin :=
  fun t => ((a t).1, Station.contract u (a t).2)

end

class SlideTheory : Prop where
  contract_arc : ∀ [Zoom] {a : K → Pin} {u : K} {p : ℝ},
    Arc a → u ∈ Set.Icc 0 1 → 0 ≤ p → (∀ t ∈ delta, High p (a t - a 0)) →
    (∃ t ∈ delta, |radius (a t).2 - 3| ≤ 0.5 ∧ 2 ≤ |(a t).2 3|) →
    Arc (contractPath u a) ∧ ∀ t ∈ delta,
      radius (contractPath u a t).2 = radius (a t).2 ∧
      High p (contractPath u a t - contractPath u a 0)
  chamber : ∀ [Zoom] {c : Chamber} {h}, c.OK h → Test c.probes
  extend : ∀ [Zoom] {c : Chamber} {h}, c.OK h → ∀ a ∈ c.probes,
    ∃ V, Station.Extension h c.probes a c.frame.T V
  hush : ∀ [Zoom] {z : Hush} {p}, z.Clear p → Test (z.quiet p)
  quiet : ∀ [Zoom] {z : Hush} {h p}, z.OK h p → ∀ a ∈ z.quiet p,
    ∃ V, Station.Extension h (z.quiet p) a (p/2) V ∧
      ∀ t ∈ delta, ∀ y ∈ disc (p/2) (a 0).2, Price p (V t y)

theorem Hush.Clear.weather_ok [Zoom] [SlideTheory]
    {z : Hush} {p step : ℝ} (h : z.Clear p) (hs : 0 ≤ step) :
    (z.series p step).OK where
  test i := SlideTheory.hush (h.mono (le_add_of_nonneg_right (by positivity)))
  antitone _ _ hij := z.quiet_anti (by gcongr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
