module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Charges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Compass

/-!
# Extra criteria about halves

* Warp width at half budget, from the same ward criterion.
  This uses the margin in `cleared`. For families needing
  conditioning tokens.
* Passing sharp arc tests at duplicate labels under
  the lens's locality criterion, which tests germs only.
  No relation between label paths is needed a priori.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open DSL Stave ZoomCalc

class WardrobePlus : Prop where
  boost : ∀ [Zoom] {c : Costume K} {b}, c.Fit b → c.Paid →
    100 * (c.gear.cap + c.gear.η + c.gear.offset + c.gear.cost) ≤ c.gear.b →
    ∀ e, Warp.Quality (c.gear.b/2) c.gear.cost
      (fun v => ((c.sky.stave v).wing e).chart)
      (fun v => ((c.sky.stave v).wing e).warp)

namespace Lens

/-! ## Reprise of a ruling

Sharp paths for glider connectors can take advantage
of stationary duplicates of all the ray germs.
The sharp arc criterion of the lens (`Shot.Along`)
and tests on the shot geometry can be sent from ruling
to ruling using only the same `Shot.Local` criterion
as for matching finished lens factors (with trivial
affine motion). In particular the tests ask for arc
properties of samples throughout some widths, but for
sending them we don't need a coherence test over those
widths; matching germs is enough.
-/

open Set
variable [Zoom]

/-- Some matched data at duplicate labels. -/
structure Selfsame (r : Gear) (f g' : Shot K) (a b : Coord K) : Prop extends
    Shot.Clear r f g' a b where
  loc : Shot.Local 1 0 f g' a b
  pos : f.chart.pos a = g'.chart.pos b
  g : f.g (f.chart.pos a) = g'.g (g'.chart.pos b)
  gradient : f.gradient a = g'.gradient b
  norm : f.norm a = g'.norm b
  time : f.time a = g'.time b
  dir : f.dir a = g'.dir b

/-- Exact locality of these data. See the filled-tube comparison
in `Lens.Compass`. -/
theorem Shot.Local.selfsame [ArcTheory] {r h f g a b}
    (c : Shot.Local 1 0 f g a b) (hf : Shot.Solo h r f) (hg : Shot.Solo h r g) :
    Selfsame r f g a b := by
  have e := c.tunnel hf hg
  have d := e.clear
  have m := e.bridge
  have y := m.tube.hit_id
  have z := m.tube.metric_id
  rw [e.left.center.zero, e.right.center.zero] at y z
  have w : f.gradient a = g.gradient b := by
    rw [Shot.gradient, Shot.gradient, d.core]
    apply congrArg
    funext i
    exact congrArg Prod.fst (m.tube.leaf i).symm
  have t : f.time a = g.time b := congrFun d.head 0
  exact {
    toClear := d
    loc := c
    pos := y
    g := z
    gradient := w
    time := t
    norm := by rw [Shot.norm, Shot.norm, z, w]
    dir := by rw [Shot.dir, Shot.dir, t, d.head] }

namespace Selfsame

theorem steady {f g : K → K} (h : Steady f) (e : ∀ t ∈ delta, f t = g t) :
    Steady g := fun t ht => e t ht ▸ e 0 zero_mem_delta ▸ h t ht

section
variable {r : Gear} {f g : K → Shot K} {a b : K → Coord K}

theorem follows (e : ∀ t ∈ delta, Selfsame r (f t) (g t) (a t) (b t))
    {s : K → K} (hs : ∀ t ∈ delta, s t ∈ uIcc 0 (a t).2)
    (h : Shot.Follows r f (fun t => ((a t).1, s t))) :
    Shot.Follows r g (fun t => ((b t).1, s t)) where
  hit d m := (h.hit d m).congr fun t ht => by
    dsimp only
    rw [(e t ht).hit (hs t ht) d m]
    have c := (e t ht).hit (hs t ht) High.zero High.zero
    rw [add_zero, add_zero] at c
    rw [c]
  g d m := (h.g d m).congr fun t ht => (e t ht).metric (hs t ht) d m
  det := steady h.det fun t ht => by rw [(e t ht).screen_segment (hs t ht)]
  diagonal := steady h.diagonal fun t ht => by rw [(e t ht).screen_segment (hs t ht)]

/-- Transport of sharp arc tests under pointwise duplication. -/
theorem along (e : ∀ t ∈ delta, Selfsame r (f t) (g t) (a t) (b t))
    (h : Shot.Along r f a) : Shot.Along r g b where
  tau ht := (e _ ht).loc.tau.symm.trans ((h.tau ht).trans (e _ zero_mem_delta).loc.tau)
  port ht := (e _ ht).loc.port.symm.trans ((h.port ht).trans (e _ zero_mem_delta).loc.port)
  ink ht := (e _ ht).loc.second
  route := by
    obtain ⟨σ, d, k, w⟩ := h.route
    refine ⟨σ, d, { k with
      finish := fun ht => (k.finish ht).trans (e _ ht).loc.snd
      into := fun ht => (e _ ht).loc.snd ▸ k.into ht }, ?_⟩
    intro j hj
    exact follows e (fun _ ht => k.into ht hj) (w j hj)
  tile d := (h.tile d).congr fun t ht => (e t ht).tile d
  u d m := (h.u d m).congr fun t ht => (e t ht).u d m
  q := h.q.congr fun t ht => (e t ht).loc.q
  p := h.p.congr fun t ht => (e t ht).loc.p
  angle ht := by
    rw [← (e _ ht).angle, ← (e _ zero_mem_delta).angle]
    exact h.angle ht
  root_change ht := by
    rw [← (e _ ht).screen, ← (e _ zero_mem_delta).screen]
    exact h.root_change ht
  opt := steady h.opt fun t ht => by rw [(e t ht).opt]
  core := steady h.core fun t ht => by rw [(e t ht).core]
  charge := steady h.charge fun t ht => (e t ht).charge
  rate := steady h.rate fun t ht => (e t ht).rate
  ratio_steady := steady h.ratio_steady fun t ht => (e t ht).ratio
  ratio ht := by
    rw [← (e _ ht).ratio, ← (e _ zero_mem_delta).ratio]
    exact h.ratio ht

end

end Selfsame
end Lens

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
