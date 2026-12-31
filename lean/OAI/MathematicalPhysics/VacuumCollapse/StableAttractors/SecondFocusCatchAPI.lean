module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.OrbitHistory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Periodic linear response with boxed profile controls

By `MacroForce.restore`, use the seam grid to cancel the periodic obstruction.
The orbit estimates extracted from the grid control only finitely many derivatives,
but are enough to restrict to the deck and apply the tail upgrade (all derivatives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

variable {c : Config}

open Aug

namespace Station

variable {s : Station c}

/-- Monotonicity in support. -/
theorem Catch.mono {A B : Set (X 3)} (h : s.Catch A) (hAB : A ⊆ B) : s.Catch B := /-impl-/ by
  obtain ⟨n, g, hg, hs⟩ := h
  exact ⟨n, g, hg, fun z => (hs z).trans hAB⟩

theorem Good.catch_box [c.Ready] (h : s.Good) (hc : s.Controlled) :
    ∃ B, Box B ∧ s.Catch B := /-impl-/ by
  obtain ⟨n, g, hg⟩ := hc.grid h.host
  obtain ⟨B, hB, hs⟩ := hg.box
  exact ⟨B, hB, n, g, hg, hs⟩

end Station

namespace Focus.MacroForce

-- begin internal

section
open Tail

variable {j : Job c} (hg : Ground j) {n : ℕ} {g : Grid c n}
include hg

variable [c.Ready] (hw : g.Works j.root.orbit) (hs : ∀ z, tsupport (g.knob z) ⊆ j.box)
include hw

private structure Record (j : Job c) (g : Grid c n) (f : ER.TenF)
    (z : X n) (x : Run c ℝ) (r : ℝ) : Prop where
  knob : ‖z‖ ≤ r
  admits : j.root.orbit.Admits (workHi c) (0, g.knob z, f)
  orbit : j.root.orbit.LinOrbit (0, g.knob z, f) x
  bound : j.root.orbit.OrbitBound (0, g.knob z, f) x r

private theorem solve {K : Scale} {f : ℋ ER.TenF} (h : MacroForce j K false f) :
    ∃ (r : ℋ ℝ) (z : ℋ (X n)) (x : ℋ (Run c ℝ)), K.g.Dom r 1 ∧ Ev (Record j g f z x r) := by
  have hp := hg.deck.good.host
  obtain ⟨r, hr, hf⟩ := h.cost
  obtain ⟨M, -, hm⟩ := hw.orbit_bound hp Box.empty
  have hex : Ev (∃ z x, Record j g f z x (M*r)) := by
    evt [hf, h.rhythm] with hf hper
    let u : Feed ℝ := (0, 0, f)
    have hlow := hf.lower (show workHi c + 500 ≤ forceReg c by unfold workHi forceReg; omega)
    have hz : j.root.orbit.Admits (workHi c) 0 := .zero
    have hu : j.root.orbit.Admits (workHi c) u := ⟨⟨hz.profile, _, hlow⟩, .inl rfl⟩
    obtain ⟨z, x, hx, he, -⟩ := Play.grid_cycle hw hp (hu.lower work_working.2) hper
    have hb : Feed.Bound c ∅ (workHi c + 500) r (0 : Feed ℝ) :=
      Feed.Bound.zero.mono hf.nonneg
    obtain ⟨hz', hb'⟩ := hm u z x r hx he hu.profile rfl ⟨hb.speed, hb.support, hb.profile, hlow⟩
    have heq : u + g.control z = (0, g.knob z, f) :=
      Prod.ext (zero_add _) (Prod.ext (zero_add _) (add_zero _))
    rw [heq] at hx hb'
    exact ⟨z, x, hz', ⟨⟨hw.valid z, _, hlow⟩, .inl rfl⟩, hx, hb'⟩
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hex
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hz
  refine ⟨M*r, z, x, ?_, hx⟩
  simpa only [Real.rpow_zero] using hr.dom.const_mul M

variable {G : Gauge} {I : Set ℝ} {f : ℋ ER.TenF} {z : ℋ (X n)} {x : ℋ (Run c ℝ)}
    {r : ℋ ℝ} (hr : G.Dom r 1)

include hr

omit hg [c.Ready] in
private theorem knob (hh : Ev (Record j g f z x r)) (y : ℋ (X 3)) :
    G.Sym ⊤ (g.knob z) y 1 1 := by
  apply Gauge.Sym.of_one_cost (UCAt.of_ev (Ev.all ((hw.valid _).smooth _ trivial)))
  intro w _ _
  obtain ⟨M, hM⟩ := hw.knob_profile_bd w.length
  have hd : G.Dom z 1 :=
    hr.mono_left (by evt [hh]; exact hh.knob.trans (le_abs_self _))
  exact (hd.norm.const_mul M).mono_left
    (Ev.all (((hM _).bound w le_rfl _).trans (le_abs_self _)))

include hs

private theorem history (hh : Ev (Record j g f z x r)) (hi : Past I) :
    History G j.D j.base I 1 (0, g.knob z, f) x := by
  obtain ⟨_, hv⟩ := hg.scene
  apply hg.deck.restrict_history
  exact History.of_orbit (Ev.all hg.deck.good.host) (Ev.all hi) hr
    (hh.mono fun h => h.orbit) (hh.mono fun h => h.admits) (hh.mono fun h => h.bound)
    (Ev.all rfl) (knob hw hr hh)
    (contained_of_compact (φ := g.knob z) G hv.compact (fun x hx => (hv.packed x hx).1)
      (Ev.all (fun ha => hs z ha)))
    (Ev.all (fitsLow_of_packed hv.packed hg.deck.sound (hs _)))

private theorem clear (hh : Ev (Record j g f z x r)) (hi : Past I)
    (hf : WSmooth G j.D I 1 (order c - 1) (f ∘ j.base.phi)) :
    LinClear G j.root.v j.D j.base I 1 (0, g.knob z, f) (extendRun j.base x) :=
  hg.deck.upgrade (Envelope.one G hg.deck.good.source.pos.le I)
    (history hg hw hs hr hh hi) hf

omit hr in
private theorem restore_grid {K : Scale} (h : MacroForce j K false f) :
    ∃ (z : ℋ (X n)) (x : ℋ (Run c ℝ)), Restoration j K false f (g.knob z) x := by
  obtain ⟨r, z, x, hr, hh⟩ := solve hg hw h
  have hi := Past.univ
  have hl := (history hg hw hs hr hh hi).lin
  refine ⟨z, extendRun j.base x, Ev.all ⟨hw.valid _, hs _⟩, by simp, knob hw hr hh,
    ?_, ?_, ?_, clear hg hw hs hr hh hi h.smooth.now, ?_⟩
  · evt [hh]; exact hg.deck.extend_periodic hh.orbit.g
  · evt [hh]; exact hh.orbit.slots
  · evt [hl]; exact hg.deck.extend_lin hi hl
  · evt [hh, h.smooth.classic] with hh hf
    intro l
    exact clear hg hw hs (Gauge.Dom.const _) (Ev.all hh)
      (Past.Iio _) (hf l)

end

-- end internal

variable [c.Ready] {j : Job c} {K : Scale} {f : ℋ ER.TenF}
    (h : MacroForce j K false f) (hg : Ground j)
include h hg

theorem restore (hc : j.root.Catch j.box) : ∃ μ x, Restoration j K false f μ x := /-impl-/ by
  obtain ⟨_, _, hw, hs⟩ := hc
  obtain ⟨_, x, hx⟩ := restore_grid hg hw hs h
  exact ⟨_, x, hx⟩

theorem restore_stable (hs : j.root.Stable) : ∃ x, Restoration j K false f 0 x := /-impl-/ by
  obtain ⟨_, x, hx⟩ := restore_grid hg (hs.grid hg.deck.good.host)
    (fun _ => by change tsupport (0 : Source.Profile) ⊆ _; simp) h
  exact ⟨x, hx⟩

end Focus.MacroForce

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
