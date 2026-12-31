module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Neighbors
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Volume

-- internal

/-!
# Exterior wave API for starting and propagating solutions

Positive tick, nonzero harmonic: the fast equation is solved exactly by
amplitude transport. Expose also the bounds on the driver; the incoming
analysis takes care of weighted bounds not provided here.

Also some quiet rules for starting expansions. Facade over
`Conductor` and `Volume` (so these needn't be exposed imports).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
public section
noncomputable section

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {s : Track j}

open ER Corner Set Rows

lemma Ground.ink (h : Ground j) (K : Scale) (pin : Bool) :
    Ink.Suitable j K pin 0 j.ink := /-impl-/ by
  refine ⟨h.ink_apt K, Ev.all (by simp), ?_⟩
  evt []; simpa [Rhythm] using! h.ink_per

lemma Scene.null_amp (hs : Scene v) : v.AmpRoute 0 0 := /-impl-/
  hs.amp_zero

namespace World.Shape

variable {pin : Bool} {w d : World j}
variable (hw : Shape v pin w) (hd : Shape v pin d) (hs : Scene v) {t : Tone}

include hw hs

/-- If the chord and ink at this tick are quiet, the node
background at this tone is as for the resting coil. -/
lemma bg_rest (b : ℝ)
    (hq : t ≠ 0 → (w t.tick).chord = 0 ∧ (w t.tick).ink = 0)
    (i : j.Id) (n : ℤ) (l : BG) :
    coef t (w.coil i n (.bg l)) =
      coef t (Coil.rest (v.hub i b) (.bg l)) := /-impl-/ by
  simp only [Coil.rest, Face.const, coef_C]
  split
  · subst t; exact funext (hw.bg_base hs b i n l)
  · obtain ⟨hg, hi⟩ := hq ‹_›
    funext x
    cases l with
    | bulk k =>
      rw [bg_bulk, ep_g, hg]
      split; exact Complex.ofReal_zero; rfl
    | port k =>
      rw [bg_port, ep_d, hi]
      split; exact Complex.ofReal_zero; rfl

lemma quiet_eik
    (hq : ∀ z ≤ t.tick, z ≠ 0 →
      (w z).chord = 0 ∧ (w z).ink = 0 ∧ (w z).phase = 0) :
    Eik v w t := /-impl-/
  hw.still_eik hq hs

/-- For quiet slow fields (positive ticks through this tick)
and no lower waves, homogeneous transport suffices at a nonzero
harmonic, and there's no further condition at mean. -/
lemma quiet_wave
    (hq : ∀ z ≤ t.tick, z ≠ 0 →
      (w z).chord = 0 ∧ (w z).ink = 0 ∧ (w z).phase = 0)
    (ha : ∀ i : Tone, i.tick < t.tick → w.scroll.A i = 0)
    (hdark : Dark v (j.w/2) w)
    (h : t.k ≠ 0 → v.AmpRoute (w.scroll.A t) 0) :
    Wave v w t := /-impl-/
  hw.still_wave hq hs ha hdark h

omit hs [c.Ready] in
lemma wave_opp (h : Wave v w t) : Wave v w t.opp := /-impl-/
  hw.wave_flip h

include hd

/-- Correct the wave equation with an amplitude increment. -/
lemma fast_fill (hk : t.k ≠ 0)
    (he : ∀ z < t.tick, Parallel w d z)
    (hdark : Dark v (j.w/2) d)
    (h : v.AmpRoute (d.scroll.A t - w.scroll.A t) (w.gapA t)) :
    Wave v d t := /-impl-/
  hw.solve_amp hd hs hk he hdark h

/-- Preserve the wave equation under homogeneous amplitude increment. -/
lemma fast_add (h : Wave v w t) (hk : t.k ≠ 0)
    (he : ∀ z < t.tick, Parallel w d z)
    (hdark : Dark v (j.w/2) d)
    (ha : v.AmpRoute (d.scroll.A t - w.scroll.A t) 0) :
    Wave v d t := /-impl-/
  hw.add_amp hd hs h hk he hdark ha

end World.Shape

lemma Track.Fits.amplitude_source (hf : s.Fits) {w : ℋ (World j)}
    (hw : s.Healthy w) {t : Tone} (hk : t.k ≠ 0) :
    Idle s.v s.K (s.pin && t.δ) (w.gapA t) ∧ Aim s.v s.b (w.gapA t) := /-impl-/ by
  refine ⟨hf.idle_a hw t, fun a ha => ?_⟩
  evt [hw.shape, hw.dark ha] with hs hd
  exact fun x hx hn => hs.gap_dark hx hk (hd x hx hn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
