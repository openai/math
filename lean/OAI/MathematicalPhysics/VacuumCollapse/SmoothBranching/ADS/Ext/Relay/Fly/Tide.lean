module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide

/-!
# Footprint bounds for A chords at the mouth

Here there is even exact level preservation. Upper tests can be far
above H thickness, aperture removals very deep into the kernel.
Cf. ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tide

set_option autoImplicit false

public section

open ZoomCalc T.Glide D D.Scope

variable [Request] [Design] [Forecast] [Zoom]
  {a : Ann K} {s : Slip} {w : Wing K} (h : Tide a s.dial w)
  {b t j : K}

local notation "d" => s.dial

include h

theorem fenced_above (hb : b ≤ 200 * (d).Hdiam) : Fenced w (above a b) := by
  intro x y sw hx
  rcases h.level sw with eq | deep
  · show Fuzzy b (a.level y)
    rw [eq]
    exact hx
  · exact Fuzzy.of_le (hb.trans deep.1)

omit h in
private theorem bound {u : K} (ht : t ≤ 99 * (d).Hdiam) (hu : Fuzzy u t) :
    u ≤ 100 * (d).Hdiam := by
  have pos := s.scale.Hdiam_pos
  have estimate := (hu.trans_right ht).coeff (by positivity)
    (show (1 : ℝ) < 100 / 99 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at estimate
  linarith only [estimate]

theorem fenced_strip (ht : t ≤ 99 * (d).Hdiam) : Fenced w (strip a b t) := by
  intro x y sw hx
  rcases h.level sw with eq | deep
  · change Fuzzy b (a.level y) ∧ Fuzzy (a.level y) t
    rw [eq]
    exact hx
  · exact False.elim (by linarith only [bound ht hx.2, deep.2, s.scale.Hdiam_pos])

theorem fenced_shady (ht : t ≤ 99 * (d).Hdiam) (lo : -1000 ≤ j) (hi : j ≤ 1000) :
    Fenced w (shady a d b t j) :=
  fun _ _ sw hx => ⟨h.fenced_strip ht sw hx.1,
    h.admit sw (bound ht hx.1.2) lo hi hx.2⟩

theorem whole_shady (ht : t ≤ 99 * (d).Hdiam) (hj : j ≤ 430) :
    Whole w (shady a d b t j) :=
  fun z hz light shine => h.canvas z light shine (bound ht hz.1.2)
    (fun ap => hz.2 (ap.mono s.scale.Δ_pos.le hj))

omit h in
private theorem not_far (hw : Weather a s) : 2 * (d).Ldiam ≤ 99 * (d).Hdiam := by
  have : (d).Ldiam ≤ (d).Hdiam := hw.diam_le .low
  linarith only [this, s.scale.Hdiam_pos]

theorem fenced_outer (hw : Weather a s) : Fenced w (outer a d b) :=
  h.fenced_shady (not_far hw) (by norm_num) (by norm_num)

theorem whole_outer (hw : Weather a s) : Whole w (outer a d b) :=
  h.whole_shady (not_far hw) (by norm_num)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tide
