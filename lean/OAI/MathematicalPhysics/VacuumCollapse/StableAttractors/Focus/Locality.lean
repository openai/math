module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Progress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Neighbors

-- internal

/-!
# Locality API at a tick

For assembling solutions (`Second.Focus.Formal`). Small facade over `Neighbors`:
backend engineering can be entirely out of sight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

variable {c : Source.Config} {j : Job c} {w d : ℋ (World j)}
variable {v : j.Venue} {K : Scale} {pin : Bool} {b : ℝ} {e : Tick} {u : ℋ (Harp j)}
variable {r : ℋ Target}

open Set

lemma admissible_zero (j : Job c) (K : Scale) : Admissible j K Target.zero := /-impl-/
  adm_zero j K

namespace World

lemma Ends.primal {w : World j} {n : ℕ} (he : w.Ends ⟨n, false⟩) :
    w.primal = w := /-impl-/ by
  funext z
  by_cases hz : z.δ = true
  · rw [World.primal, ite_eq_left hz]
    exact (he z fun g => (by decide : ¬true ≤ false) (hz ▸ g.2)).symm
  · exact ite_eq_right hz

lemma Lite.congr {t : ℋ Tone} (h : Lite v K b w t)
    (he : Ev (w t.tick = d t.tick)) : Lite v K b d t := /-impl-/
  h.replace he

lemma lite_zero {t : ℋ Tone} (hn : Ev (t ≠ 0)) (he : Ev (w t.tick = 0)) :
    Lite v K b w t := /-impl-/
  Lite.zero hn he

lemma Opening.congr (h : Opening v K b e u w)
    (he : Agrees e w d) : Opening v K b e u d := /-impl-/
  h.replace he

lemma Halt.congr (h : Halt v b w)
    (he : Ev (w ⟨2, false⟩ = d ⟨2, false⟩)) : Halt v b d := /-impl-/
  h.replace he

variable [c.Ready]

lemma Runs.lite (hg : Ground j) (hv : v.Sound) (hb : b ∈ Ico 0 (j.w/8))
    (t : Tone) (h : Runs v K b e u r w t.tick) :
    Lite v K b w t := /-impl-/
  h.toLite ⟨hg, hv⟩ hb

/-- At primal and low variation ticks, retarget at no cost. -/
lemma Runs.target (hg : Ground j) (hv : v.Sound)
    (hr : Admissible j K r) (hw : Healthy v K pin b w)
    {z : Tick} (hz : z.δ = false ∨ z.n < 4)
    (h : Runs v K b e u Target.zero w z) :
    Runs v K b e u r w z := /-impl-/
  h.retarget hg hv hr hw hz

end World

namespace Track

variable [c.Ready] {s : Track j}

/-- The solution invariant at a tick depends only on the leaves
through that tick, in a healthy world. -/
lemma Fits.runs_congr (hf : s.Fits) (hw : s.Healthy w) (hd : s.Healthy d)
    {z : Tick} (h : s.Runs w z)
    (he : World.Agrees z w d) : s.Runs d z := /-impl-/
  hf.runs hw hd h he

/-- Zero variation works above a solved primal tick, with zero target. -/
lemma Fits.activate (hf : s.Fits) (hp : s.pin = true) (hr : Ev (s.r = Target.zero))
    (hw : s.Healthy w) (hq : Ev (w.primal = w))
    {n : ℕ} (h : s.Runs w ⟨n, false⟩) :
    s.Runs w ⟨n, true⟩ := /-impl-/
  hf.promote hp hr hw hq h

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
