module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Rider

-- internal

/-!
# The wedge regularity upgrade

[V] H3. From baseline hypotheses
(`Nominal`, `History`) to all-orders estimates (`Clear`, `LinClear`)
on the wedge. In the nonlinear case we ask also for ambient smoothness
through the punctured boundary (think: solution already upgraded on the
interior of a larger wedge). We then draw two linear conclusions:

* for a repaired representative;
* for the actual linearization if smooth through the punctured boundary.

For applying the larger-wedge trick we always get interior regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Nominal

set_option autoImplicit false

public section
noncomputable section

open Wedge Aug Set Tail
variable {c : Source.Config} [c.Ready] {s : Station c}

variable {G : Gauge} {D : ℋ Drum} {p : ℋ (Play c)}
variable {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
variable {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

theorem full_slots (h : Nominal G s D p) (hs : s.Good) (t : ℋ ℝ) :
    G.Sym ⊤ p.slots t 1 1 := /-impl-/ by
  have b : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨h, hs⟩
  exact b.full_slots t

open Classical in
/-- Interior regularity on the wedge. -/
theorem crude (h : Nominal G s D p) (hs : s.Good)
    {y : ℋ (X 4)} (hy : Ev (y ∈ interior D.wedge)) :
    G.Sym ⊤ p.g (p.phi y) (fun _ => 1 / if y ∈ D.strip then D.ρ y else 1) 1 := /-impl-/ by
  have b : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨h, hs⟩
  exact b.warm.crude y ((Ev.all trivial).and hy)

/-- Nonlinear upgrade on a solution smooth through the punctured boundary,
e.g. by the interior result on a larger wedge. -/
theorem clear_reg (h : Nominal G s D p) (hs : s.Good)
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ D.wedge ∩ D.punct) → UCAt ⊤ p.g (p.phi y)) :
    Clear G s.v D p := /-impl-/ by
  have b : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨h, hs⟩
  exact b.regular_clear (fun y hy => hg y (hy.mono (·.2)))

/-- Linear upgrade with extension (still only past times). -/
theorem upgrade (hp : Nominal G s D p) (hs : s.Good)
    (hc : Clear G s.v D p) (hw : Envelope G s.v.κ I w)
    (hx : History G D p I w u x)
    (hf : WSmooth G D I w (order c - 1) (u.force ∘ p.phi)) :
    LinClear G s.v D p I w u (extendRun p x) := /-impl-/ by
  have h : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨hp, hs⟩
  have l := h.smooth_case hw hx hf
  exact l.linClear hc l.repair

/-- Linear upgrade of a run itself, if smooth through the punctured boundary. -/
theorem upgrade_reg (hp : Nominal G s D p) (hs : s.Good)
    (hc : Clear G s.v D p) (hw : Envelope G s.v.κ I w)
    (hx : History G D p I w u x)
    (hf : WSmooth G D I w (order c - 1) (u.force ∘ p.phi))
    (hg : ∀ y : ℋ (X 4), Ev (y 0 ∈ I ∧ y ∈ D.wedge ∩ D.punct) → UCAt ⊤ x.g (p.phi y)) :
    LinClear G s.v D p I w u x := /-impl-/ by
  have h : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨hp, hs⟩
  have l := h.smooth_case hw hx hf
  exact l.linClear hc (l.actual_rep hg)

/-- Interior regularity of the actual run; for use in a larger wedge. -/
theorem upgrade_open (hp : Nominal G s D p) (hs : s.Good)
    (hw : Envelope G s.v.κ I w)
    (hx : History G D p I w u x)
    (hf : WSmooth G D I w (order c - 1) (u.force ∘ p.phi)) :
    ∀ y : ℋ (X 4), Ev (y 0 ∈ I ∧ y ∈ interior D.wedge) →
      UCAt ⊤ x.g (p.phi y) := /-impl-/ by
  have h : Loft.Good (c := c) ⟨G, s, D, p⟩ := ⟨hp, hs⟩
  exact fun y hy => ((h.smooth_case hw hx hf).relief.crude y hy).uc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Nominal
