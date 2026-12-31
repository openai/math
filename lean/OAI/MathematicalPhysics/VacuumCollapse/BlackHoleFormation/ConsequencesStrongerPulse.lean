module

public import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ClockBounds
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparing two pulse strengths on the same segment

The last three conclusions of `strongerPulse` compare two points on a
straight segment. The mass is measured on an
asymptotically flat end in the indicated development.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

open SmoothBranching
open Set Filter MeasureTheory

private theorem increases {f : ℝ → ℝ} {l u : ℝ}
    (h : ∀ b ∈ Ioo l u, 0 < deriv f b) : StrictMonoOn f (Ioo l u) :=
  strictMonoOn_of_deriv_pos (convex_Ioo l u)
    (fun x hx => (differentiableAt_of_deriv_ne_zero (h x hx).ne').continuousAt.continuousWithinAt)
    (by simpa only [interior_Ioo] using h)

public theorem strongerPulse :
    ∃ c > 0, ∀ᶠ j : ℕ in atTop, ∃ k : Law.Parameters,
      k.profile.lo < k.profile.hi ∧
      k.profile.band ⊆ Ioo (100 * (j : ℝ) - 152) (2000 * j) ∧
      c * j ≤ volume.real k.profile.band ∧
      ∀ G, NP.Alt.Sphere.Frame G → ∀ (q : ℕ) (T : SNews →L[ℝ] V q),
      ∃ (F : Family) (p : SNews → ℝ × V 3 → V 4),
        F.Valid j G .line T ∧ F.Laws .line k ∧
        (∀ s ∈ F.pages .line, ∀ z ∈ F.block,
          let sol := (F.series s).sol z
          HasADM sol.g sol.R (p s z)) ∧
        ∀ s ∈ F.pages .line, ∀ y ∈ F.ball,
        ∀ a ∈ Ioo F.l 1, ∀ b ∈ Ioo F.l 1, a < b →
          let first := (F.book.f s (a, y)).val
          let second := (F.book.f s (b, y)).val
          restMass (p s (a, y)) < restMass (p s (b, y)) ∧
          (∀ N, rad N = 1 → first.energy N < second.energy N) ∧
          first.memory = second.memory := by
  obtain ⟨c, hc, h⟩ := manuscriptClockBounds
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with j hj
  obtain ⟨k, order, band, width, families⟩ := hj
  refine ⟨k, order, band, width, ?_⟩
  intro G frame q T
  obtain ⟨F, valid, laws⟩ := families G frame .line q T
  obtain ⟨p, power, adm⟩ := valid.power
  refine ⟨F, p, valid, laws, ?_, ?_⟩
  · intro s hs z hz
    exact (adm s hs z hz).mono False.elim
  intro s hs y hy a ha b hb hab
  have strength (t) (ht : t ∈ Ioo F.l 1) :=
    power.strength rfl s hs.1 (t, y) ⟨ht, hy⟩
  have memory (t) (ht : t ∈ Ioo F.l 1) :=
    valid.chart.memory s hs.1 (t, y) ⟨ht, hy⟩
  refine ⟨?_, ?_, ?_⟩
  · exact increases (f := fun t => restMass (p s (t, y)))
      (fun t ht => (strength t ht).mass) ha hb hab
  · intro N hN
    exact increases (f := fun t => (F.book.f s (t, y)).val.energy N)
      (fun t ht => (strength t ht).energy N hN) ha hb hab
  · exact (memory a ha).trans (memory b hb).symm

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
