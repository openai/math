module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Regular metric coefficients in the scroll

The `WSmooth` bounds on these imply unit size (job costs) on
the arena: the cusp weight is nonnegative, so we can recombine
pieces without loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

variable {c : Source.Config} {j : Job c}

open ER Tail Veil

public theorem Ground.m_nonneg [c.Ready] (hg : Ground j) : 0 ≤ j.m := /-impl-/
  hg.deck.good.source.m_positive.le

/-- From wedge-smoothness with the cusp exponent to regular bounds
(in arena costs). -/
public theorem smooth_metric_deck [c.Ready] (deck : j.root.Deck j.D)
    {G : Gauge} {I : Set ℝ} {f : ℋ TenF}
    (hf : WSmooth G j.D I 1 j.m f)
    {x : ℋ Pt} (hx : Ev (x ∈ j.arena ∧ x 0 ∈ I)) :
    G.Sym ⊤ f x (j.cost x) 1 := /-impl-/ by
  obtain ⟨_, hd⟩ := deck.nest.sturdy
  by_cases hs : Ev (x ∈ j.D.strip)
  · have hx' : Ev (x 0 ∈ I ∧ x ∈ j.D.strip ∧ x ∈ j.D.punct) := by
      evt [hx, hs]
      exact ⟨hx.2, hs, hx.1.2⟩
    apply (hf.strip (Ev.all hd.toSound) deck.good.source.m_positive.le hx').cost
    intro i
    apply Gauge.Dom.refl.congr_right
    evt [hs]
    rw [Job.cost, ite_eq_left hs]
  · replace hs := Ev.not_iff.mpr hs
    have hx' : Ev (x 0 ∈ I ∧ x ∈ j.D.wedge ∧ x ∉ j.D.strip) := by
      evt [hx, hs]
      exact ⟨hx.2, hx.1.1, hs⟩
    apply (hf.outside x hx').cost
    intro i
    apply Gauge.Dom.refl.congr_right
    evt [hs]
    rw [Job.cost, ite_eq_right hs]

public theorem Scroll.Packed.metric_coeff [c.Ready] {v : j.Venue}
    {K : Scale} {s : ℋ (Scroll c)} (hs : Scroll.Packed v K s) (hg : Ground j)
    {x : ℋ Pt} (hx : Ev (x ∈ j.arena)) (t : ℋ Tick) :
    K.g.Sym ⊤ (s.metric t) x (j.cost x) 1 := /-impl-/ by
  apply smooth_metric_deck (j := j) hg.deck (hs.chord t).now.metric
  evt [hx]
  exact ⟨hx, Set.mem_univ _⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
