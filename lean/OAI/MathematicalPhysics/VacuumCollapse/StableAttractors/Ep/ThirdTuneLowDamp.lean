module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineLowBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI

-- internal

/-!
# Damping persists under the low pass

Using the fixed nominal norm fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance Price Tactic.Generic
open ER

-- begin internal

private def robust [Epoch] [Cur] (x : X 4) (δ : ℝ) : Prop :=
  ∀ g c, dist g (g0 x) ≤ δ → ‖c‖ ≤ δ →
    Strict g (frozenStar.a x) c (Region.interior.norms x) (grad4 Region.interior.norms x)

private theorem half_bound {E : Type} [NormedAddCommGroup E] {u : ℋ E} {r q : ℝ}
    (hr : 0 < r) (hu : K.g.Dom u (1 * K.val ^ q)) (hq : q < 0) :
    Ev (‖u‖ ≤ r / 2) := by
  dominance only [hr, hu, hq]

private theorem persist : Usually (∃ δ : ℝ, 0 < δ ∧ Ev (∀ x ∈ work 55,
    robust x δ ∧ frozenStar.Damped gStar Region.interior.norms x ∧
      frozenStar.Damped g0 Region.interior.norms x)) := by
  generic e =>
    have : Ladder := demand% ladder
    have cli := demand% Fill.climate
    obtain ⟨r, hr, him⟩ := (cli.temper .interior).resilient
    refine ⟨r / 2, half_pos hr, Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_⟩
    have hx' : Ev (x ∈ work 60) := hx.mono fun h => mono_work (by norm_num) h
    have : LowBook := demand% lowBook
    have hg : Ev (dist (gStar x) (g0 x) ≤ r / 2) := by
      simp_rw [dist_eq_norm]
      exact half_bound hr (LowBook.gap x trivial).val (by price only)
    have hs : Ev (‖(station.law .inner).C gStar x‖ ≤ r / 2) :=
      half_bound hr ((demand% Fill.nominal).c x hx').val (by price only)
    have hz : Ev (‖frozenStar.C g0 x‖ ≤ r / 2) :=
      half_bound hr ((demand% low_nominal).2.1 x hx).val (by price only)

    -- Identify the settings and spend the resilience margin.
    evt [hx', him, hg, hs, hz, (demand% tunedFIR).now, cli.aux_i] with
      hx' him hg hs hz ht ha
    have he : frozenStar.a x = Region.interior.aux x := by
      rw [ht.frozen]
      exact (ha hx'.1).symm
    have hs' : ‖frozenStar.C gStar x‖ ≤ r / 2 := by
      rw [ht.frozen]
      exact hs
    have hi : ‖Region.interior.frozen.C gStar x‖ ≤ r / 2 := by
      unfold Frozen.C at hs'
      rw [he] at hs'
      exact hs'
    have rb : robust x (r / 2) := by
      intro g c h1 h2
      rw [he]
      refine (him x hx').2.robust g _ c ?_ ((dist_self _).le.trans hr.le) ?_
      · exact (dist_triangle_right g (gStar x) (g0 x)).trans
          ((add_le_add h1 hg).trans (add_halves _).le)
      · exact (dist_le_norm_add_norm c _).trans
          ((add_le_add h2 hi).trans (add_halves _).le)
    exact ⟨rb, rb _ _ hg hs', rb _ _ ((dist_self _).le.trans (half_pos hr).le) hz⟩

-- end internal

/-- Robust even to perturbing metric and tension by a small absolute constant. -/
theorem low_strict :
    Usually (∃ δ : ℝ, 0 < δ ∧ Ev (∀ x ∈ work 55, ∀ g c,
      dist g (g0 x) ≤ δ → ‖c‖ ≤ δ →
      Strict g (frozenStar.a x) c (Region.interior.norms x)
        (grad4 Region.interior.norms x))) := /-impl-/ by
  generic e =>
    obtain ⟨δ, hδ, h⟩ := demand% persist
    exact ⟨δ, hδ, h.mono fun h x hx => (h x hx).1⟩

/-- The fixed settings give damping for both original filled and low metric. -/
theorem low_damped :
    Usually (Ev (∀ x ∈ work 55,
      frozenStar.Damped gStar Region.interior.norms x ∧
      frozenStar.Damped g0 Region.interior.norms x)) := /-impl-/ by
  generic e =>
    obtain ⟨_, _, h⟩ := demand% persist
    exact h.mono fun h x hx => (h x hx).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
