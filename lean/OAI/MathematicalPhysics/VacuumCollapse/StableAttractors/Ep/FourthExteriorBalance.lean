module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorCross -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Station equation and linear solver (EXLow)

Strip feedback and stress to get settings for an overlap-covariant
local equation; it's still solved at station from inlet through
infinitesimal values of the post marker. Transfer residual bounds
also in presence of negligible mismatch.

With these settings, solve also at station for the linearized equation
on each side (`solve_stationX`). Accuracy, slow caps and support
with margins, suitable for iteration.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price Tactic.Generic

open ER Cyl

/-- Echo periodicity of station auxiliary fields. -/
public theorem stationX_periodic :
    Usually (Ev (∀ s, Periodic (stationX s).a Δ)) := /-impl-/ by
  generic e =>
    exact EX.aux_periodic (demand% EX.reference)

/-- Station solves local equation on zones. -/
public theorem stationX_zero :
    Usually (∀ (b : ℋ ℝ), Cv b 0 →
      Ev (∀ s, ∀ x ∈ zoneX s 0.25 b, (stationX s).F (station.g s) x = 0)) := /-impl-/ by
  generic e =>
    exact EX.quiet_zone (demand% EX.reference) (demand% rims) (demand% markersX)

/-- Transfer a small residual in acceleration across the overlap.
Assume the band-limited pair matches to negligible error there,
and is close to station in value at the given pair of points. -/
public theorem stationX_transfer :
    Usually (∀ (g : ℋ (Side → TenF)) (s : Side) (x : ℋ (X 4)) (c : ℝ),
      (∀ r, (View.all H _).Band 0 5 0 (g r)) →
      (View.of H over).Null (g s - pullTen (cross s) (g s.other)) →
      Ev (x ∈ over) →
      H.Bd (-0.02) (g s x - station.g s x) →
      H.Bd (-0.02) (g s.other (cross s x) - station.g s.other (cross s x)) →
      H.Bd c ((stationX s.other).F (g s.other) (cross s x)) →
      H.Bd c ((stationX s).F (g s) x)) := /-impl-/ by
  generic e =>
    exact EX.transfer (demand% EX.reference)

/-- Overlap match of auxiliary fields. -/
public theorem stationX_aux :
    Usually (Ev (∀ s,
      Set.EqOn (stationX s).a (pullAux (cross s) (stationX s.other).a) over)) := /-impl-/ by
  generic e =>
    have r := demand% EX.reference
    exact r.moving.mono (fun h => (EX.station_covariant h).aux)

/-- Slow source solver at station; acceleration normalization.

The slowly varying right side may have arbitrary echo-multiple period.
The output accuracy applies in the cylinder, at least through infinitesimal
values of the post marker. Within the indicated inlet range, one can prescribe
the retreat of inlet support, small with subpower inverse.

Proof: see Exact (`Anchored.exact_solver`, `Exact.smooth`).
-/
public theorem solve_stationX :
    Usually (∀ (s : Side) (a a' b T : ℋ ℝ) (d σ σ' : ℝ),
      Ev (0.25 ≤ a' ∧ a' < a ∧ a ≤ 60) → H.Lo 0 (a - a') →
      Cv b 0 → Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ) →
      0 ≤ σ → σ ≤ 0.000001 →
      σ + Epoch.tiny 28000000 ≤ σ' →
      ∀ f : ℋ TenF, Ev (PerX T f ∧ StartsX s a f) →
        (View.all H (X 4)).Band 0 σ d f →
        ∃ u : ℋ TenF, Ev (COn ⊤ u Set.univ ∧ PerX T u ∧ StartsX s a' u) ∧
          (View.all H (X 4)).Band 0 σ' (d + 0.001) u ∧
          (View.of H (zoneX s a' b)).Low (10^6 * lowX) (d - 10^6 * lowX)
            ((stationX s).linF (station.g s) u - f)) := /-impl-/ by
  generic e =>
    have mk := demand% markersX
    have r := demand% EX.reference
    have : Ladder := demand% ladder
    -- Error order j; solve at higher order m so blur can exploit the cap gap.
    let j := 10^6 * lowX
    let m := Epoch.num 28100000
    let k := m + 100
    have hm : 200 ≤ m := by unfold m; price only
    have hj : j+2 ≤ m := by unfold j lowX m; price only
    have hkl : k+2 ≤ Station.farLevel cfg := by
      change k+2 ≤ root/3
      have : 3 * (k+2) ≤ root := by unfold k m; price only
      omega
    have hl : k ≤ Station.farLevel cfg := by omega
    intro s a a' b T d σ σ' ha hg hb ht hs hsle hs' f hf hband
    have host := EX.station_host r s hkl
    have anc := host.e_wave r (by omega) hl
    have ex := anc.exact_solver (m := m) r mk (by omega) hl (by omega) (by omega)
    have hi : Ev (a ∈ Set.Icc 0.25 60) := by
      evt [ha]
      exact ⟨ha.1.trans ha.2.1.le, ha.2.2⟩
    have ha' : Ev (a' ≤ a) := by evt [ha]; exact ha.2.1.le
    have hp := (add_pos_of_nonneg_of_pos hs (Epoch.tiny_pos _)).trans_le hs'
    obtain ⟨u, hu, hc, he⟩ := ex.smooth mk ((anc.low r).lower (by omega)) hj hs hp
      hi ha' hg hb ht hf hband
    refine ⟨u, hu, hc.grow (by price only [hsle]), ?_⟩
    have hr := host.lin_germ r (stationX s) u (by evt [hu]; exact hu.1.lower le_top)
    have sub : Ev (zoneX s a' b ⊆ zoneX s 0.2 b) := by
      evt [ha]
      exact fun _ hx => ⟨hx.1, le_trans (by norm_num) (ha.1.trans hx.2.1), hx.2.2⟩
    refine ((he.restrict (View.of_sub sub)).grow ?_).germ fun x hx => ?_
    · apply EX.blur_budget hj (hsle.trans (by norm_num)) _ hs'
      · unfold j lowX m; price only
      · price only
    · change Ev (x ∈ _) at hx
      evt [hx, hr]
      exact (hr x hx.1).sub (Filter.EventuallyEq.refl ..)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
