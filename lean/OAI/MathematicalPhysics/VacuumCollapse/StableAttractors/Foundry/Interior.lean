module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Foundry interior margin tools

Lemmas on site, horizon and ray. Used during
installation and for the consequences for installed stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

open scoped Accelerate FastAdditive

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

section
open StableAttractors.Extensions

variable {S : Station c} {d : Passage.Design} {x : X 4}

lemma site_inside (hr : S.Roomy d) :
    ∀ᶠ x in 𝓝 d.site, gap (S.H .inner) x < 0 :=
  (Metric.eventually_nhds_iff.mpr ⟨_, hr.tube.radius, fun _ hx =>
    (hr.tube.region _ (subset_closure (hr.tube.site _ hx.le))).2.1⟩)

variable (hs : S.Good)
include hs

lemma periodic_dist_ray : Periodic (fun x => dist x (S.orbit.ray (x 0))) S.L := by
  change Periodic _ S.orbit.L
  intro x
  simp only [Pi.add_apply, X.cons_zero, hs.solves.charts.ray_shift_one, dist_add_right]

variable [c.Ready]

lemma off_center (hx : gap (S.H .inner) x < 0) :
    X.tail (S.orbit.psi x) ≠ focus := by
  intro h
  have h₁ : S.orbit.ray (S.orbit.psi x 0) = x := by
    unfold Aug.Play.ray
    rw [← h, X.cons_tail, hs.solves.charts.phi_psi]
  exact hx.ne (h₁ ▸ hs.gap_ray _)

omit hs in
lemma deck_inside {D} (d : S.Deck D) (hx : gap (S.H .inner) x < 0) :
    S.orbit.psi x ∈ D.wedge ∩ D.punct := by
  refine ⟨d.nest.inside x hx.le, ?_⟩
  change X.tail (S.orbit.psi x) ≠ D.o
  rw [d.sound.center]
  exact off_center d.good hx

/-- Smoothness everywhere strictly inside the horizon. -/
lemma inside_regular (hx : gap (S.H .inner) x < 0) :
    TemporalAt ⊤ (S.G .inner) x := by
  refine ⟨?_, (hs.geo.good.good _ _ (hs.inside_tube hx.le)).eventually_temporal⟩
  obtain ⟨D, h, _⟩ := hs.exists_deck
  have ht : CAt ⊤ (S.g .inner) x := interior_subset (h.lab
    ⟨_, deck_inside h hx, hs.solves.charts.phi_psi _⟩)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mp ht s(i, j)

omit hs in
lemma cv_near {E : Type*} [PseudoMetricSpace E] {ε : ℋ ℝ} (he : Cv ε 0)
    {x y : ℋ E} {a : E} (hx : Cv x a) (hy : Ev (dist x y ≤ ε)) : Cv y a :=
  hx.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hy he)

/-- Station charts robust in soft comparison. -/
lemma soft_charts_cv {T : ℋ (Station c)} {ε : ℋ ℝ} (he : Cv ε 0)
    (h : Ev (Station.soft ε S T)) {y : ℋ (X 4)} (hy : Cv y x) :
    Cv (T.orbit.phi y) (S.orbit.phi x) ∧ Cv (T.orbit.psi y) (S.orbit.psi x) := by
  have ht := tendsto_pi_nhds.mp hy 0
  have cf : Cv (T.frame (y 0)) (S.frame (x 0)) :=
    cv_near he ((hs.frame_ode _).continuousAt.tendsto.comp ht) (h.mono fun h =>
      (dist_le_pi_dist (tape 5 S.frame (y 0)) (tape 5 T.frame (y 0)) ⟨[], by simp⟩).trans (h.frame _))
  have cp := cf.fst_nhds.prodMk_nhds hy.xtail
  have v : (S.frame (x 0)).1.Valid := hs.frame_valid _
  exact ⟨ht.xcons ((v.smooth_fwd _).continuousAt.tendsto.comp cp),
    ht.xcons ((v.smooth_back _).continuousAt.tendsto.comp cp)⟩

end

namespace Anchor.Good

variable {κ : ℝ} {a : Anchor c} (h : a.Good κ)
include h

lemma roomy : a.s.Roomy a.d := by
  obtain ⟨_, hr, hr'⟩ := h.room
  exact hr' a.s h.good rfl rfl ((Station.soft.refl _).mono hr.le)

variable [c.Ready]

lemma site_regular : TemporalAt ⊤ (a.s.G .inner) a.d.site :=
  inside_regular h.good (site_inside h.roomy).self_of_nhds

end Anchor.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
