module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLag
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagFast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitchBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

-- internal

/-!
# Lagrangians and disconjugacy (V B3, Passage)

Public lemmas on projection and transport, including through both
legs. Main results:

* `IsLag.disconjugate`: two slices cannot be conjugate if the
  segment admits a reference Lagrangian nonfocal throughout.
* `IsAttractor.nonfocal_fast`: fast Lagrangian projects with full
  rank at a generator.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Ray Filter Topology

section
variable {z : Phase 3} {L : Plane}

lemma isLag_vertPlane (z : Phase 3) : IsLag z vertPlane := /-impl-/
  lag_vert z

lemma IsLag.nonfocal_iff (h : IsLag z L) (hz : z.2 ≠ 0) :
    Nonfocal z L ↔ Projects 2 L := /-impl-/ by
  rw [h.proj_iff hz]
  constructor
  · rintro hn v ⟨hv, hv0⟩
    obtain ⟨c, hc⟩ := hn _ hv hv0
    exact mem_axial.mpr ⟨c, Prod.ext ((smul_zero c).trans (Eq.symm hv0)) hc.symm⟩
  · intro he v hv h0
    obtain ⟨c, rfl⟩ := mem_axial.mp (he ⟨hv, h0⟩)
    exact ⟨c, rfl⟩

lemma Nonfocal.exists (hn : Nonfocal z L) (h : IsLag z L) (hz : z.2 ≠ 0)
    (x : X 3) (hx : z.2 ⬝ᵥ x = 0) : ∃ p, (x, p) ∈ L := /-impl-/ by
  rw [← mem_baseSpace, h.baseSpace_eq hz ((h.nonfocal_iff hz).mp hn)]
  exact hx

lemma Projects.zero (L : Plane) : Projects 0 L := /-impl-/
  projects_iff.mpr (Nat.zero_le _)

lemma Projects.one_iff : Projects 1 L ↔ ∃ w ∈ L, w.1 ≠ 0 := /-impl-/ by
  constructor
  · rintro ⟨w, hw, hi⟩
    exact ⟨_, hw 0, hi.ne_zero 0⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨fun _ => v, fun _ => hv, linearIndependent_unique_iff.mpr he⟩

lemma Projects.mono {j k : ℕ} (hp : Projects k L) (h : j ≤ k) : Projects j L := /-impl-/
  projects_iff.mpr (h.trans (projects_iff.mp hp))

end

section
variable {g : GField} {a b : ℝ} {z : Phase 3} {L : Plane}

lemma IsLag.transport (h : IsLag z L) (seg : Flows g 0 a b z) :
    IsLag (flow g 0 a b z) (prop g a b z L) := /-impl-/
  lag_prop seg h

lemma prop_self : prop g a a z L = L := /-impl-/ by
  change L.map (rayJac _ _ _ _).toLinearMap = _
  rw [rayJac_self]
  exact L.map_id

-- begin internal

private lemma map_comp_eq {f g' h : Phase 3 →L[ℝ] Phase 3} (e : g' ∘L f = h) :
    (L.map f.toLinearMap).map g'.toLinearMap = L.map h.toLinearMap :=
  e ▸ (Submodule.map_comp f.toLinearMap g'.toLinearMap L).symm

-- end internal

lemma prop_change {c : ℝ} (seg : Flows g 0 a b z) (seg' : Flows g 0 a c z) :
    prop g b c (flow g 0 a b z) (prop g a b z L) = prop g a c z L := /-impl-/ by
  exact map_comp_eq (rayJac_change seg seg')

lemma vert_projects_iff (seg : Flows g 0 a b z) :
    Projects 2 (prop g a b z vertPlane) ↔
      SkyRank (fun p => (flow g 0 a b (z.1, p)).1) z.2 := /-impl-/
  (rayJac_can seg).rank seg.differentiableAt seg.start.snd_ne

lemma vert_symm (seg : Flows g 0 a b z)
    (h : Projects 2 (prop g a b z vertPlane)) :
    Projects 2 (prop g b a (flow g 0 a b z) vertPlane) := /-impl-/ by
  refine (prop_iff seg.symm (lag_vert _)).mpr fun v hv he => ?_
  rw [← rayJac_back seg v]
  exact (rayJac_can seg).axial_iff.mpr ((prop_iff seg (lag_vert _)).mp h _ he
    (by rw [rayJac_back seg]; exact hv))

/-- Even starting at focal times, projection of a transported
Lagrangian recovers on short punctured intervals. -/
theorem IsLag.eventually_projects (h : IsLag z L) (hg : Ray.Good g 0 a z) :
    ∀ᶠ b in 𝓝[≠] a, Projects 2 (prop g a b z L) := /-impl-/
  Disconj.recover h hg.flows

/-- No conjugacy along a segment with a reference nonfocal plane. -/
theorem IsLag.disconjugate (h : IsLag z L) (seg : Flows g 0 a b z) (hab : a ≠ b)
    (hn : ∀ t ∈ uIcc a b, Projects 2 (prop g a t z L)) :
    Projects 2 (prop g a b z vertPlane) := /-impl-/ by
  exact Disconj.disjoint hab fun t ht => ⟨h, seg.mono ht, hn t ht⟩

end

section
variable {g : Pair} {s : Side} {u t : ℝ} {z : Phase 3} {L : Plane}

lemma IsLag.transfer (h : IsLag z L) (hg : Good 3 g)
    (he : Exits g u z) (ht : Window g s u t z) :
    IsLag (through g s u t z) (relay g s u t z L) := /-impl-/ by
  exact ((Ride.mk he hg).can ht).lag h

lemma relay_change (hg : Good 3 g) (he : Exits g u z) (ht : Window g s u t z)
    {t' : ℝ} (ht' : Window g s u t' z) :
    prop (g s) t t' (through g s u t z) (relay g s u t z L) = relay g s u t' z L := /-impl-/ by
  exact map_comp_eq (ContinuousLinearMap.ext ((Ride.mk he hg).launch_change ht ht'))

lemma relay_restart (hg : Good 3 g) (he : Exits g u z) (ht : Window g s u t z)
    {u' : ℝ} (hu' : u' ≤ endTime g u z) (hz : len (flow (g .inner) 0 u u' z).1 < 0.5) :
    relay g s u' t (flow (g .inner) 0 u u' z) (prop (g .inner) u u' z L) =
      relay g s u t z L := /-impl-/ by
  have dx := ((he.inner_iff hg).mpr hu').flows.differentiableAt
  have r := Ride.mk (he.restart hg hu' hz) hg
  have dy := r.slice_diff ((he.window_restart hg hu' hz).mpr ht)
  have c : ContinuousAt (fun w => (u, u', t, w)) z := by fun_prop
  have e : through g s u' t ∘ flow (g .inner) 0 u u' =ᶠ[𝓝 z] through g s u t :=
    c.eventually (he.restart_eventually hg hu' hz ht)
  exact map_comp_eq ((fderiv_comp z dy dx).symm.trans e.fderiv_eq)

end

namespace IsAttractor

variable {k : ℕ} {s : Side} {g : GField} {h : Horizon} {a b : ℝ} {z : Phase 3}
variable (ha : IsAttractor k s g h)
include ha

theorem isLag_fast (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    IsLag z (fastPlane s g h a z) := /-impl-/
  ha.lag_fast a hx hz

theorem prop_fast (seg : Segment g a b z (tube 1)) :
    prop g a b z (fastPlane s g h a z) = fastPlane s g h b (flow g 0 a b z) := /-impl-/ by
  let M := rayJac g a b z
  have hc := rayJac_can seg.flows
  have hm (v) : M v ∈ fastPlane s g h b (flow g 0 a b z) ↔ v ∈ fastPlane s g h a z := by
    change (_ ∈ fast _ _ _ _ _ ∧ taut _ _ = 0) ↔ (_ ∈ fast _ _ _ _ _ ∧ taut _ _ = 0)
    rw [hc.taut, ha.fast_flow seg]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact (hm v).mpr hv
  · intro w hw
    obtain ⟨v, rfl⟩ := hc.surj w
    exact ⟨v, (hm v).mp hw, rfl⟩

theorem skyRank_iff_projects_fast (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    SkyRank (fun p => label s g h a (z.1, p)) z.2 ↔ Projects 2 (fastPlane s g h a z) := /-impl-/
  (ha.rank_fast a hx hz).trans (ha.projects_fast a hx hz).symm

theorem nonfocal_fast (hz : z.2 ≠ 0) (hhor : (a, dir z) ∈ horSet s h) :
    Projects 2 (fastPlane s g h a z) := /-impl-/ by
  obtain ⟨hx, hf⟩ := ha.mem_and_fast_vertical hz hhor
  exact (ha.projects_fast a hx hz).mpr hf

end IsAttractor

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
