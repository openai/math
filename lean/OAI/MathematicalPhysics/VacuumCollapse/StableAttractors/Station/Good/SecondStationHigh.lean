module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.E5Persistence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyHost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# High regularity of stations

Inner upgrade: apply the raw recovery theory to the orbit
(viewing it as a constant family). On a cusp-free germ all bounds are uniform
regardless of distance to source, without needing a quantitative germ
radius. Outer upgrade: use the overlap to get very high regularity,
then the persistence theorem with the available exterior blueshift
transport window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

open scoped Price Source.Config

open Cyl Filter Topology

variable {c : Source.Config} [c.Ready] {S : Station c} (h : S.Good)
include h

-- begin internal

open Aug

theorem poly : PolyHost Ep.K S.stage S.orbit := .of_const h.host _

theorem contact {x : X 4} (hx : rad x < 1) :
    x ∈ S.orbit.domain ∧ S.g .inner =ᶠ[𝓝 x] S.orbit.polish := by
  have hi : x ∈ interior S.orbit.domain := by rw [h.domain, tube_interior]; exact hx
  exact ⟨interior_subset hi,
    (Ev.const_iff.mp h.poly.polish).1.symm.eventuallyEq_of_mem
      (mem_interior_iff_mem_nhds.mp hi)⟩

-- end internal

public theorem high_inner :
    COn (c.r + 3000) (S.g .inner) {x | rad x < 1 ∧ x ≠ S.orbit.ray (x 0)} := /-impl-/ by
  rintro x ⟨hx, hoff⟩
  obtain ⟨d, e⟩ := h.contact hx
  have off : x ∉ Set.range S.orbit.ray := by
    rintro ⟨a, rfl⟩
    exact hoff rfl
  have r := (Ev.const_iff.mp h.poly.polish).2.2.2 x ⟨d, off⟩
  exact (r.lower (by norm_cast; omega)).congr e

public theorem sheen :
    COn ↑(c.r - 50) (S.g .inner) {x | rad x < 1} := /-impl-/ by
  intro x hx
  obtain ⟨_, b, -⟩ := Ep.K.exists_bigger (fun _ => True) (.const _) (by simp)
  obtain ⟨d, e⟩ := h.contact hx
  exact (Ev.const_iff.mp (h.poly.polish_jet b (.all d)).uc.ev_nat).congr e

/-- High Eulerian jets uniformly bounded on the interior cusp-free
region. No radius on the vanishing neighborhood is required. -/
public theorem dark :
    ∃ C : ℝ, ∀ x : X 4, rad x < 1 →
      S.orbit.cusp =ᶠ[𝓝 (S.orbit.psi x)] 0 →
      CAt (c.r + 3000) (S.g .inner) x ∧
      ∀ w : List (Fin 4), w.length ≤ c.r + 3000 → ‖pds w (S.g .inner) x‖ ≤ C := /-impl-/ by
  obtain ⟨L, b, -⟩ := Ep.K.exists_bigger (fun _ => True) (.const _) (by simp)
  let D := {x : X 4 | rad x < 1 ∧ S.orbit.cusp =ᶠ[𝓝 (S.orbit.psi x)] 0}
  have jet (x : ℋ (X 4)) (hx : Ev (x ∈ D)) :
      L.g.Sym ↑(c.r + 3000) (S.g .inner) x 1 1 := by
    have t := hx.mono fun r => h.contact r.1
    have e := h.poly.polish_extra b (t.mono (·.1)) (.inl (hx.mono (·.2)))
    exact (e.congr (t.mono (·.2))).lower (Nat.cast_le.mpr (by omega))
  obtain ⟨_, _, hu⟩ := Gauge.uniform_one jet
  apply Ev.const_iff.mp
  evt [hu]
  simp only [Nat.cast_add, Nat.cast_ofNat] at hu
  exact ⟨_, fun x hx d => hu x ⟨hx, d⟩⟩

-- begin internal

theorem collar {x : X 4} (hx : rad x ∈ Set.Icc 0.75 1) :
    CAt (c.r + 3000) (S.g .outer) x := by
  obtain ⟨ha, hb⟩ := hx
  have p : 0 < rad x := by price only [ha]
  rw [← ER.cAt_tensor_iff]
  have r := rad_cross (s := .outer) (x := x) ⟨p, by price only [hb]⟩
  have off : cross .outer x ≠ S.orbit.ray (cross .outer x 0) := by
    rw [← h.mark_ray]
    intro eq
    price only [r, hb, congrArg rad eq, (h.geo.mark.clearance (cross .outer x 0)).2]
  have hi := h.high_inner _ ⟨by price only [ha, r], off⟩
  refine CAt.congr (pullMetric_reg (cross_cAt p) (ER.cAt_tensor_iff.mpr hi)) ?_
  filter_upwards [continuous_rad.continuousAt.eventually
    (Icc_mem_nhds (by price only [ha] : 0.5 < rad x)
      (by price only [hb] : rad x < 1.05))] with y hy
  rcases le_total (rad y) 1 with low | high
  · exact h.geo.good.agree_side .outer ⟨hy.1, low⟩
  · exact h.post _ hy.2 high

-- end internal

public theorem high_outer :
    COn (c.r + 2000) (S.g .outer) (tube 1) := /-impl-/ by
  have cyc := h.bg.cycle_of_reg (k := 300) .outer
    ((h.geometry.metric .outer).lower (by budget c []))
    ((h.smooth .outer).lower le_top)
  have reg := E5.persists cyc (c.r + 2010) (by budget c [])
    ((h.smooth .outer).lower le_top) (fun i hi hi' => by
      rw [E5.Decay, zero_add]
      refine h.bg.outer_decay ?_ ?_
      · linarith only [show (300 : ℝ) ≤ i by exact_mod_cast hi]
      · exact_mod_cast (show i ≤ 2*c.r by budget c [hi']))
    (show (0.75 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
    (fun _ hx => (h.collar hx).lower (by budget c []))
  rw [show c.r + 2010 - 10 = c.r + 2000 by omega, Nat.cast_add, Nat.cast_ofNat] at reg
  exact reg

public theorem mid : S.Reg (Aug.mid c) := /-impl-/ by
  intro s
  cases s
  · exact h.inner
  · exact h.high_outer.lower (by budget c [])

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
