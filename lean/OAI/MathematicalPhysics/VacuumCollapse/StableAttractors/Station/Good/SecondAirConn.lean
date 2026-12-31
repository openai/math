module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

-- internal

/-!
# Connectivity inside the horizon in aligned coordinates

Pull back gap-region properties through the global change of variables.
See also `Second.AirAPI` for complementary results using more of the geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false
public section

open Set Filter Topology Cyl

variable {c : Source.Config} {s : Station c} (hs : s.Good)
include hs

lemma airGap_connected : IsConnected {x | s.airGap x < 0} := /-impl-/
  hs.solves.charts.homeo.isConnected_preimage.mpr
    (hs.bg.geometry.geo.horizon .inner).connected_gap_spacetime

lemma airGap_outer_open : IsOpen {x | 0 < s.airGap x} := /-impl-/
  (hs.bg.geometry.geo.horizon .inner).open_gap_pos.preimage hs.solves.charts.homeo.continuous

lemma airGap_closure_inside {x} (h : s.airGap x ≤ 0) :
    x ∈ closure {y | s.airGap y < 0} := /-impl-/ by
  change x ∈ closure (hs.solves.charts.homeo ⁻¹' {y | gap (s.H .inner) y < 0})
  rw [← Homeomorph.preimage_closure]
  exact mem_closure_iff_frequently.mpr <|
    ((hs.bg.geometry.geo.horizon .inner).frequently_gap_neg h).mono fun _ => And.right

lemma airGap_closure_outside {x} (h : 0 ≤ s.airGap x) :
    x ∈ closure {y | 0 < s.airGap y} := /-impl-/ by
  change x ∈ closure (hs.solves.charts.homeo ⁻¹' {y | 0 < gap (s.H .inner) y})
  rw [← Homeomorph.preimage_closure]
  exact mem_closure_iff_frequently.mpr <|
    ((hs.bg.geometry.geo.horizon .inner).frequently_gap_pos h).mono fun _ => And.right

lemma airGap_nonsingleton (t : ℝ) (z : X 3) :
    ∃ x : X 4, x 0 = t ∧ X.tail x ≠ z ∧ s.airGap x = 0 := /-impl-/ by
  by_contra! hn
  have h := hs.bg.geometry.geo.horizon .inner
  have a := hs.solves.charts
  have all (θ : X 3) (hθ : θ ≠ 0) : ang (X.tail (s.orbit.phi (X.cons t z))) = ang θ := by
    let y := X.cons t (horPos (s.H .inner) t θ)
    have ht : s.orbit.psi y 0 = t := by simp [y]
    have hm : s.airGap (s.orbit.psi y) = 0 := by
      rw [airGap, a.phi_psi]
      exact h.gap_pos_eq trivial hθ
    have he : X.tail (s.orbit.psi y) = z := by
      by_contra hn'
      exact hn _ ht hn' hm
    rw [show X.cons t z = s.orbit.psi y by simpa [ht, he] using X.cons_tail (s.orbit.psi y),
      a.phi_psi]
    simp only [y, X.tail_cons, h.ang_pos trivial hθ]
  obtain ⟨θ, hθ⟩ := exists_ne (0 : X 3)
  have he : -ang θ = ang θ := by
    rw [← ang_neg, ← all (-θ) (neg_ne_zero.mpr hθ), all θ hθ]
  have hz := neg_eq_self.mp he
  simpa [hz] using len_ang hθ

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
