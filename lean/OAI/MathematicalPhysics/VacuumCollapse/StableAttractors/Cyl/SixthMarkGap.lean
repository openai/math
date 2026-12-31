module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

-- internal

/-!
# The station's mark is on the horizon
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

public theorem Orbit.On.gap_eq_zero {p : Orbit} {s : Side} {h : Horizon} (onH : p.On s h)
    {g : GField} {k : ℕ∞} (hor : IsHorizon k s g Set.univ h) (t : ℝ) :
    gap h (Ray.event t (p.p t)) = 0 := /-impl-/ by
  obtain ⟨n, e⟩ := onH t
  change gap h (Ray.event t (Ray.dir (p.p t))) = 0
  rw [e]
  exact hor.gap_lift (Set.mem_univ _) (ne_zero_of_mem_shell n)

public theorem StationOpt.mark_gap {M : ℕ} {α L : ℝ} {g : Pair} {h : Side → Horizon} {m : Mark}
    (st : StationOpt M α L g h m) (t : ℝ) :
    gap (h .inner) (m.x t) = 0 := /-impl-/ by
  obtain ⟨_, ns, _⟩ := st.ns
  exact ns.liftN.gap_eq_zero (st.horizon .inner) t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
