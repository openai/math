module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hierarchy
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Result
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Implementation
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Assembly
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Finite
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Costs
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Higher

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Set Filter FinOrder
open scoped Topology

theorem implementation (h : KickApprox) : Implementation :=
  Exec.implementation toolkit Digit.hardware (Place.jobs h)

public theorem spec (h : KickApprox) : Spec :=
  reproduce (implementation h)

public theorem hierarchy (ha : KickApprox) : Hierarchy := by
  obtain ⟨c, hc, build⟩ := implementation ha
  refine ⟨c, hc, ?_⟩
  intro d hd p B valid buffers h D hD
  obtain ⟨k, hk, H, param⟩ := Contract.parameters p one_pos (max h 1) D hc
  have k2 : 2 ≤ k := by omega
  obtain ⟨L, R, hL, hR, build⟩ := build d hd p valid k H (by omega)
  refine ⟨k, L, (le_max_left ..).trans_lt hk, hL, ?_⟩
  filter_upwards [
    build,
    param R hR,
    (tendsto_radix hc).eventually (costs valid buffers k2 D R),
    (tendsto_radix hc).eventually (eventually_ge_atTop ‖mate d‖)] with n built par cost hmate
  let M := radix c n
  obtain ⟨m, s, centered, schemes⟩ := built
  have tol : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have price := eventually_gt_atTop (0 : ℝ)
  have hserves : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ atTop,
      ∀ a ∈ p.doors, ∃ links, (s.withLinks links).Serves p a B M k D z.1 z.2 := by
    refine (eventually_all_finite valid.finite).mpr ?_
    intro a hdoor
    obtain ⟨links, cert⟩ := schemes a hdoor
    obtain ⟨⟨_, _, ready⟩, ρ, tune, thin⟩ := par _ _ cert
    obtain ⟨η, hη, C, hC, th⟩ := through ha hd valid hdoor k2 ready
    have narrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ η :=
      tol.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hη))
    filter_upwards [cost cert hη hC th, tendsto_fst.eventually narrow,
      tendsto_snd.eventually (eventually_ge_atTop C)] with z hz hn hcost
    have th' := th.mono (zero_le_two.trans cert.radix) hn.2 hcost
    exact ⟨links, cert.toPlanned, th', higher k2 hD hmate tune thin hn.1 th',
      fun h => (hz _ h).1, fun h => (hz _ h).2⟩
  obtain ⟨z, ⟨hs, hη⟩, hC⟩ := ((hserves.and (tendsto_fst.eventually tol)).and
      (tendsto_snd.eventually price)).exists
  obtain ⟨a, ha⟩ := valid.nonempty
  obtain ⟨_, cert⟩ := schemes a ha
  exact ⟨m, s, z.1, hη, z.2, hC, cert.clean, cert.divides, centered, hs⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
