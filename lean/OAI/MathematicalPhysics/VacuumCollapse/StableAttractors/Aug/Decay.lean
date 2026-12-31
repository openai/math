module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance

-- internal

/-!
# Transport decay is preserved under alignment
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Decay

set_option autoImplicit false

open Wave Set Filter Topology
open scoped Matrix.Norms.Elementwise

/-- Transfer decay under a time-preserving map with Jacobian in a compact subset of GL. -/
theorem align {ι : Type} [Fintype ι] [DecidableEq ι]
    {D E : Set (X 4)} {φ : X 4 → X 4} {L k : ℝ} {Q : LinearEq ι}
    (h : Decay E L Q k) (hL : 0 ≤ L)
    (hQ : COn 2 Q E) (hg : ∀ x ∈ E, (Q.prin x).Good)
    (hm : MapsTo φ D E) (hc : COn 4 φ D) (ht : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, φ y 0 = y 0)
    {K : Set (Mat 4)} (hK : IsCompact K) (hd : ∀ A ∈ K, A.det ≠ 0) (hj : MapsTo (jac φ) D K) :
    Decay D L (Q.align φ) k := /-impl-/ by
  obtain ⟨C, hC, hb⟩ := Track.weight_align (ι := ι) k hK hd
  intro ε hε
  filter_upwards [h (ε / C) (by positivity)] with n hn
  intro e z hz
  have hin (r) (hr : r ∈ uIcc 0 (n*L : ℝ)) :=
    hz.2.2 r (by rwa [uIcc_of_le (by positivity)] at hr)
  have hch x (hx : x ∈ D) : Ray.ChartAt 1 φ x :=
    ⟨(hc x hx).of_le (by norm_num), ht x hx, hd _ (hj hx)⟩
  have htr : Track (Q.align φ) e 0 (n*L) z :=
    Track.of_flows hz.2.1 (fun r hr => LinearEq.cAt_align (hc _ (hin r hr))
      (hch _ (hin r hr)).det (hQ _ (hm (hin r hr))))
      (fun r hr => LinearEq.align_good (hch _ (hin r hr)) (hg _ (hm (hin r hr))))
  obtain ⟨hp, hct⟩ := htr.of_align (fun r hr => ⟨hch _ (hin r hr),
    hg _ (hm (hin r hr)), hQ _ (hm (hin r hr))⟩)
  have hs : Stays E Q.prin 0 (n*L) e (Ray.cot φ 0 z) := by
    refine ⟨hp.toRayPath.start_ne, hp.flows, fun r hr => ?_⟩
    have hr' := Icc_subset_uIcc hr
    rw [(hct r hr').1, (hch _ (hin r hr')).event_cot]
    exact hm (hin r hr')
  apply (hb htr (fun r hr => ⟨hch _ (hin r hr),
    hg _ (hm (hin r hr)), hQ _ (hm (hin r hr)), hj (hin r hr)⟩)).1.trans
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (hn _ _ hs)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Decay
