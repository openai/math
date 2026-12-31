module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyExtend

-- internal

/-!
# Regularity upgrade at round boundaries

Using Whitney extension to gain regularity from the Christoffel
identity; finite orders.
The extra geometric condition (roundness) asks local closedness and
short paths connecting nearby pairs, on top of our usual thickness.
Whitney gives exactly the `PrimitiveStep` criterion from `Connection`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

theorem RoundAt.primitive {d} {s : Set (X d)} {x : X d}
    (hr : RoundAt s x) (hs : Thick s) (hx : x ∈ s) : PrimitiveStep s x := /-impl-/
  fun _ _ hF hd => cNearAt_succ hs hx hr (CNearAt.of_cAt hF (by simp))
    (hd.congr (eventually_eDeriv_eq hs hF (EventuallyEq.refl ..)))

theorem RoundAt.reg_of_pullMetric {d : ℕ} {s : Set (X d)} {x : X d} {k : ℕ∞}
    {G H : X d → Mat d} {F : X d → X d}
    (hr : RoundAt s x) (hs : Thick s) (hx : x ∈ s) (hk : k ≠ ⊤)
    (hF : CAt 2 F x) (hG : MetricAt k G x)
    (hH : MetricAt k H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    CNearAt (k+1) F s x := /-impl-/
  (hr.primitive hs hx).reg_pull hs hx hk hF hG hH he

namespace Atlas
variable {d : ℕ} {M N : Atlas d} {p : M} {k : ℕ∞}
  {g : M → Mat d} {h : N → Mat d} {f : M → N}

/-- Isometry regularity upgrade on a round domain, even at the boundary.
Point membership included to indicate intended usage. -/
theorem MetricIsoAt.reg_round (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric k g) (hh : N.GoodMetric k h) (hk : k ≠ ⊤)
    (_hp : p ∈ M.pts) (hr : M.RoundAt p) :
    M.MapAt N (k+1) f p := /-impl-/
  hf.reg_of hg hh fun c hc hp =>
    Or.inr ⟨hk, (hr c hc hp).primitive (hg.good.valid hc).thick ((hg.good.valid hc).maps hp)⟩

end Atlas

namespace ST

variable {S T : ST} {k : ℕ∞} {p : S} {f : S → T}

theorem IsoAt.reg_round (hf : S.IsoAt T f p) (hs : S.Regular k) (ht : T.Regular k)
    (hk : k ≠ ⊤) (hp : p ∈ S.pts) (hr : S.RoundAt p) :
    S.MapAt T.toAtlas (k+1) f p := /-impl-/
  hf.metricIsoAt.reg_round hs.goodMetric ht.goodMetric hk hp hr

theorem Iso.reg_round (hf : S.Iso T f) (hs : S.Regular k) (ht : T.Regular k)
    (hk : k ≠ ⊤) (hr : ∀ p ∈ S.pts, S.RoundAt p) :
    S.Map T.toAtlas (k+1) f := /-impl-/
  (Atlas.map_iff hs.good).mpr fun _ hp => (hf.isoAt hp).reg_round hs ht hk hp (hr _ hp)

theorem IsoEmb.reg_round (hf : S.IsoEmb T f) (hs : S.Regular k) (ht : T.Regular k)
    (hk : k ≠ ⊤) (hr : ∀ p ∈ S.pts, S.RoundAt p) :
    S.Embedding T.toAtlas (k+1) f := /-impl-/
  ⟨hf.iso.reg_round hs ht hk hr, hf.emb.inj, hf.emb.tendsto_inv, hf.emb.immersion⟩

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
