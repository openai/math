module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# Kerr library over K
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK

set_option autoImplicit false

@[expose] public section

open ZoomCalc Ultra AxK
open scoped Matrix Matrix.Norms.Elementwise
open Ext.EE.Spot

/-- BL points in the exterior region. -/
def outer [Zoom] : Set (K × KV 4) :=
  {x | |x.1| < 1 ∧ rplus x.1 < srad x.2}

class Theory : Prop where
  rplus_le [Zoom] (a : K) : rplus a ≤ 2
  rplus_pos [Zoom] (a : K) : 0 < rplus a
  rplus_zero [Zoom] : rplus 0 = 2
  delta_pos [Zoom] {a r : K} : |a| < 1 → rplus a < r → 0 < delta a r
  sigma_pos [Zoom] (a : K) {p : KV 4} : 0 < srad p → 0 < sigma a p

  toric_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer → ToricAt (bl a) p
  rev_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer → ReversibleAt (bl a) p
  even_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer → EvenAt (bl a) p

  model_bl [Zoom] : ModelsOn (Function.uncurry bl) (fun [UIdx] => Function.uncurry Kerr.bl) outer
  tame_bl [Zoom] : TameZ (fun [UIdx] => Function.uncurry Kerr.bl) outer

  metric_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer → IsMetricAt (bl a) p
  ricci_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer → ricci (bl a) p = 0
  det_bl [Zoom] {a : K} {p : KV 4} : (a, p) ∈ outer →
    (bl a p).det = -((sigma a p / srad p ^ 2) ^ 2)

  polar_bl [Zoom] {a : K} {q : KV 4} :
    |a| < 1 → q ∈ polarDom → rplus a < q 2 →
    (polarJac q)ᵀ * bl a (polar q) * polarJac q = polarBL a q
  inv_polarBL [Zoom] {a : K} {q : KV 4} :
    |a| < 1 → q ∈ polarDom → rplus a < q 2 →
    (polarBL a q)⁻¹ = polarInvBL a q
  det_polarBL [Zoom] {a : K} {q : KV 4} :
    |a| < 1 → q ∈ polarDom → rplus a < q 2 →
    (polarBL a q).det = -((sigmaPolar a (q 2) (q 3) * K.cos (q 3)) ^ 2)

  bl_zero [Zoom] {p : KV 4} : 2 < srad p →
    bl 0 p = keta 4 + (2 / srad p) • square dt + (2 / (srad p - 2)) • square (dr p)
  inv_bl_zero [Zoom] {p : KV 4} : 2 < srad p →
    (bl 0 p)⁻¹ =
      keta 4 - (2 / srad p) • square (dr p) - (2 / (srad p - 2)) • square dt

  D_dr [Zoom] {x : KV 4} (_h : 0 < srad x) (i j : Fin 4) :
    Cal.D i (fun y => dr y j) x =
      (srad x)⁻¹ * (1 - square dt - square (dr x)) i j
  christ_zero [Zoom] {x : KV 4} (_h : 2 < srad x) (k : Fin 4) :
    Matrix.of (christ (bl 0) x k) =
      let r := srad x
      let f := 1 - 2 / r
      let n := dr x
      (dt k / (r^2 * f)) • (Matrix.vecMulVec dt n + Matrix.vecMulVec n dt)
        + (n k / r^2) • (f • square dt - f⁻¹ • square n +
            (2:K) • (1 - square dt - square n))

  hol_bl [Zoom] {a : K} {p : KV 4} :
    |a| ≤ 1/2 → 2.1 ≤ srad p → Hol (Function.uncurry bl) (disc 0 (a, p))
  price_bl [Zoom] {a : K} {p : KV 4} :
    |a| ≤ 1/2 → 2.1 ≤ srad p → Price 0 (bl a p)
  price_inv_bl [Zoom] {a : K} {p : KV 4} :
    |a| ≤ 1/2 → 2.1 ≤ srad p → Price 0 (bl a p)⁻¹

export KerrK.Theory (rplus_le rplus_pos rplus_zero delta_pos sigma_pos toric_bl rev_bl even_bl
  model_bl tame_bl metric_bl ricci_bl det_bl polar_bl inv_polarBL det_polarBL bl_zero inv_bl_zero
  D_dr christ_zero hol_bl price_bl price_inv_bl)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK
