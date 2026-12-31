module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

-- internal

/-!
# Spin covariance via the coordinate connection

Shared helper.
Arbitrary frame, not necessarily on a ray.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FrameSpin

set_option autoImplicit false

open scoped Accelerate FastAdditive

theorem bil_eq (A : Ten ℝ) (x y : X 4) :
    Raw.bil A x y = Mat.bil (unpack A) x y := rfl

theorem mv_eq (A : Ten ℝ) (x : X 4) :
    Raw.mv A x = Mat.mv (unpack A) x := rfl

variable {g : X 4 → Mat 4} {φ : X 4 → X 4}

open Filter Topology in
theorem unpack_ev {x : X 4} (hg : MetricAt 1 g x) :
    tensor (pack ∘ g) =ᶠ[𝓝 x] g := /-impl-/
  hg.symm.mono fun _ h => unpack_pack_eq h

/-- Angular rate on the packed metric. -/
def omega (g : X 4 → Mat 4) (x ξ : X 4) : Basis2 ℝ → Basis2 ℝ → ℝ :=
  Raw.spin (pack (g x)) (invTen (pack (g x))) (grad4 (pack ∘ g) x) ξ

/-- Spin via covariant derivative of the second axis, paired against the first. -/
theorem omega_conn {x : X 4} (hg : MetricAt 1 g x) (ξ : X 4) (e de : Basis2 ℝ) :
    omega g x ξ e de =
      (g x).bil (e 0) (de 1 + (conn g x ((g x).inv.mv ξ)).mv (e 1)) := /-impl-/ by
  have hu : unpack (pack (g x)) = g x := (unpack_ev hg).eq_of_nhds
  have hc (v) : conn (tensor (pack ∘ g)) x v = conn g x v :=
    conn_congr (unpack_ev hg).eq_of_nhds (unpack_ev hg).fderiv_eq v
  rw [omega, Raw.spin, mv_eq, invTen_unpack, bil_eq, hu, ← hc]
  congr 2
  funext k
  rw [conn_mv, bil_eq, ← unpack_gamma]
  rfl

def push (J : Mat 4) (e : Basis2 ℝ) : Basis2 ℝ :=
  fun i => J.mv (e i)

local notation "g₀" => pullMetric φ g

/-- Spin is unchanged for pushed frames with corresponding velocities. -/
theorem omega_push {x : ℝ → X 4} {ξ η : X 4} {s : ℝ} {I : Set ℝ}
    (hg : MetricAt 1 g (φ (x s)))
    (hφ : CAt 2 φ (x s)) (hj : (jac φ (x s)).det ≠ 0)
    (hx : HasDerivWithinAt x ((g₀ (x s)).inv.mv ξ) I s)
    (hv : (g (φ (x s))).inv.mv η = (jac φ (x s)).mv ((g₀ (x s)).inv.mv ξ))
    {e : ℝ → Basis2 ℝ} {de : Basis2 ℝ} (he : HasDerivWithinAt e de I s) :
    let f t := push (jac φ (x t)) (e t)
    ∃ df, HasDerivWithinAt f df I s ∧
      omega g₀ (x s) ξ (e s) de = omega g (φ (x s)) η (f s) df := /-impl-/ by
  intro f
  let J := jac φ (x s)
  let v := (g₀ (x s)).inv.mv ξ
  let w i := de i + (conn g₀ (x s) v).mv (e s i)
  have h (i) : Coord.CovAt g₀ (x s) v (fun t => e t i) (w i) I s := by
    unfold Coord.CovAt w
    rw [add_sub_cancel_right]
    exact hasDerivWithinAt_pi.mp he i
  let df i := J.mv (w i) - (conn g (φ (x s)) (J.mv v)).mv (f s i)
  have hd (i) : HasDerivWithinAt (fun t => f t i) (df i) I s :=
    (Coord.covAt_pull hφ hj hg hx).mp (h i)
  refine ⟨df, hasDerivWithinAt_pi.mpr hd, ?_⟩
  rw [omega_conn hg, omega_conn (hg.pull hφ hj), hv]
  unfold df
  rw [sub_add_cancel]
  exact Mat.pull_bil ..

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FrameSpin
