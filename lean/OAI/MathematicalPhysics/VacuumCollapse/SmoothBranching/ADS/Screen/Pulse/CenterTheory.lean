module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center.Coil

/-!
# Flat model at the center

Interface for the short-scale center solver in qpre. This solver is on
the **outer side** of the station overlap, in flat Minkowski units.
It takes an almost compatible source, solves the positive germ as well as
the response away from the center, and implements the leading affine
TT scattering calculation.

Independent of the station solver. They match through an indicial
profile, an input here, solved by the stationary step.

Coordinates: `(τ,u)` in short units, `r` spatial radius. Bulk loads are
contravariant densities as in `Tip.chop`; response is a metric
perturbation in these coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave ZoomCalc AxK Ext Tip
open scoped Matrix

namespace Center

variable [Request] [Design] [Block]

/-- Center input at budget `v`. Divergence tested to small radii; extend by
the radial expansion. -/
structure Primed (p : ℝ) (T : BandSpec) (v : ℝ) (F : SS.Ten) (k : K → SS.Ten) : Prop where
  source : Coil p T (-2) v F
  divergence (y) (hy : y ∈ punctured) (hr : Low (s 435) (srad y)) :
    Price (v + 10 * (s 443 : ℝ))
      ((srad y ^ 2 * min 1 (srad y)) • EE.Spot.divDen level F y)
  knot : Knot p T (v - s 436) k
  indicial (τ y) (hy : y ∈ punctured) :
    Price (v + 10 * (s 443 : ℝ)) (srad y ^ 2 • (chop level (k τ) y - stem T (-2) F τ y))

/-- Center response to given incoming `B`, outgoing `J-B`. -/
structure Solved (p : ℝ) (T' : BandSpec) (v : ℝ) (D : K)
    (F : SS.Ten) (k : K → SS.Ten) (J B : Tail)
    (h : SS.Ten) (a : K → KMat 4 4) : Prop where
  solution : Coil p T' 0 (v - s 447) h
  offset : Offset T' (v - s 447) a
  corner (τ y) (hy : y ∈ punctured) : stem T' 0 h τ y = k τ y + a τ
  error (y) (hy : y ∈ punctured) (hr : srad y ≤ 2 * D) :
    Price (v + s 443) (srad y ^ 2 • (chop level h y - F y))
  match_tail (τ r) (hr : r ∈ Set.Icc D (2 * D)) (n : KS2) :
    Price (v + s 443)
      (r • h (ktx τ (r • n.1)) - shore (B (τ+r) n + (J-B) (τ-r) n))

end Center

open Center

class CenterTheory [Request] [Design] [Block] : Prop where
  center {p : ℝ} {T T' : BandSpec} {v d : ℝ} {F : SS.Ten} {k : K → SS.Ten} :
    Wave.Tier p → T.OK → T.lower = true →
    Primed p T v F k →
    T'.OK → T' = { T with j := T'.j, β := T'.β } → T.j < T'.j → T.β < d → d < T'.β →
    ∃ J, Ringing p T (v - s 438) J ∧
      ∀ B, Ringing p T (v - s 441) B →
        ∃ h a, Solved p T' v (mon (-d)) F k J B h a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
