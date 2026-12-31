module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomIcon

/-!
# Homotopy symbol vector

The leading symbol in `xlocal` gauges will be −i times contraction
by this vector. Built from an average of past timelike rays. It
need not be real everywhere in frequency; it *is* real in a conic
region including null frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ContDiff

class PrimitiveSymbol [Primitive] : Prop where
  smooth {q : S3} {ζ : V 4} (hz : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : V 4 × V 4 => primitiveSym (sph.toSph w.1) w.2) (q.1, ζ)
  dot {q ζ} (hz : ζ ≠ 0) : Icon.cx ζ ⬝ᵥ primitiveSym q ζ = 1
  hom (q ζ) {r : ℝ} (hr : 0 < r) : primitiveSym q (r • ζ) = r⁻¹ • primitiveSym q ζ
  neg (q ζ) : primitiveSym q (-ζ) = -star (primitiveSym q ζ)
  real (q) {ζ} (hz : rad (space ζ) ≤ 2 * |ζ 0|) :
    star (primitiveSym q ζ) = primitiveSym q ζ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
