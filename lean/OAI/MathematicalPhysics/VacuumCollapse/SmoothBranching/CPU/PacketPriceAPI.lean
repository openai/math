module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit

/-!
# Pair geometry and price

Two interfaces, one each way, bridging raw retarded wave
packet estimates and path selection.

* A geometric estimate associated to a packet pair, the frequency
  ordering and a ray connection (when away from the diagonal).
* The required bound on amplification, with licenses, in the
  time-separated case. In particular if there is too much amplification
  then the nearby beams are picked out by `imprint`. Its use in operator
  decomposition accounts for needing this **internal** and robust test;
  we need not be selective in this test to the point that all imprinted
  pairs have unusually large amplification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Param Ultra
open scoped ContDiff

open Code

variable [Clock] [Drum] [Ch.Green]

/-- A high packet pair away from the diagonal implies a ray connection.
Gap here is sign-quotiented in the frequencies. -/
class WPairAPI : Prop where
  geometry [Scale] {n : Hy Fld} {l r : Hy ℝ}
      {b b' : Hy Beam} {u u' : Hy ℝ} {Y X : Hy CFld} :
    WPair n l r b b' u u' Y X →
    1 ≲[powb] ‖pair X (Ch.w n l Y)‖ →
    Ev (u' ≤ u) ∧
      (b.gap b' ≺[Budget.level YY] 1 ∨
       (Freq (sp b'.k) u' ∧
        (Ev (0.40 < u') → RayRel 0.001 b b') ∧
        (Ev (0.99 ≤ u') → RayRel 0.33 b b')))

/-- Fixed loss small compared with `packetFee`. -/
@[upar_def] def priceFee : Hy ℝ := giant 1177

class PriceAPI [Ribbons] [Built] [Badges] : Prop where
  price_sep [Scale] {n : Hy Fld} {l r : Hy ℝ}
      {b b' : Hy Beam} {u u' : Hy ℝ} {Y X : Hy CFld} :
    WPair n l r b b' u u' Y X →
    Freq (sp b'.k) u' → Ev (1 ≤ b'.time - b.time) → Ev (u' ≤ u) →
    (¬ ‖pair X (Ch.w n l Y)‖ ≲[sub] hh ^ (-((u - u') * S + priceFee))) →
    ∃ v v' : Hy ℝ, Ev (0.99 ≤ u') ∧
      ‖pair X (Ch.w n l Y)‖ ≲[sub] hh ^ (-((u - u') * S + (v - v') + priceFee)) ∧
      Catch 0.31 v b ∧ Fire 0.31 v' b' ∧
      ∀ c c' : Hy Beam, Freq c.k u → Freq c'.k u' →
        b.gap c ≲[sub] hh ^ (0.32 : ℝ) → b'.gap c' ≲[sub] hh ^ (0.32 : ℝ) →
        Ev (imprint c c')

namespace WPair
export WPairAPI (geometry)
export PriceAPI (price_sep)
end WPair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
