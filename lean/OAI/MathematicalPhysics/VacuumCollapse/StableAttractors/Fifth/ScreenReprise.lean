module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Aim

/-!
# Additional estimates on reconstructed slice symbols

A supplement to `screenKit`, with direct estimates on the two symbols
in the Cauchy data formula: they are stencil products of good slice
symbols, so have cap bounds and preserve radial plots.

See `Screen.API` for `repriseKit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

noncomputable section

open Ep (K)
open scoped Matrix.Norms.Elementwise

public class RepriseKit [Epoch] : Prop where
  sym {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c)
      {v : ℋ Low} (hv : Low.Good v)
      (i : ℋ ℤ) {z : ℋ PS.Z3} (hz : Aim.Zone a c z) :
    K.ASym c.cap 2000 (a.displacement c v i) z ∧
    K.ASym c.cap 2000 (a.velocity c v i) z
  radial {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) (z : ℋ PS.Z3)
      (hz : ∀ t : ℋ ℝ, K.PlotDom .laur t → Aim.Zone a c (z.1, t • z.2)) :
    K.Plot .laur (fun t => a.displacement c v i (z.1, t • z.2)) ∧
    K.Plot .laur (fun t => a.velocity c v i (z.1, t • z.2))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
