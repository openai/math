module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.QuietProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Troupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI

/-!
# Producing a statistical pre-solution (V.D4–7)

Interface for constructing the pre-solution and obtaining its main
estimates. The fields of a master may depend also on the parts input;
in particular, the wave depends on this input through low frequency
and launch corrections.

See `Stat.D.QuietProps` for details on the outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable [Freq]
local notation "N" => Freq.N

/-- Short plane-wave approximation input, paired to the chosen angular
divider, on seeds with additional metric control. -/
def Matched (d : Hy Core) (δ : ℝ) (t : Family (Troupe NoiseSlot)) (op : Hy Divider) : Prop :=
  ∃ s : Hy (V 4 → V 3 → ℝ), Mass.Rapid s ∧
    ∀ u : Hy Seed, Troupe.Strong δ u →
      (∀ i : Fin 4, CNice subpow (knee N)
        (radius N δ * knee N ^ (0.995 : ℝ)) (Cyl.rpd i u.1)) →
      Mass.PlaneRule (t.wave u) (t.mass u)
        (Mass.force d s (op.face d)) (Mass.benchmark d s)

end

/-- With a good launch, angular divider and solver on the record family,
produce a master with the exact identities, mask estimates and high probability
readout of `Quiet`.

This includes the horizontal estimates needed in data preparation
and the moderate residual estimate, before closure. -/
class Provider : Prop where
  quiet [Freq] [Later] {K : Hy (Set Core)} {P : Hy ℕ} {ag δ : ℝ}
      {cast : Family (Core → Troupe NoiseSlot)}
      {op : Hy Divider} {R : Hy (Core → Tensor →ₗ[ℝ] Tensor)} :
    Regime K P → GoodAg ag → GoodDelta ag δ →
    Troupe.Good K P ag δ cast → Divider.Good op → Wave.Solves K R →
    (∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Matched d δ (cast d) op) →
    ∃ M : Family (Master NoiseSlot), Quiet K P ag δ (fun d => (cast d).wave) M

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
