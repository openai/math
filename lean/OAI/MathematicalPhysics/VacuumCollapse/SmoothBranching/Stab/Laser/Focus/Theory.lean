module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave

/-!
# Wave parametrix at a focus

[V] L4–6, local criterion for polynomial propagation bounds near a
laser packet node. Contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

structure Close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Scale) (u : Hy (X → E)) (v : X → E) (r : Hy ℝ) (z : Hy X) : Prop where
  jets : SmoothJetAt W.poly 1 u z
  value : ‖u z - v z‖ ≲[W.sub] W.a
  diff : (W.K⁻¹ + r) * ‖grad u z - grad v z‖ ≲[W.sub] W.a

class Theory : Prop where
  bounds {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [Fintype I] {W : Scale} {C : Context P I} {y : Hy (X → P)} {u : Hy (X → I → ℝ)}
      {z : Hy X} :
    C.OK → Packet W C y u → Near (𝓝 C.node) z →
    Close W y C.baseY (C.radE z) z ∧ Close W u C.baseU (C.radE z) z

  parametrix {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [Fintype I] {W : Scale} {C : Context P I} {y : Hy (X → P)} {u : Hy (X → I → ℝ)} :
    C.OK → Packet W C y u → Test W C.node (C.lin y u) →
    Parametrix W C.node (C.lin y u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
