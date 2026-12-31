module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm

/-!
# Optional instance shortcuts for zoom calculus

As in `FastInstances`, this is to save elaboration time. Reducible
instance aliases for some frequent shapes over the Robinson field: e.g.
direct instances for finite coordinate vectors, also for a few product
types. Where available, prioritize obtaining `AddCommMonoid` (implicit
in `Module`) via the group (implicit in `Cart`) to help unification.
That priority change applies also to non-K types; so as there, use
where appropriate, watching for accidental instance dependencies.

Use `open scoped ADS.Ext.T.Glide.Swift` with
`open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise`.
Use **only** with this matrix norm. No need for `FastInstances.Normed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable [Zoom]

attribute [scoped instance 1010] AddCommGroup.toAddCommMonoid

local macro "shortcut " t:term : command =>
  `(@[reducible] scoped instance (priority := 1010) : $t := by infer_instance)

shortcut Ring K
shortcut CommRing K
shortcut Semiring K
shortcut AddCommGroup K
shortcut AddGroup K
shortcut AddMonoid K
shortcut AddCommMonoid K
shortcut Add K
shortcut Sub K
shortcut Neg K
shortcut Mul K
shortcut Zero K
shortcut One K
shortcut SMul K K
shortcut Module K K

variable (m n : ℕ)

local macro "shape " x:term "," y:term : command =>
  `(
     shortcut AddCommGroup $x
     shortcut Sub $x
     shortcut Zero $x
     shortcut SMul K $x
     shortcut NormedAddCommGroup $y
     shortcut NormedSpace ℝ $y
     shortcut Prices $x
     shortcut Arcs $x
     shortcut Reps $x $y
     shortcut Module K $x
     shortcut Cart $x
     shortcut RepsCart $x $y)

shape (Fin m → K), (Fin m → ℝ)
shape Matrix (Fin m) (Fin n) K, Matrix (Fin m) (Fin n) ℝ
shape ((Fin m → K) × K), ((Fin m → ℝ) × ℝ)
shape K × K, ℝ × ℝ
shape K × (Fin m → K), ℝ × (Fin m → ℝ)
shape (Fin m → K) × (Fin n → K), (Fin m → ℝ) × (Fin n → ℝ)
shape (((Fin m → K) × K) × (Fin n → K)), (((Fin m → ℝ) × ℝ) × (Fin n → ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
