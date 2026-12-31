module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Res
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ParamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract.ContractDefs

/-!
# Change of variables: identity and estimates interface

See manuscript Zd1.1 (principal part), Zd1 contraction argument (lower-order estimates).
On Sobolev pairs of level 6 (metric component one derivative higher), the change,
its inverse and the lower-order residual have uniform high-level polynomial bounds
and Lipschitz estimates in a low-level neighborhood. The low-level derivative `DN`
is strict in the sense required to solve by contraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter PDE
open scoped Matrix.Norms.Elementwise Topology ContDiff

local notation "M" => Mat 3 3

def Controls (v₀ : Pair) {E : Type} [Sub E] (F : Pair → E) (ball : ℕ → E → ℝ → Prop) : Prop :=
  ∃ δ > 0, ∀ m : ℕ, 6 ≤ m → ∃ C : Rate, Est m v₀ δ F (ball m) C

def ControlsΛ (Λ₀ : ℝ) (v₀ : Pair) {E : Type} [Sub E]
    (F : ℝ → Pair → E) (ball : ℕ → E → ℝ → Prop) : Prop :=
  ∃ δ > 0, ∀ m : ℕ, 6 ≤ m → ∃ C : Rate, EstΛ m Λ₀ v₀ δ F (ball m) C

class API : Prop where
  /-- Constraint variables put the principal part into the constant-coefficient form `L`. -/
  identity_at (Λ : ℝ) {w : Pair} {x : V 3}
      (hw : ∀ᶠ y in 𝓝 x, (w y).1.PosDef ∧ (w y).2.IsSymm) (hc : ContDiffAt ℝ 2 w x) :
    Res Λ w x = L (encode w) x + N Λ (encode w) x
  identity (Λ : ℝ) {w : Pair} {a : ℝ} (hw : Valid w) (ha : PairBall 6 w a) :
    Res Λ w = L (encode w) + N Λ (encode w)
  enc {z : M × M} (hd : 0 < z.1.det) : ContDiffAt ℝ ∞ enc z
  dec {z : M × M} (hd : 0 < z.1.det) : ContDiffAt ℝ ∞ dec z
  lower (Λ : ℝ) {z : Jet} (hd : 0 < z.1.1.det) : ContDiffAt ℝ ∞ (lower Λ) z
  stable {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    ∃ δ > 0, ∀ {w : Pair}, IsSymm w → PairBall 6 (w - v) δ → Valid w
  estimate_encode {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    Controls v encode PairBall
  estimate_decode {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    Controls v decode PairBall
  estimate_N (Λ : ℝ) {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    ControlsΛ Λ v N HBall
  operator (Λ : ℝ) {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    Contract.Operator N (DN Λ v) Λ v
  lowerOrder (Λ : ℝ) {v : Pair} {a : ℝ} (hv : Valid v) (ha : PairBall 6 v a) :
    LowerOrder (DN Λ v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
