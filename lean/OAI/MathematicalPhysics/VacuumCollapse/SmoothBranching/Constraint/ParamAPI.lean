module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Cone

/-!
# Parametrix for supported constraint repair

Interface of the linear construction (Zd1.3). The parametrix gains two and one derivatives,
respectively, on the two outputs, and leaves a smoothing remainder for the constant principal
part. For the variable linearized operator, the error is made small. We also offer a partial
version precise near a moving edge, with no density hypothesis.

An important convenience: the small norm estimate applies **without** any support hypothesis,
even though of course the parametrix identity is then not demanded. This is achieved by choosing
what errors to include in the smoothing remainder.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

open Function Set

open PDE
open scoped ContDiff Matrix.Norms.Elementwise

/-- The linearized range from smooth supported perturbations approximates smooth residuals
supported in the interior in the fixed residual norm.

Cf. Zd1.2. The full solver takes density as a hypothesis; for partial ("directed") repairs we
will have no need for it. Only approximation of smooth targets compactly supported in the
interior (all this modulo periods) is needed, so we don't impose density on an abstract
boundary-condition space.

In the intended vacuum application, `T` is the linearization at a background datum of the lower
terms of the modified constraint. The paper obtains density from absence of a Killing field on a
patch of the corresponding spacetime collar. -/
def Density (T : Pair → Source) (D : Set (V 3)) : Prop :=
  ∀ f : Source, IsPeriodic f → ContDiff ℝ ∞ f → tsupport f ⊆ interior D →
    ∀ ε > (0 : ℝ), ∃ z : Pair, IsPeriodic z ∧ ContDiff ℝ ∞ z ∧ IsSymm z ∧ support z ⊆ D ∧
      HBall 6 (f - (L z + T z)) ε

/-- Mapping bounds for a parametrix and a smoothing remainder.
Both are defined on raw functions; we require additivity only on the lowest residual space of
interest here (`H^6`). We need no distributional statements. -/
structure BasePair (P : Source → Pair) (B : Source → Source) : Prop where
  P_sub : ∀ {f g : Source} {a b : ℝ}, HBall 6 f a → HBall 6 g b → P (f - g) = P f - P g
  B_sub : ∀ {f g : Source} {a b : ℝ}, HBall 6 f a → HBall 6 g b → B (f - g) = B f - B g
  P_symm : ∀ {f : Source} {a : ℝ}, HBall 6 f a → IsSymm (P f)
  P_bound : ∀ m : ℕ, 6 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ {f : Source} {a : ℝ}, HBall m f a → PairBall (m + 1) (P f) (C * a)
  B_bound : ∀ m : ℕ, 6 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ {f : Source} {a : ℝ}, HBall 6 f a → HBall m (B f) (C * a)

/-- Mapping hypotheses on the lower-order linearized terms. -/
structure LowerOrder (T : Pair → Source) : Prop where
  add : ∀ {v w : Pair} {a b : ℝ}, PairBall 6 v a → PairBall 6 w b →
    T (v + w) = T v + T w
  smul : ∀ (r : ℝ) {v : Pair} {a : ℝ}, PairBall 6 v a → T (r • v) = r • T v
  bound : ∃ C : ℝ, 0 < C ∧ ∀ {v : Pair} {a : ℝ}, PairBall 6 v a → HBall 6 (T v) (C * a)

/-- Properties of a supported parametrix, including a region-of-precision function `E` and a
norm bound `ε` on the error for the whole linearized operator. -/
structure Parametrix (T : Pair → Source) (𝒟 : Set (Set (V 3))) (E : Set (V 3) → Set (V 3))
    (ε : ℝ) (P : Source → Pair) (B : Source → Source) : Prop extends BasePair P B where
  small : ∀ {f : Source} {a : ℝ}, HBall 6 f a → HBall 6 (B f - T (P f)) (ε * a)
  spec : ∀ {D}, D ∈ 𝒟 → ∀ {f : Source} {a : ℝ}, HBall 6 f a → support f ⊆ D →
    support (P f) ⊆ D ∧ support (B f) ⊆ D ∧ EqOn (L (P f) + B f) f (E D)

/-- Interface for the supported parametrix theorem. -/
class Param.API : Prop where
  /-- Parametrix precise everywhere, with a fixed support and density. -/
  full {T : Pair → Source} (ht : LowerOrder T)
    {D : Set (V 3)} (hc : ConeFamily {D}) (hd : Density T D) {ε : ℝ} (he : 0 < ε) :
    ∃ P B, Parametrix T {D} (fun _ => univ) ε P B
  /-- Parametrix precise through a positive margin inside each support, for a family with common
  cones. -/
  directed {T : Pair → Source} (ht : LowerOrder T)
    {𝒟 : Set (Set (V 3))} (hc : ConeFamily 𝒟) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ P B, Parametrix T 𝒟 (fun D => front D δ) ε P B

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
