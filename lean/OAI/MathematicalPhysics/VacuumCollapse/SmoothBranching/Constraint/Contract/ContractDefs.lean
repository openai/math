module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Rate

/-!
# Solver specification for the semilinear constraint system (§Zd1.4)

We work on a flat 3-torus in the `(H,K)` variables of §Zd1.1. The repair argument applies
to other semilinear equations with the same principal part. Here we spell out hypotheses
on the remainder: a strict derivative estimate at low order, polynomial Lipschitz bounds
at all higher orders, and locality. We make the estimates on a neighborhood of one
reference pair. Thus open conditions such as positivity of the metric need not be
mentioned during the iteration.

We ask for a solver in `(H,K)` variables. Pairs at level `m + 1` (`PairBall`) have
Sobolev orders `m + 2` and `m + 1`; source terms have order `m`.

* For small inputs at a **fixed low level** (here `m = 6`), the solver produces a correction
  with the required support and equation on the requested region.
* It obeys bounds at all higher orders. These bounds and the associated Lipschitz estimates
  have at most polynomial losses in the high-level norms. For instance, in an admissible
  family, if the input pair is polynomially bounded and the source is small to all powers
  at all orders, the solver gives a correction small to all powers.
* It also obeys a sharper secant estimate: we can test a candidate by controlling the
  change in defect and the change in correction. We can exploit this to perturb a repaired
  datum by an approximate solution of the linearized constraints.

As needed for reflection we allow the operator to depend on a real parameter,
the cosmological constant. Estimates will be uniform in a neighborhood of some fixed `Λ₀`.

As in §Al1.3 we can solve for a family of supports. The quantitative estimates are
uniform; the difference estimates ask that both sources be supported in the same region.
Moreover the solver is triangular for this family: if the data agree off one of these
regions, so do the corrections (at fixed cosmological constant).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract

set_option autoImplicit false
@[expose] public section
noncomputable section

open PDE Set Function

/-- Estimates for the nonlinear part `N`, around `(Λ₀,v₀)`, with `v`-derivative `T` there (linear
estimates on `T` are specified separately). -/
structure Operator (N : ℝ → Pair → Source) (T : Pair → Source) (Λ₀ : ℝ) (v₀ : Pair) : Prop where
  deriv (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Λ} {v w : Pair} {a : ℝ}, |Λ - Λ₀| ≤ δ → IsSymm v → IsSymm w →
      PairBall 6 (v - v₀) δ → PairBall 6 (w - v₀) δ →
      PairBall 6 (v - w) a → HBall 6 (N Λ v - N Λ w - T (v - w)) (ε * a)
  lip :
    ∃ δ > 0, ∀ m : ℕ, 6 ≤ m → ∃ C : Rate,
      ∀ {Λ Λ'} {v w : Pair} {p a : ℝ},
        |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ → |Λ - Λ'| ≤ a → IsSymm v → IsSymm w →
        PairBall 6 (v - v₀) δ → PairBall 6 (w - v₀) δ →
        PairBall m v p → PairBall m w p →
        PairBall m (v - w) a → HBall m (N Λ v - N Λ' w) (C p * a)
  locality {D : Set (V 3)} (hD : IsClosed D) {Λ} {v w : Pair} :
    support (v - w) ⊆ D → support (N Λ v - N Λ w) ⊆ D

/-- Admissibility of input pair `v` and source `f` at radius `δ`, with support condition `D`,
around reference pair `v₀`. -/
structure Input (v₀ : Pair) (D : Set (V 3)) (δ : ℝ) (v : Pair) (f : Source) : Prop where
  symm : IsSymm v
  near : PairBall 7 (v - v₀) δ
  small : HBall 6 f δ
  support : support f ⊆ D

/-- Full constraint map, principal part `L` plus remainder `N`. -/
def phi (N : Pair → Source) (v : Pair) := L v + N v

/-- Signed defect (target minus achieved output) at proposed repaired data `z`. -/
def defect (N : Pair → Source) (v : Pair) (f : Source) (z : Pair) : Source :=
  phi N v + f - phi N z

/-- The quantitative estimates wanted at order `m`. -/
structure Estimates (N : ℝ → Pair → Source) (Λ₀ : ℝ) (v₀ : Pair) (𝒟 : Set (Set (V 3))) (δ : ℝ)
    (corr : ℝ → Pair → Source → Pair) (m : ℕ) (C : Rate) : Prop where
  bound {D} (hD : D ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ) {v f} (hv : Input v₀ D δ v f) {p a : ℝ}
    (hvp : PairBall (m + 1) v p) (hfp : HBall m f p) (ha : HBall m f a) :
    PairBall (m + 1) (corr Λ v f) (C p * a)
  lip {D} (hD : D ∈ 𝒟) {Λ Λ'} (hΛ : |Λ - Λ₀| ≤ δ) (hΛ' : |Λ' - Λ₀| ≤ δ) {v f v' f'}
    (hv : Input v₀ D δ v f) (hv' : Input v₀ D δ v' f') {p a : ℝ}
    (hvp : PairBall (m + 1) v p) (hfp : HBall m f p)
    (hvp' : PairBall (m + 1) v' p) (hfp' : HBall m f' p)
    (haΛ : |Λ' - Λ| ≤ a)
    (ha : PairBall (m + 1) (v' - v) a) (ha' : HBall m (f' - f) a) :
    PairBall (m + 1) (corr Λ' v' f' - corr Λ v f) (C p * a)
  sharp {D} (hD : D ∈ 𝒟) {Λ Λ'} (hΛ : |Λ - Λ₀| ≤ δ) (hΛ' : |Λ' - Λ₀| ≤ δ) {v f v' f'}
    (hv : Input v₀ D δ v f) (hv' : Input v₀ D δ v' f') {p a : ℝ}
    (hvp : PairBall (m + 1) v p) (hfp : HBall m f p)
    (hvp' : PairBall (m + 1) v' p) (hfp' : HBall m f' p)
    {z'} (hz' : IsSymm z') (ha : PairBall (m + 1) ((z' - v') - corr Λ v f) a)
    (ha' : HBall m (defect (N Λ') v' f' z' - defect (N Λ) v f (v + corr Λ v f)) a) :
    PairBall (m + 1) (z' - (v' + corr Λ' v' f')) (C p * a)

/-- Supported solver about `v₀`. `𝒟` is the family of admissible supports. For `D` in the
family the equation must hold on `E D`. -/
structure Solution (N : ℝ → Pair → Source) (Λ₀ : ℝ) (v₀ : Pair) (𝒟 : Set (Set (V 3)))
    (E : Set (V 3) → Set (V 3)) (δ : ℝ) (corr : ℝ → Pair → Source → Pair) : Prop where
  triangular {D D'} (hD : D ∈ 𝒟) (hD' : D' ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ) {v f v' f'}
    (hv : Input v₀ D δ v f) (hv' : Input v₀ D δ v' f')
    (sv : support (v - v') ⊆ D') (sf : support (f - f') ⊆ D') :
    support (corr Λ v f - corr Λ v' f') ⊆ D'
  symm {D} (hD : D ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ) {v f} (hv : Input v₀ D δ v f) : IsSymm (corr Λ v f)
  support {D} (hD : D ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ) {v f} (hv : Input v₀ D δ v f) :
    support (corr Λ v f) ⊆ D
  eqn {D} (hD : D ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ) {v f} (hv : Input v₀ D δ v f) :
    EqOn (phi (N Λ) (v + corr Λ v f)) (phi (N Λ) v + f) (E D)
  estimate (m : ℕ) (hm : 6 ≤ m) : ∃ C, Estimates N Λ₀ v₀ 𝒟 δ corr m C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract
