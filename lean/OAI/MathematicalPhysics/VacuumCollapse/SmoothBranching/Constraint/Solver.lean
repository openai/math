module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Res
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ParamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract.ContractDefs

/-!
# Supported repair — main API

On the unit torus. For **full** repair we assume a linearized range density condition
at base data `w`. For **directed** repair there is no such assumption; the constraint
identity is only required to some positive depth into the allowed support.
In both cases we work near an arbitrary fixed cosmological constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section

open PDE Set
open scoped Matrix.Norms.Elementwise

/-- The linearized range density condition of Zd1.2, formulated in
cofactor and momentum variables. The parameter w is in metric and second
form variables. See also the formal-adjoint criterion. -/
def Witness (Λ₀ : ℝ) (D : Set (V 3)) (w : Pair) : Prop :=
  Density (DN Λ₀ (encode w)) D

/-- Input metric and second form v; residual increment f supported in D. -/
structure Input (w : Pair) (D : Set (V 3)) (δ : ℝ) (v : Pair) (f : Source) : Prop where
  valid : Valid v
  near : PairBall 7 (v - w) δ
  small : HBall 6 f δ
  support : Function.support f ⊆ D

/-- Regularity and stability at one level. The polynomial bounds are useful e.g. when
the residual is negligible at a scale but the input grows in high norms. -/
structure Estimates (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (δ : ℝ)
    (z : ℝ → Pair → Source → Pair)
    (m : ℕ) (C : Rate) : Prop where
  bound {D : Set (V 3)} {Λ : ℝ} {v : Pair} {f : Source} {p a : ℝ} :
    D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f →
    PairBall (m + 1) v p → HBall m f p →
    HBall m f a →
    PairBall (m + 1) (z Λ v f - v) (C p * a)
  lip {D : Set (V 3)} {Λ Λ' : ℝ} {v v' : Pair} {f f' : Source} {p a : ℝ} :
    D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ → Input w D δ v f → Input w D δ v' f' →
    PairBall (m + 1) v p → HBall m f p → PairBall (m + 1) v' p → HBall m f' p →
    |Λ' - Λ| ≤ a → PairBall (m + 1) (v' - v) a → HBall m (f' - f) a →
    PairBall (m + 1) (z Λ' v' f' - z Λ v f) (C p * a)

/-- z returns the *new data*, not the increment. -/
structure Solves (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (E : Set (V 3) → Set (V 3))
    (δ : ℝ) (z : ℝ → Pair → Source → Pair) : Prop where
  valid {D : Set (V 3)} {Λ : ℝ} {v : Pair} {f : Source} :
    D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f → Valid (z Λ v f)
  support {D : Set (V 3)} {Λ : ℝ} {v : Pair} {f : Source} :
    D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f → Function.support (z Λ v f - v) ⊆ D
  res {D : Set (V 3)} {Λ : ℝ} {v : Pair} {f : Source} :
    D ∈ 𝒟 → |Λ - Λ₀| ≤ δ → Input w D δ v f → EqOn (Res Λ (z Λ v f)) (Res Λ v + f) (E D)
  estimate (m : ℕ) (hm : 6 ≤ m) : ∃ C : Rate, Estimates Λ₀ w 𝒟 δ z m C

def HasSolver (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (E : Set (V 3) → Set (V 3)) : Prop :=
  ∃ δ > 0, ∃ z, Solves Λ₀ w 𝒟 E δ z

class API : Prop where
  /-- Supported repair as in Zd1. -/
  full (Λ₀ : ℝ) (w : Pair) (D : Set (V 3)) (hw : Valid w) (h7 : ∃ b, PairBall 7 w b)
    (hc : ConeFamily {D}) (hd : Witness Λ₀ D w) :
    HasSolver Λ₀ w {D} (fun _ => univ)
  /-- Directed repair, simultaneous for a cone family (cf. Al). -/
  directed (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (hw : Valid w) (h7 : ∃ b, PairBall 7 w b)
    (hc : ConeFamily 𝒟) :
    ∃ a > 0, HasSolver Λ₀ w 𝒟 (fun D => front D a)

/-! ## Cofactor-momentum version, including sharper stability -/

namespace Encoded

def HasSolver (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (E : Set (V 3) → Set (V 3)) : Prop :=
  ∃ δ > 0, ∃ corr, Contract.Solution N Λ₀ w 𝒟 E δ corr

class API : Prop where
  full (Λ₀ : ℝ) (w : Pair) (D : Set (V 3)) (hw : Valid w) (h7 : ∃ b, PairBall 7 w b)
    (hc : ConeFamily {D}) (hd : Density (DN Λ₀ w) D) :
    HasSolver Λ₀ w {D} (fun _ => univ)
  directed (Λ₀ : ℝ) (w : Pair) (𝒟 : Set (Set (V 3))) (hw : Valid w) (h7 : ∃ b, PairBall 7 w b)
    (hc : ConeFamily 𝒟) :
    ∃ a > 0, HasSolver Λ₀ w 𝒟 (fun D => front D a)

end Encoded

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
