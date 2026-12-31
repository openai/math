module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver

/-!
# A local classical witness against adjoint constraint kernels

Interface for the argument in Zd1.2. `AdjKernel Λ w y U` is the *classical*
formal adjoint constraint PDE, on `y` (an adjoint scalar and 3-vector),
for the linearization at the base data `w` (metric, second form). As in
Zd1.1 we use cofactor-momentum variations and the modified constraint outputs.
Pairings use coordinate measure and coordinate dot product.

`AdjWitness` requires a witness patch per interior component (up to integer
translation): a patch with no nonzero solution to this adjoint equation.
`Adj.API.witness` deduces the analytic density property needed for supported repair
from `AdjWitness`. The proof uses no vacuum assumption; we directly propagate
vanishing via the adjoint equation, as in the “Partial vacuum” variant of Zd1.4.

As in Zd1.2 these witness patches can be obtained from vacuum data
with no local Killing fields. Here we also allow a cosmological constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter PDE
open scoped Matrix.Norms.Elementwise Topology

namespace Adj

open Change

/-- Linearized lower-term coefficient applied to a variation of the jet. -/
def coef (Λ : ℝ) (w : Pair) (q : Jet) : Source :=
  fun x => fderiv ℝ (lower Λ) (jet (encode w) x) q

/-- Unit symmetric test (twice unit on diagonal). -/
def sym (i j : Fin 3) : Mat 3 3 :=
  Matrix.single i j 1 + Matrix.single j i 1

def hDir (i j : Fin 3) : Jet := ((sym i j, 0), 0)
def dDir (i j k : Fin 3) : Jet := (0, Pi.single k (sym i j))
def kDir (i j : Fin 3) : Jet := ((0, sym i j), 0)

def sc (y : Source) (x : V 3) : ℝ := (y x).1
def vec (y : Source) (i : Fin 3) (x : V 3) : ℝ := (y x).2 i

def pair (y z : Source) (x : V 3) : ℝ :=
  sc y x * sc z x + ∑ i, vec y i x * vec z i x

/-- Adjoint tested against a cofactor component. -/
def cofactor (Λ : ℝ) (w : Pair) (y : Source) (i j : Fin 3) (x : V 3) : ℝ :=
  pd j (pd i (sc y)) x + pd i (pd j (sc y)) x +
    (pair y (coef Λ w (hDir i j)) x +
      ∑ k, -pd k (pair y (coef Λ w (dDir i j k))) x)

/-- Adjoint tested against a momentum component. -/
def momentum (Λ : ℝ) (w : Pair) (y : Source) (i j : Fin 3) (x : V 3) : ℝ :=
  -pd j (vec y i) x + -pd i (vec y j) x + pair y (coef Λ w (kDir i j)) x

end Adj

open Adj

/-- Classical kernel of the formal adjoint constraint operator on an open set. -/
def AdjKernel (Λ : ℝ) (w : Pair) (y : Source) (U : Set (V 3)) : Prop :=
  ContDiffOn ℝ 2 y U ∧
    ∀ x ∈ U, ∀ i j, cofactor Λ w y i j x = 0 ∧ momentum Λ w y i j x = 0

/-- A patch without nonzero classical adjoint kernels in each interior
component of the repair region (up to integer translation). -/
def AdjWitness (Λ : ℝ) (w : Pair) (D : Set (V 3)) : Prop :=
  ∀ x ∈ interior D, ∃ n : Freq, ∃ U ⊆ interior D, IsOpen U ∧
    (U ∩ connectedComponentIn (interior D) (x + fun i => (n i : ℝ))).Nonempty ∧
    ∀ y, AdjKernel Λ w y U → EqOn y 0 U

class Adj.API : Prop where
  witness {Λ : ℝ} {w : Pair} {D : Set (V 3)}
    (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w)
    (hd : IsPeriodic (fun x => x ∈ D))
    (h : AdjWitness Λ w D) : Witness Λ D w

/-! ## Locality -/

variable {Λ : ℝ} {w w' : Pair} {y : Source} {U U' : Set (V 3)}

theorem AdjKernel.mono (h : AdjKernel Λ w y U) (hU : U' ⊆ U) : AdjKernel Λ w y U' :=
  ⟨h.1.mono hU, fun x hx => h.2 x (hU hx)⟩

open Change

theorem AdjKernel.congr (h : AdjKernel Λ w y U) (hU : IsOpen U) (hw : EqOn w w' U) :
    AdjKernel Λ w' y U := by
  have hp (q : Jet) : EqOn (pair y (coef Λ w' q)) (pair y (coef Λ w q)) U := by
    intro x hx
    have he : encode w' =ᶠ[𝓝 x] encode w :=
      (hU.eventually_mem hx).mono fun _ hz => congrArg enc (hw hz).symm
    have hf : fst (encode w') =ᶠ[𝓝 x] fst (encode w) :=
      he.mono fun _ hz => congrArg Prod.fst hz
    have hj : jet (encode w') x = jet (encode w) x := by
      simp only [jet, pd, he.self_of_nhds, hf.fderiv_eq]
    simp only [pair, sc, vec, coef, hj]
  refine ⟨h.1, fun x hx i j => ?_⟩
  have hd (k : Fin 3) (q : Jet) :
      pd k (pair y (coef Λ w' q)) x = pd k (pair y (coef Λ w q)) x := by
    simp only [pd, ((hp q).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
  simp only [cofactor, momentum, fun q => hp q hx, hd]
  exact h.2 x hx i j

/-! ## Interior regularity interface -/

open scoped ContDiff in
/-- Density from absence of a nonzero interior adjoint solution, contrapositive. -/
class Ell.API : Prop where
  failure {Λ : ℝ} {w : Pair} {D : Set (V 3)}
      (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w)
      (hd : IsPeriodic fun x => x ∈ D) (h : ¬ Witness Λ D w) :
    ∃ y : Source, IsPeriodic y ∧ ContDiffOn ℝ 2 y (interior D) ∧
      (∃ x ∈ interior D, y x ≠ 0) ∧
      ∀ u : Pair, IsPeriodic u → ContDiff ℝ ∞ u → IsSymm u → tsupport u ⊆ interior D →
        ∫ x, Adj.pair y (L u + DN Λ (encode w) u) x ∂vol = 0
  coefficients {Λ : ℝ} {w : Pair}
      (hp : IsPeriodic w) (hs : ContDiff ℝ 48 w) (hv : Valid w) (q : Jet) :
    IsPeriodic (Adj.coef Λ w q) ∧ ContDiff ℝ 47 (Adj.coef Λ w q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
