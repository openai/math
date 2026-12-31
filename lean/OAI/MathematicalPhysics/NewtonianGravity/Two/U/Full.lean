module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U

open Filter Fold Set
open scoped ContDiff Topology

namespace Rational

/-- Rational coordinates. -/
def pairs : Set (ℝ × ℝ) := range (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)))

def vectors : Set (PC 2) :=
  range (fun q : (Fin 2 → ℚ) × (Fin 2 → ℚ) => ((fun i => (q.1 i : ℝ)), (fun i => (q.2 i : ℝ))))

def shear (v : PC 2) (a : ℝ) (j : ℕ) (z : PC 2) : PC 2 :=
  z + (a * std 2 v z ^ j) • v

inductive Word : (PC 2 → PC 2) → Prop where
| nil : Word id
| shear (v : PC 2) (h : v ∈ vectors) (a : ℚ) (j : ℕ) : Word (Rational.shear v a j)
| comp {f g} : Word f → Word g → Word (f ∘ g)

end Rational

/-- A word of rational polynomial symplectic shears, followed by rational scaling. -/
def RationalChart (C : PC 2 ≃ PC 2) : Prop :=
  ∃ (f : PC 2 → PC 2) (q : ℚ), Rational.Word f ∧ 0 < q ∧ ∀ x, C x = (q : ℝ) • f x

/-- Hyperbolic fixed point with multipliers in nonreal conjugate pairs, given by
explicit real block form. -/
def SaddleFocus (T : PC 2 → PC 2) : Prop :=
  T 0 = 0 ∧
  ∃ (ρ θ : ℝ) (L : P4 ≃L[ℝ] PC 2), 0 < ρ ∧ ρ < 1 ∧ Real.sin θ ≠ 0 ∧
    ∀ z, fderiv ℝ T 0 (L z) = L (ρ • rot θ z.1, ρ⁻¹ • rot θ z.2)

/-- Membership in the stable set, with fixed entry time into the local stable set.
We express this as convergence to zero in a local sense near the parameter set.
In particular on any compact subset of this neighborhood of convergence,
a fixed iterate and all following ones land in an arbitrarily small ball. -/
def ToSaddle (T : PC 2 → PC 2) {X : Type*} [TopologicalSpace X]
    (K : Set X) (g : X → PC 2) : Prop :=
  ∀ᶠ x in 𝓝ˢ K, Tendsto (fun z : ℕ × X => T^[z.1] (g z.2)) (atTop ×ˢ 𝓝 x) (𝓝 0)

/-- Four positions in order of iteration. -/
def positions (T : PC 2 → PC 2) (z : PC 2) (i : Fin 4) : ℝ :=
  (T^[i.val] z).1 0

/-- Cone test on a nontrivial compact arc on the unstable manifold. -/
def LargeArc (T : PC 2 ≃ PC 2) : Prop :=
  ∃ (γ : ℝ → PC 2) (a b : ℝ), a < b ∧
    ToSaddle T.symm (Icc a b) γ ∧
    ∀ᶠ x in 𝓝ˢ (Icc a b), ContDiffAt ℝ 1 γ x ∧
      positions T (γ x) 3 = x ∧
      Soft.Cone (positions T (γ x)) (deriv (positions T ∘ γ) x)

/-- Graph from an exit box reaching the stable manifold. -/
def SaddleGraph (T Y : PC 2 → PC 2) (D A : Set (Rn 2)) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ a : Rn 2 → Rn 2,
    Small k D ε a ∧
    (∀ᶠ d in 𝓝ˢ D, a d ∈ interior A ∧ ContDiffAt ℝ ∞ a d) ∧
    ToSaddle T D (fun d => Y (d, a d))

structure SaddleTests (m b : ℝ) : Prop where
  params : Soft.Params m b
  focus : SaddleFocus (Soft.T m b)
  arc : LargeArc (Soft.T m b)
  reverse : LargeArc (Soft.T m b).symm

/-- Gate test and access. The C^k error is measured in patch parametrizations, see
`GateTest.Matches`. The two differentiation orders refer to the gate and graph
requirements respectively. -/
def Realized (G : GateTest 2) (k j : ℕ) (ε m b : ℝ) : Prop :=
  SaddleTests m b ∧
  ∃ C : PC 2 ≃ PC 2, RationalChart C ∧
    G.Return k ε (std 2) (Soft.T m b) C ∧
    SaddleGraph (Soft.T m b) (C ∘ G.exit) G.D G.A j ε ∧
    SaddleGraph (Soft.T m b).symm (C ∘ G.entry) G.D G.A j ε

def WeakSpec (S : Set Plane) : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε : ℝ), 0 < ε → ∃ p ∈ S, Realized G k 1 ε p.1 p.2

/-- Full strength, including C^k graph bounds (for U we can take S the rational pairs). -/
def FullSpec (S : Set Plane) : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε : ℝ), 0 < ε → ∃ p ∈ S, Realized G k k ε p.1 p.2

/-- Rational approximation input. -/
def RationalApprox : Prop :=
  ∀ (C : PC 2 ≃ PC 2) (a : ℝ), 0 < a → IsChart (std 2) (std 2) C a →
    ∃ X : ℕ → PC 2 ≃ PC 2,
      (∀ n, RationalChart (X n) ∧ ∃ b > 0, IsChart (std 2) (std 2) (X n) b) ∧
      CConvOn ∞ atTop univ (fun n z => X n z) C ∧
      CConvOn ∞ atTop univ (fun n z => (X n).symm z) C.symm

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
