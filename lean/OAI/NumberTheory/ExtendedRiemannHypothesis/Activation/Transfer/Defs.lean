module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Momentum space and virtual spectral algebras

Definitions corresponding to §"The local algebraic test" (r:axioms).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

/-- Embedding by all real linear coordinates into the product of extended real lines. -/
def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫

/-- Momentum space `𝓜`: the closure of planar momenta, retaining all linear coordinates. -/
def Momentum : Type := ↥(closure (range evalMomentum))

namespace Momentum

instance : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))

/-- View a planar point in momentum space. -/
def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩

instance : Zero Momentum := ⟨of 0⟩

/-- Extended real coordinate: pairing with a site `u`. -/
def coord (P : Momentum) : Plane → EReal := P.1

/-- Horizontal coordinate. -/
abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)

/-- Vertical coordinate. -/
abbrev r (P : Momentum) : EReal := P.coord (EuclideanSpace.single 1 1)

/-- Closed addition relation (allows even opposite infinities on a coordinate). -/
def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))

end Momentum

/-- Virtual spectral algebra for a tag cutoff `m`. The unital algebra map
`(E → k) →ₐ[k] A` from label functions should be supplied separately.

Index convention: spectrum at 0 is empty; for tags beyond `m` we repeat
the spectrum at `m`. The product axiom is phrased for *failure* (membership
in the spectrum at index `i`). Then one must have a splitting with numbers
`a b < i` bounding the highest passed tags of the factors, and with their sum
also less than `i` except when both momenta are zero. -/
structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  /-- Spectrum at a tag: where passing fails. -/
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  /-- Contrapositive product rule. -/
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  /-- Spectral splitting across an affine cut. Also allows `u=0` (trivial splitting). -/
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})

namespace SpectralAlgebra

attribute [instance] ring algebra

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

instance : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩

/-- Passing a tag. -/
def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x

/-- Highest passed tag up to the cutoff `m`. -/
def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis
