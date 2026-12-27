module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config

/-!
# Scalar-geometric input for tangent and transport estimates

`Twins` means a pair of small round disks in each of several disjoint large
chart disks.

`Remits` is the local meromorphic interpolation property with a bound on
other poles, used in the C12 cost inequality. This property is at **one
finite level**; for a sequence of matrices, one fixes the configuration and
pole divisor, and lets the centers tend to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [Surface X]

/-- Meromorphic order at least `l` on the punctured germ. -/
def Depth (x : X) (l : ℤ) (f : X → ℂ) : Prop :=
  ∀ (c : Chart X), ∀ w ∈ c.source, c w = x →
    Laurent.Starts l (fun z => f (c (w + z)))

variable {S : Type}

/-- Geometric pair of disks (multisheet allowed). -/
def Twins (R r : ℝ) (H : Config X (S ⊕ S)) : Prop :=
  0 < r ∧ r ≤ 1/4 ∧ ∃ c : S → Chart X,
    (∀ i, Metric.closedBall 0 R ⊆ (c i).source) ∧
    (Pairwise fun i j => Disjoint (c i '' Metric.closedBall 0 R)
      (c j '' Metric.closedBall 0 R)) ∧
    (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → (H.hole (.inl i)).map z = c i (r * z)) ∧
    (∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → (H.hole (.inr i)).map z = c i (1 + r * z))

/-- One scalar trace: simultaneous realization of given source and target
coefficients on all sheets by a scalar meromorphic function, with an
auxiliary divisor bound elsewhere (on negative order). -/
def Letter {L M : ℕ} (H : Config X (S ⊕ S)) (d : X → ℕ)
    (δ : S ⊕ S → ℂ) (src : S → Fin L → ℂ) (tgt : S → Fin M → ℂ) : Prop :=
  ∃ f : X → ℂ,
    (∀ x, (∀ i, (H.hole i).map (δ i) ≠ x) → Depth x (-(d x : ℤ)) f) ∧
    (∀ i : S, Laurent.Starts 0 (fun z => f ((H.hole (.inl i)).map (δ (.inl i) + z)) -
      ∑ j : Fin L, z ^ ((j.1 : ℤ) - (L : ℤ)) * src i j)) ∧
    (∀ i : S, Laurent.Starts M (fun z => f ((H.hole (.inr i)).map (δ (.inr i) + z)) -
      ∑ j : Fin M, z ^ j.1 * tgt i j))

/-- Matrix meromorphically transportable on a finite register.
Frames go local → global at each disk; mode order is increasing exponents.
`d` is an effective bound for allowed poles away from centers. No requirement
that its support avoid the disks or centers. -/
def Remits {L M : ℕ} {A : Type} [Fintype A] (H : Config X (S ⊕ S)) (d : X → ℕ)
    (δ : S ⊕ S → ℂ) (frame : S ⊕ S → Equiv.Perm A)
    (T : Matrix (Fin M × A) (Fin L × A) ℂ) : Prop :=
  ∀ v : Fin L × A → ℂ, ∀ a : A, Letter H d δ
    (fun i j => v (j, (frame (.inl i)).symm a))
    (fun i j => T.mulVec v (j, (frame (.inr i)).symm a))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
