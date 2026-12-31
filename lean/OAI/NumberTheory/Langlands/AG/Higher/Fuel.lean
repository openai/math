module

public import OAI.NumberTheory.Langlands.AG.Higher.Ordinary
public import OAI.NumberTheory.Langlands.AG.OrbitSpace
public import OAI.NumberTheory.Langlands.AG.ChowSupport
public import OAI.NumberTheory.Langlands.AG.BivCore
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-!
# Fuel interface

Higher-Chow consequence seam: fuel on Good spaces. No higher internals
need to be used after demonstrating this axiom package.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k}

/-- Finite-cover criterion. -/
structure Covered (f : X ⟶ Y) : Prop where
  uc : UniversallyClosed f
  diag : IsOpen (Set.range (ptMap (pb.lift (𝟙 _) (𝟙 _)
      (show 𝟙 X ≫ f = 𝟙 X ≫ f from rfl))))
  count : ∃ d : ℕ, d > 0 ∧ ∀ y : Y.BasePts, (f.app ⁻¹' {y}).ncard = d

/-- Locally trivial affine bundle on ordinary schemes. -/
def Hut (f : X ⟶ Y) (ι : Type) : Prop :=
  ∀ y : Y.Pt, ∃ (U : Space k) (j : U ⟶ Y) (g : AffSpace U ι ⟶ X),
    OpenImm j ∧ y ∈ Set.range (ptMap j) ∧ IsPullback g (AffSpace.π U ι) f j

variable (k)

/-- Higher support abstraction. Fuel rapidly reduces the proof of support
to geometry. Intended: fuel X m i means for t+i≤m higher homology in
dimension i vanishes, except equality allows beads from zero-cycles
in the simplex interior. -/
structure Fuel [BM (Space k)] where
  book : Book k
  ordinary : book.Ordinary
  ok : Space k → ℤ → ℤ → Prop

  mono {X : Space k} [Good X] {m m' i} : m' ≤ m → ok X m i → ok X m' i
  zero {X : Space k} [Good X] (i) : ok X 0 i
  empty {X : Space k} [Good X] (h : IsEmpty X.Pt) (m i) : ok X m i
  perfect {X Y : Space k} [Good X] [Good Y] {p : ℕ} [Fact p.Prime] [CharP k p]
      [PerfectRing k p] {f : X ⟶ Y} : PerfectEquiv p f → ∀ (m i), ok X m i ↔ ok Y m i
  excise {X : Space k} [Good X] {s : Set X.Pt} {m i} :
    IsClosed s → ok (locus s) m i → ok (locus sᶜ) m i → ok X m i
  cover {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} {m i} :
    Covered f → ok X m i → ok Y m i
  high {U X : Space k} [Good U] [Good X] {j : U ⟶ X} {m i} :
    OpenImm j → dimSet (Set.range (ptMap j))ᶜ ≤ dimBound (i - 1) → ok X m i → ok U m i
  hut {X Y : Space k} [Good X] [Good Y] {ι : Type} [Finite ι]
      {E B : Space k} [QP E] [QP B] {f : E ⟶ B}
      {a : X ⟶ E} {b : X ⟶ Y} {g : Y ⟶ B} :
    Hut f ι → IsPullback a b f g → ∀ (m i),
      ok X (m + Nat.card ι) (i + Nat.card ι) ↔ ok Y m i

  prod (X : Space k) [Good X] (ι : Type) [Finite ι] (m i) :
    ok (AffSpace (pt k) ι ×ₛ X) (m + Nat.card ι) (i + Nat.card ι) ↔ ok X m i
  support {W X : Space k} [Good W] [Good X] {j : W ⟶ X} {m i} {t : ℕ} :
    ClosedImm j → ok (locus (Set.range (ptMap j))ᶜ) m i → i+t < m → book.Equi j i t
