module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SeedClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.House

/-!
# Fixed geometric data for seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

abbrev Poly (ι : Type) := MvPolynomial ι Qbar

variable {ι : Type}

/-- Coefficients over an intermediate field. -/
def Based (E : IntermediateField ℚ Qbar) (P : Poly ι) : Prop :=
  ∀ m, P.coeff m ∈ E

/-- Integral with log-house ≤ H. -/
def Small (H : ℝ) (P : Poly ι) : Prop :=
  ∀ m, House H (P.coeff m)

variable (X : Surface)

structure Equations where
  d : ℕ
  pos : 0 < d
  set : Set (Poly X.I)
  finite : set.Finite
  hom {P} : P ∈ set → P.IsHomogeneous d
  based {P} : P ∈ set → Based X.K.toIntermediateField P
  small {P} : P ∈ set → ∃ H, Small H P
  locus {z : X.I → Qbar} : z ≠ 0 →
    ((∀ P ∈ set, P.eval z = 0) ↔ ∃ x, X.Coords x z)

structure Projection where
  π : Fin (X.g + 1) → Poly X.I
  hom i : (π i).IsHomogeneous 1
  based i : Based X.K.toIntermediateField (π i)
  small i : ∃ H, Small H (π i)
  free {x z} : X.Coords x z → ∃ i, (π i).eval z ≠ 0

def Projection.Good {X} (P : Projection X) (q : Nat.Primes) : Prop :=
  ∀ (u : Above q) {x z}, X.Normal u x z → ∃ i, u.abs ((P.π i).eval z) = 1

structure Independent where
  b : Fin (X.g + 1) → X.I
  independent {P : Poly (Fin (X.g + 1))} {d} :
    P.IsHomogeneous d → P ≠ 0 →
    ∃ x z, X.Coords x z ∧ P.eval (fun i => z (b i)) ≠ 0

/-- Addition laws, with homogeneous dependence on second tuple encoded
separately for each coefficient of first tuple monomials. -/
structure Laws where
  d : ℕ
  e : ℕ
  dpos : 0 < d
  epos : 0 < e
  n : ℕ
  poly : Fin n → (X.I → Qbar) → X.I → Poly X.I
  hom j w i : (poly j w i).IsHomogeneous d
  coeff j i m : ∃ c : Poly X.I, c.IsHomogeneous e ∧
    Based X.K.toIntermediateField c ∧ (∃ H, Small H c) ∧
    ∀ w, (poly j w i).coeff m = c.eval w
  law {x y z w} : X.Coords x z → X.Coords y w → ∀ j,
    (fun i => (poly j w i).eval z) = 0 ∨
    X.Coords (x + y) (fun i => (poly j w i).eval z)
  cover {x y z w} : X.Coords x z → X.Coords y w →
    ∃ j, X.Coords (x + y) (fun i => (poly j w i).eval z)

/-- A subset of X cut out by homogeneous equations of degree d. -/
def Cut (d : ℕ) (Z : Set X.Pt) : Prop :=
  ∃ S : Set (Poly X.I), (∀ P ∈ S, P.IsHomogeneous d) ∧
    ∀ ⦃x z⦄, X.Coords x z → (x ∈ Z ↔ ∀ P ∈ S, P.eval z = 0)

structure CutFacts where
  dim : Set X.Pt → ℕ
  bound : ∃ D, ∀ Z, dim Z ≤ D
  drop {d Z} : Cut X d Z → Z ≠ Set.univ → Z.Infinite →
    Set.Finite {y | dim Z ≤ dim {x ∈ Z | x + y ∈ Z}}
  tors {d Z} : Cut X d Z →
    (∀ x, (∃ n : ℕ, n ≠ 0 ∧ n • x = 0) → x ∈ Z) → Z = Set.univ

/-- Local coordinates give isometries on residue tubes.
Stated on any smaller positive radius r for convenience. -/
def Tubes (q : Nat.Primes) : Prop :=
  ∀ (u : Above q) (x : X.Pt) (z : X.I → Qbar) (b : X.I),
    X.Normal u x z → z b = 1 →
    ∀ r : ℝ, 0 < r → r < 1 →
    ∃ v : Fin X.g → X.I,
      (∀ a : Fin X.g → Qbar, (∀ i, u.abs (a i - z (v i)) ≤ r) →
        ∃ y w, X.Close u r x y ∧ X.Normal u y w ∧ w b = 1 ∧ ∀ i, w (v i) = a i) ∧
      (∀ y y' w w', X.Close u r x y → X.Close u r x y' →
        X.Normal u y w → X.Normal u y' w' → w b = 1 → w' b = 1 →
        ∀ t : ℝ, (∀ i, u.abs (w (v i) - w' (v i)) ≤ t) →
        ∀ j, u.abs (w j - w' j) ≤ t)

/-- Division lifts residue congruences. -/
def Division (q : Nat.Primes) : Prop :=
  ∀ (u : Above q) (r : ℝ), r < 1 → ∀ i : ℕ, let n : ℕ := 2^i
    ∀ x y : X.Pt, X.Close u r (n • x) (n • y) →
      ∃ γ : X.Pt, n • γ = 0 ∧ X.Close u r x (y + γ)

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
