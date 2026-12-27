module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Stamp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Decoding all places and conductor

Use learned good polynomials to obtain arbitrary ones.
Return also the full profile of dimensions fixed by upper
ramification groups, and conductor exponents (as rationals; proved natural).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (F : Frame K)

namespace Letter

open NumberField

/-! Lower and upper ramification, upper index on (−1,∞) with every
nonpositive argument giving inertia. -/

variable (v : F.V) (L : Ext K)

def lower (i : ℕ) : Subgroup Gal(L/K) :=
  let p := Ideal.span {x : 𝓞 L | (F.prolong v).abs (x : L) < 1}
  (p^(i+1)).inertia _

def lowerIndex (u : ℝ) : ℕ :=
  sInf {i | u ≤ ∑ j ∈ Finset.range i,
    (Nat.card (lower F v L (j+1)) : ℝ) / Nat.card (lower F v L 0)}

def upper (u : ℝ) : Subgroup (Galois K) :=
  ⨅ L' : Ext K,
    (lower F v L' (lowerIndex F v L' u)).comap (restr L')

/-! Given characteristic polynomials modulo ℓ. -/

abbrev imageI := (F.inertia v).map (restr L)

def avg {α R : Type} [Finite α] [Field R] (f : α → R) : R :=
  letI := Fintype.ofFinite α
  (∑ i, f i) / Fintype.card α

variable (g : ℕ) (ℓ : Nat.Primes) (t : Gal(L/K) → Polynomial (ZMod ℓ))

/-- Lift all the full characteristic polynomials for a Frobenius
power times inertia. -/
def Lift (D : Fin (2*g) → imageI F v L → Polynomial ℤ) : Prop :=
  ∀ j i, Box (2*g) (F.q v ^ (j.val+1)) (D j i) ∧
    (D j i).map (Int.castRingHom _) = t ((geo F L v)^(j.val+1) * i)

/-- Average traces using only the low roots. -/
def Recover (D : Fin (2*g) → imageI F v L → Polynomial ℤ) (P : Polynomial ℤ) : Prop :=
  Box (2*g) (F.q v) P ∧ P.coeff 0 ≠ 0 ∧
    ∀ j : Fin (2*g), ((toC P).roots.map (· ^ (j.val+1))).sum =
      avg fun i =>
        ((toC (D j i)).roots.filter (fun z => ‖z‖ < (F.q v ^ (j.val+1) : ℕ))).sum

/-- At inertia, read the degree. On wild subgroups, average mod ℓ. -/
def readDim (P : Polynomial ℤ) (i : ℕ) : ℕ :=
  if i = 0 then P.natDegree else
    (avg fun σ : lower F v L i => -(t σ).nextCoeff).val

def readConductor (d : ℕ → ℕ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N,
    (Nat.card (lower F v L i) : ℚ) / Nat.card (lower F v L 0) * ((2 : ℚ)*g - d i)

abbrev Post := Polynomial ℤ → (ℝ → ℕ) → ℚ → Prop

def finish (post : Post) : Prop :=
  (∀ σ σ', IsConj σ σ' → t σ = t σ') ∧
    pick (Lift F v L g ℓ t) fun D =>
    pick (Recover F v L g D) fun P =>
    pick (fun N => 0 < N ∧ lower F v L N = ⊥) fun N =>
      let d := readDim F v L ℓ t P
      post P (fun u => d (lowerIndex F v L u)) (readConductor F v L g d N)

def Big : Prop :=
  2*g+2 < ℓ.val ∧ ℓ ≠ F.p v ∧
    2*(1 + F.q v ^ (2*g))^(2*g) < ℓ.val

end Letter

open Letter

/-- Either query directly at a good place, or use a large auxiliary
prime ℓ, test places outside an enlarged S, and lift from mod ℓ. -/
def query (g : ℕ) (S T : Finset F.V) (θ : ℚ) (y : T → ℕ) (v : F.V)
    (post : Post) : Prop :=
  if v ∈ S then
    pick (Big F v g) fun ℓ =>
    pick (fun S' => S ⊆ S' ∧ Above F S' ℓ) fun S' =>
    pick (Cover F S' (matrixBound g ℓ)) fun L =>
    pick (fun w => ∀ σ, w σ ∉ S' ∧ IsConj (geo F L (w σ)) σ) fun w =>
      readGood F g S T θ y w fun R =>
        finish F v L g ℓ (fun σ => (R σ).map (Int.castRingHom _)) post
  else
    readGood F g S T θ y (fun _ : Unit => v) fun R =>
      post (R ()) (fun _ => 2*g) 0

open MeasureTheory

/-- Delivered polynomial, upper dimension profile d (for every
real argument, taking inertia also before −1), and conductor
exponent c are correct. -/
def Correct (A : Points K) (v : F.V) (P : Polynomial ℤ) (d : ℝ → ℕ) (c : ℚ) : Prop :=
  RightPoly F A v P ∧
  (∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (H : H1 A ℓ), ℓ ≠ F.p v →
    ∀ u, Module.finrank ℂ (Representation.invariants (H.ρ.comp (upper F v u).subtype)) = d u) ∧
  (∃ m : ℕ, c = m) ∧
  IntegrableOn (fun u => (2 : ℝ)*A.dim - d u) (Set.Ioi (-1)) ∧
  (c : ℝ) = ∫ u in Set.Ioi (-1 : ℝ), (2 : ℝ)*A.dim - d u

def Delivered (g : ℕ) (S T : Finset F.V) (θ : ℚ) (y : T → ℕ) (A : Points K) : Prop :=
  ∀ v, query F g S T θ y v (Correct F A v)

def LetterResult : Prop :=
  ∀ g S T θ y (A : Points K), RangeOK g θ → Above F S 2 → Cert F g S T θ →
    A.IsAV → A.dim = g → Safe F S A → ErrOK F T θ y A →
    Delivered F g S T θ y A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
