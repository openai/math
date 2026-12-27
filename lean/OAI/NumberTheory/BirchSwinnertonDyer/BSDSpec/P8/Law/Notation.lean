module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
public import Mathlib.NumberTheory.Padics.PadicNumbers


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Abelian Conductor CategoryTheory

variable (E : Points ℚ) (ℓ : Nat.Primes)

/-- Point base extension. -/
def includePts {F : Type} [Field F] (A : Points F)
    (L : Type) [Field L] [Algebra F L] : A.rational →+ A.pts L :=
  A.map (algebraMap F L) rfl

/-- Trivial action on ℓ-th roots of unity. -/
def FixesMu (σ : Galois ℚ) : Prop := cyclo ℚ ℓ.val σ = 1

/-- Geometric ℓ-torsion. -/
abbrev Tors := E.ntors ℓ.val

/-- Full symplectic image (stated on the kernel of the cyclotomic
character). Some perfect alternating pairing on the ℓ-torsion has
isometry group exactly the image of that kernel. In particular
full GSp for the polarization pairing suffices, since the
multiplier is cyclotomic. -/
def FullImage : Prop :=
  ∃ b : Tors E ℓ →+ Tors E ℓ →+ ZMod ℓ.val,
    (∀ x, b x x = 0) ∧ (∀ x, (∀ y, b x y = 0) → x = 0) ∧
    ∀ g : Tors E ℓ ≃+ Tors E ℓ, (∀ x y, b (g x) (g y) = b x y) ↔
      ∃ σ, FixesMu ℓ σ ∧ ∀ x, E.act σ x.val = (g x).val

def AutoDual (P : BiLine E E) : Prop :=
  P.IsDuality ∧ P.Symmetric (𝟙 E)

/-- ℓ-primary part of Sha trivial, stated at level ℓ. -/
def ShaClean {F : Type} [Field F] [NumberField F] (A : Points F) (ℓ : Nat.Primes) : Prop :=
  ∀ C, ∀ x : Sel A C ⊤, ℓ.val • x = 0 → x = 0

structure Hypotheses (P : BiLine E E) : Prop where
  av : E.IsAV
  pos : 0 < E.dim
  dual : AutoDual E P
  odd : Odd ℓ.val
  components : E.ComponentUnit ℓ.val
  sha : ShaClean E ℓ
  image : FullImage E ℓ

/-- All geometric endomorphisms are integers; used in dimension 1. -/
def NonCM : Prop :=
  ∀ f : End (E.over (AlgebraicClosure ℚ)), ∃ n : ℤ, f = n • 1

/-- Primes of good reduction, 1 mod ℓ. -/
def eligible : Set Nat.Primes :=
  {q | (E.over ℚ_[q]).Extends (integers ℚ_[q]) ∧ ℓ.val ∣ q.val - 1}

/-- ℓ-Selmer dimension over the field of degree ℓ is equal to
the rank over ℚ. This is one of the equivalent tests (and defines
an event independent of P and of any character or lift choices). -/
def Minimal (q : Nat.Primes) : Prop :=
  let A := E.over (K q ℓ.val)
  ∀ C, Nat.card (Sel A C (A.ntors ℓ.val)) = ℓ.val ^ E.rank

/-- Relations at q. At an eligible prime we can equivalently test
on reduction over 𝔽_q, as also for the spanning condition below. -/
def Relation (q : Nat.Primes) (x : E.rational) : Prop :=
  ∃ y : E.pts ℚ_[q], ℓ.val • y = includePts E ℚ_[q] x

def Spanning (q : Nat.Primes) : Prop :=
  ∀ x : E.pts ℚ_[q], ∃ (y : E.rational) (z : E.pts ℚ_[q]),
    x = includePts E ℚ_[q] y + ℓ.val • z

/-- Relations read on a Frobenius class. -/
def Rel (σ : Galois ℚ) (x : E.rational) : Prop :=
  ∃ y : E.geom, ℓ.val • y = includePts E _ x ∧ E.act σ y = y

def fixedCount (σ : Galois ℚ) : ℕ :=
  Nat.card {x : Tors E ℓ // E.act σ x.val = x.val}

/-- Frobenius class on the ℓ-torsion. -/
def linear (σ : Galois ℚ) : Set Nat.Primes :=
  {q ∈ eligible E ℓ | ∃ τ, ArithFrob q τ ∧
    ∀ x : Tors E ℓ, E.act τ x.val = E.act σ x.val}

/-- Frobenius class on the field of ℓ-th parts of rational points. -/
def parts (σ : Galois ℚ) : Set Nat.Primes :=
  {q ∈ eligible E ℓ | ∃ τ, ArithFrob q τ ∧
    ∀ (x : E.rational) (y : E.geom),
      ℓ.val • y = includePts E _ x → E.act τ y = E.act σ y}

/-- Symmetric forms on the relations modulo ℓ, presented on
rational points and padded by zero outside the relations. -/
structure Form (R : E.rational → Prop) where
  value : E.rational → E.rational → ZMod ℓ.val
  symm (x y) : value x y = value y x
  add (x y z) : R x → R y → value (x + y) z = value x z + value y z
  kills (x y) : value (ℓ.val • x) y = 0
  pad (x y) : ¬ R x → value x y = 0

variable {E ℓ}

def Form.Nonsingular {R} (b : Form E ℓ R) : Prop :=
  ∀ x, R x → (∀ y, R y → b.value x y = 0) → ∃ z, ℓ.val • z = x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
