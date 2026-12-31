module

public import OAI.NumberTheory.Langlands.ED.Physical.Torches

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

abbrev Labels := { q : Label // q.Unit }

abbrev Tests (R : Arith) := Labels → Cargo R Bool

def mark (i : Bool) : Bool → GaussRat :=
  fun k => if k = i then 1 else 0

def axis (i : Bool) : Bool → ℂ := GaussRat.toComplex ∘ mark i

def beam (t : Tests R) (q : Labels) : Torch R Bool :=
  ⟨t q,axis false,axis true,q.val⟩

def bank (t : Tests R) : Set (Torch R Bool) :=
  Set.range (beam t) ∪ Set.range (fun q => (beam t q).back)

def diagonal (A B : ℚ) : Width Bool :=
  A • Width.sq (mark false) + B • Width.sq (mark true)

structure Test (s : Scalar R) (X : Cargo R Bool) : Prop where
  upper : Upper X.D
  pencil : IsPencil s.target X.D X.A
  neutral : ∀ W ∈ X.D, Arith.Bundle.Neutral (R := R) (X.A W)
  diag (A B : ℚ) : 0 < A+B →
    diagonal A B ∈ X.D ∧ brank (X.A (diagonal A B)) = (A:ℝ) + (B:ℝ)

/-- Contraction; old variables on right. -/
def shot (x y : d → ℂ) (P : MP (Bool ⊕ d)) : ℂ :=
  edge (leftRow (axis true)) (rightRow y)
    (edge (leftRow (axis false)) (rightRow x) P) 0

def vert (s : Scalar R) (Y : Cargo R d) (x y : d → ℂ) : Label :=
  ⟨vgram Y.D Y.A x y,s.vomega Y.D Y.A x y⟩

def horiz (s : Scalar R) (A : Diagram d R.B) (x y : d → ℂ) : Label :=
  ⟨gram A x y,s.homega A x y⟩

/-- Tests as in probes, plus interpretation of both anomaly-based forms
in terms of physical contractions. -/
structure IsPhysical (s : Scalar R) (t : Tests R) : Prop where
  test : ∀ q, Test s (t q)
  cycles : Cycles s (bank t)
  vertical (q : Labels) {d : Type} [Fintype d] (Y : Cargo R d) :
    s.Vertical Y.D Y.A → ∀ x y,
      shot x y (pair s (t q) Y).rk = (q.val * vert s Y x y).halo
  horizontal (q : Labels) {d : Type} [Fintype d] {A} :
    s.Horizontal (d := d) A → ∀ x y,
      shot x y (pair s (t q) ⟨Set.univ,A⟩).deg / brank (A 0) =
        (q.val * horiz s A x y).halo

end OAI.NumberTheory.Langlands.ED.Physical
