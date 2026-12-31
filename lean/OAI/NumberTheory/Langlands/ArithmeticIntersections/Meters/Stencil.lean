module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Rack.Defs

/-! # Marking via sample families

For each system of meters samples, a stencil specifies which motions of the
samples should become joint Jensen generators. This is stable through transports
since the names of the meters survive. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Topology BLine

variable {K : LabelKit} {p : Nat.Primes}

/-- A typed sample name. -/
inductive Samples.Draw (σ : Samples K) (p : Nat.Primes) : Lab K → Type 1 where
  | mk (i : σ.Name p) : σ.Draw p (σ.lab i)

variable {σ : Samples K} {A : Lab K}

def Samples.Draw.term (Y : Shots K) : σ.Draw p A → Term σ Y p A
  | .mk i => .sample i

def Samples.Draw.sq : σ.Draw p A → ℝ
  | .mk i => σ.sq i

def Samples.Draw.eval {X : Lab K → Type}
    (sample : ∀ i : σ.Name p, X (σ.lab i)) : σ.Draw p A → X A
  | .mk i => sample i

/-- For every curve, which sample name families we care about. Typically on
an open subset of the region of an admissible Study. -/
abbrev Stencil (σ : Samples K) :=
  ∀ (p : Nat.Primes), Study (Tilt p (Cp p)) → Set (BLine (Tilt p (Cp p))) →
    ∀ A : Lab K, Set (Tilt p (Cp p) → σ.Draw p A)

namespace Stencil

/-- A syntactic uniformity criterion used to transport generators through changes. -/
def Valid (s : Script K) (d : Stencil s.samples) : Prop :=
  ∀ ⦃p S U A⦄, IsOpen U → U ⊆ S.region → ∀ x ∈ d p S U A,
    (∃ M, ∀ z, pt z ∈ U → (x z).sq ≤ M) ∧
    (∀ z, pt z ∈ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 z, ∃ r < ε, s.test .always ((x y).term s.shots) ((x z).term s.shots) r)

variable {C : Ac} [Tensor C] [Rows C]
variable (d : Stencil σ)
variable (p : Nat.Primes)
variable (S : Study (Tilt p (Cp p))) (U : Set (BLine (Tilt p (Cp p))))
variable (T : LMS C) (f : Lab K → Row C) (sample : ∀ i : σ.Name p, T (f (σ.lab i)))

inductive Gen : ∀ B, ((Tilt p (Cp p)) → T B) → Prop
  | mk {A : Lab K} (x) (hx : x ∈ d p S U A) :
    Gen (f A) (fun z => (x z).eval (X := fun a => T (f a)) sample)

/-- Stencil applied to given sample assignment. -/
def gens : Rack.Gens T (Tilt p (Cp p)) := d.Gen p S U T f sample

end Stencil

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
