module

public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.Jensen.Tests
public import OAI.NumberTheory.Langlands.Jensen.TameDefs

/-!
# Boundary comparisons from joint tests

Standalone; for Paper 1 `mixed:join` boundary aside and `mixed:samples`.
No assumption of interior linkage. Arbitrary vertices and probability
weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Rack Jensen BLine Filter Set Topology

/-- Pieces, with classical parameters on the collars.
Values outside the active part ignored. -/
abbrev Edge.Parts (K V : Type) := Option (V × K)

structure Edge (K V : Type) [NontriviallyNormedField K] [Fintype V] where
  x : V → BLine K
  U : V → Set (BLine K)
  mem (v) : x v ∈ U v
  isOpen (v) : IsOpen (U v)
  weight : V → ℝ
  nonneg (v) : 0 ≤ weight v
  sum : ∑ v, weight v = 1

namespace Edge

variable {K V : Type}

abbrev read (v : V) (z : K) : Parts K V := some (v, z)

variable [NontriviallyNormedField K] [Fintype V] (E : Edge K V)

variable [IsUltrametricDist K]

def active : Set (Parts K V) := {i | i.isNone ∨ ∃ v z, pt z ∈ E.U v ∧ i = read v z}

def mean (f : Parts K V → ℝ) :=
  ∑ v, E.weight v * extend (f ∘ read v) (E.x v)

def Comp (f : Parts K V → ℝ) := f none ≤ E.mean f

structure Prescribe (f : Parts K V → ℝ) : Prop where
  harm (v) : HarmOn (E.U v) (f ∘ read v)
  center : f none = E.mean f

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
variable (g : Gens S (Parts K V))

def pull {Ω : Type} (r : Ω → Parts K V) : Gens S Ω :=
  fun A => (fun y => y ∘ r) '' g A

/-- Local tests on the collars, rank tests even on center and collars. -/
structure Ready : Prop where
  collar (v) : On S (E.U v) (pull g (read v))
  rank {A x} : x ∈ g A → E.Prescribe (fun z => rk (x z))

/-- Joint tests on center and collars, strong version. -/
structure Strong (i : Side) : Prop extends E.Ready g where
  test {A} {x : Parts K V → S A} (hx : Expr S E.Prescribe g x) (y : S A) :
    E.Comp (fun z => i.gap (x z) y)

/-- Primitive version as in `mixed:samples`.
TameOn also allows the exponential tails of `calculus:jensen`. -/
structure Primitive (i : Side) : Prop extends E.Ready g where
  tame {A x} : x ∈ g A → ∀ v, TameOn (E.U v) (x ∘ read v)
  test {A} {x : Parts K V → S A} (hx : Jensen.Word S g x) {f} (hf : E.Prescribe f)
    {y} (hy : Anchor E.active i x y) :
    E.Comp (fun z => i.gap (shift (x z) (f z)) y)

end Edge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
