module

public import Mathlib.Computability.RE
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Encodable

/-!
# Effective analysis: definitions

Used to get the computable examples (Zd4, Im3). Here we pin down what computability
claims (`Eff`) mean.

A name is positive information, a set of naturals supplied by **enumeration**.
We fix which names present which objects (`Rep`); e.g.

* For a real the information consists of all strict rational lower and upper bounds.
  As usual, this is precision access: enumerate these bounds by dovetailing comparisons
  with certified approximations (names may have don't-care bits; keep those blank), and
  conversely get certified approximations by waiting for close bounds.
* A function is supplied by an enumeration operator (basis of input-witness /
  output-bit pairs) transforming names. We use the full function type even though
  some functions need not have names.
* Subtype: use the ambient space names, with a promise.

`Eff x` just asks for a computably enumerable name. In particular applied to a
function, this requires a uniform procedure (finite input witnesses). The encoding
conventions are mathlib's standard ones. This is qualitative computability as
in Zd4 and Im3, no complexity bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

open Encodable

/-- Scott-style information. -/
abbrev Info := ℕ → Prop

def Info.col (p : Info) (i : ℕ) : Info :=
  fun n => p (Nat.pair i n)

/-- Reading `r` as an enumeration operator.
Each output bit can be witnessed by seeing a finite list of bits of `p`. -/
def Info.app (r p : Info) : Info :=
  fun n => ∃ l : List ℕ, r (encode (l, n)) ∧ ∀ i ∈ l, p i

/-- The name relation. -/
class Rep (X : Type) where
  names : Info → X → Prop

export Rep (names)

/-- `x` has a computably enumerable name. -/
structure Eff {X : Type} [Rep X] (x : X) : Prop where
  out : ∃ p, REPred p ∧ names p x

variable {X Y : Type}

/-- Pull back a representation. -/
abbrev Rep.via [Rep Y] (f : X → Y) : Rep X :=
  ⟨fun p x => names p (f x)⟩

instance [Rep X] [Rep Y] : Rep (X → Y) :=
  ⟨fun r f => ∀ p x, names p x → names (r.app p) (f x)⟩

instance [Rep X] [Rep Y] : Rep (X × Y) :=
  ⟨fun p z => names (p.col 0) z.1 ∧ names (p.col 1) z.2⟩

instance [Rep X] {P : X → Prop} : Rep {x // P x} := Rep.via Subtype.val

/-- Sierpiński; effective predicates are semidecisions. -/
instance : Rep Prop := ⟨fun p P => p 0 ↔ P⟩

instance : Rep ℕ := ⟨fun p n => ∀ i, p i ↔ i = n⟩
instance : Rep ℚ := Rep.via encode
instance : Rep ℤ := Rep.via encode
instance : Rep Bool := Rep.via encode
instance : Rep Unit := Rep.via encode
instance {n : ℕ} : Rep (Fin n) := Rep.via Fin.val

instance {n : ℕ} : Rep (List (Fin n)) := Rep.via (fun l => encode (l.map Fin.val))

instance : Rep ℝ :=
  ⟨fun p x =>
    (∀ q : ℚ, p.col 0 (encode q) ↔ (q : ℝ) < x) ∧
    (∀ q : ℚ, p.col 1 (encode q) ↔ x < (q : ℝ))⟩

instance : Rep ℂ := Rep.via (fun z => (z.re, z.im))

instance {I J : Type} [Rep I] [Rep J] [Rep X] : Rep (Matrix I J X) :=
  inferInstanceAs (Rep (I → J → X))

/-- Universal quantification over `X` is effective on predicates (compactness). -/
class KC (X : Type) [Rep X] : Prop where
  all : Eff fun P : X → Prop => ∀ x, P x

/-- Existential quantification over `X` is effective on predicates. -/
class Overt (X : Type) [Rep X] : Prop where
  ex : Eff fun P : X → Prop => ∃ x, P x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
