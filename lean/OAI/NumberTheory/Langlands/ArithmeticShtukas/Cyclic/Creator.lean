module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Sign
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ListsOut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Tensor

/-!
# The creator tensor of cyc:blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {E : Type}

/-- Rank-one list as a word. -/
abbrev steps (n : ℕ) [NeZero n] (A : List (Letter E)) : Word n E :=
  A.map (Letter.toStep n)

variable {n : ℕ} (d : Lists n E)

/-- Standard(-dual) tensor indices at every leg. -/
abbrev Colors := d.Leg → Fin n

/-- Choose low outgoing indices and high block permutations. -/
abbrev Choices := (d.Out → Fin n) × (d.Block → Equiv.Perm (Fin n))

/-- Term of the sum defining the creator. -/
def colors (c : Choices d) : Colors d :=
  Sum.elim
    ((Sum.elim c.1 c.1) ∘ d.lowPos.symm)
    (fun i => c.2 (d.pos.symm i).1 (d.pos.symm i).2)

/-- Sign in expansion of the creator. -/
def parity (c : Choices d) : ℤˣ :=
  ∏ b, Equiv.Perm.sign (c.2 b)

/-- Squared length of the creator. -/
def mass : ℕ := Fintype.card (Choices d)

/-- Word for the two lists (low then high, or `J H`). -/
abbrev initialWord [NeZero n] : Word n E :=
  steps n (d.low ++ d.high)

/-- Product of low identity tensors and high volume tensors (`λ ⊗ c`). -/
def creator [NeZero n] (R : Type) [CommRing R] : Vec (initialWord d) R :=
  Matrix.of fun i _ =>
    ∑ c : Choices d,
      if Idxs.coords i = d.order.map (fun j => {colors d c j}) then (parity d c : ℤ) else (0 : R)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
