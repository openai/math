module

public import OAI.NumberTheory.Langlands.Mooring

/-! # Adjoining marker wires to a bank -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet

variable {R : Arith}

/-- Assignment of carriers to the non-marker wires on width labels. -/
structure Carriers (R : Arith) where
  packet : ℕ → R.Bundle
  neutral (n) : (packet n).Neutral
  rank (n) : (packet n).rank = 1

namespace Carriers

variable (c : Carriers R) (g : Regs finiteKit.groupoid R)

@[instance_reducible]
def bank : Wires R where
  bundle := Sum.elim c.packet fun x => g.bundle (Mark.lab (.inr x))
  neutral
    | .inl n => c.neutral n
    | .inr _ => g.neutral_bundle _
  pos
    | .inl n => zero_lt_one.trans_eq (c.rank n).symm
    | .inr _ => zero_lt_one.trans_eq (g.rank_bundle _).symm

theorem rank_bank (t) : ((c.bank g).bundle t).rank = 1 := by
  cases t
  · exact c.rank _
  · exact g.rank_bundle _

def mooring : Mooring g (c.bank g) where
  iso
    | .inl _, ht => False.elim (by obtain ⟨_,h⟩ := ht; cases h)
    | .inr _, _ => .refl _

end Carriers

end OAI.NumberTheory.Langlands.BlochKato
