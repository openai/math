module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {X Y : Type*} [SMul Sym X] [SMul Sym Y]

/-- Apartness: disjoint local nominal supports. This notion makes no reference
to any "actual" support (e.g. in a sequence representing a predicate). -/
def Apart (x : X) (y : Y) : Prop :=
  ∃ s t, Local s ∧ Local t ∧ Supports s x ∧ Supports t y ∧ Disjoint s t

theorem Apart.symm {x : X} {y : Y} : Apart x y → Apart y x := by
  rintro ⟨_, _, hs, ht, hx, hy, hd⟩
  exact ⟨_, _, ht, hs, hy, hx, hd.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
