module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut

/-!
# Clip crop and paid sampling arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

variable (s : Sleigh U M p D ι)

abbrev cut : Cut s.flat.full.grove :=
  ⟨s.clip.Clip, s.clip.erase.obj⟩

abbrev crop := s.cut.bill s.flat.full

variable (L : Lab ι)

abbrev bow := s.crop.scene L

def float : (center (s.bow L)).C ⟶ (s.family L).book.C :=
  (s.family L).echo _ (gens (s.bow L)) (s.fill L)

/-- Sample *from* the clip crop. No density required. -/
abbrev Afloat := (s.family L).Echoes (center (s.bow L)) (gens (s.bow L)) (s.fill L) (s.float L)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
