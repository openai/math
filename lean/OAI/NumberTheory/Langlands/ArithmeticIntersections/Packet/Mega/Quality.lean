module

public import OAI.NumberTheory.Langlands.MegaLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place

/-! # Mega with good arithmetic properties -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

variable {R : Arith} {W : Wires R}

/-- Arithmetic quality. The source-good ⇒ target-good assertion just
ensures *some* specialization is available; actual compatibility needed
downstream on old cuts follows from source density there. -/
structure Quality (M : Mega W) : Prop extends M.Valid where
  ambient : M.S.Ambient
  strong : M.m.Strong
  possible (v : R.Place) : (∃ s : Arith.Specialization v, s.Good) →
    ∃ s : Arith.Specialization (M.m.place v), s.Good

attribute [class] Quality

instance (M : Mega W) [h : M.Quality] : M.S.Ambient :=
  h.ambient


theorem quality (M : Mega W) [h : M.Quality] : M.Quality := h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
