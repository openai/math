module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.EmporiumSale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Market

/-! A small supply interface enabling sales. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications PIT Supply Cart

variable {I J : Type} {M : Machine I} {N : Machine J}
  {D : Hedge M} {A : Hedge N}

structure Supplied (D : Hedge M) : Prop where
  leading : ∃ l, Leading D.st.U D.st.K D.st.F l
  role : HasRole D.st.U D.roles

/-- The unbounded-drawer use case. -/
theorem Sells.invoice {π B p} (s : Sells D A π B p)
    (h : Supplied D) {x y} (f : (sparse D).graph.edge x y) :
    ∃ c : Invoice π A f, c.Good B ∧ c.Pivots p := by
  obtain ⟨_,l⟩ := h.leading
  obtain ⟨_,_,r⟩ := exists_reserve l h.role x.property y.property
  obtain ⟨c,g,_,v⟩ := s.sell f r
  exact ⟨c,g,v⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
