module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Retake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Written

/-!
A page retaken at another donor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith] {t} (o : Offering t)
variable (d : Donor t.W.T.K) (hd : d.p ∉ o.r.S) (split : t.g.SplitAt d)

abbrev here : Offering t :=
  { o with r := retake o.r d hd split }

abbrev replay (b : Program o.r (estate o)) (h : Retakes b) :
    Program (here o d hd split).r (estate (here o d hd split)) :=
  ⟨b.j,b.i,b.board,b.move,b.salary,h d hd split⟩

theorem replay_page (b : Program o.r (estate o)) (h : Retakes b)
    (a) (g : b.original.Good) (w : Written o b a) :
    let q := here o d hd split
    let c := replay o d hd split b h
    c.original.Good ∧ Written q c a ∧ c.played a = b.played a :=
  ⟨g,w,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
