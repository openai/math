module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzCore

/-!

# Waltz at a fixed pair of beads

Both limbs are unary; the window has just one index, with a constant basic budget.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log WX

structure Ballroom (C : Context) where
  a : Bead C
  b : Bead C
  hd : Disjoint a.support b.support

namespace Ballroom
variable {C : Context} (r : Ballroom C)

abbrev hall : ((hub C).spot r.a.x).Along where
  loc _ := r.b.x
  disjoint _ := r.hd

abbrev wx := r.hall.both

theorem bounded : r.wx.b.Bounded := by
  let : Finite r.wx.α := inferInstanceAs (Finite Unit)
  exact r.wx.b.bounded_finite

abbrev waltz (n m : ℕ) : r.wx.Waltz where
  a := ⟨r.bounded.light,r.hall.left,(),r.a.toSpec,n⟩
  b := ⟨r.bounded.light,r.hall.right,(),r.b.toSpec,m⟩
  apart := r.hall.apart
  disj := by
    let : Nonempty r.hall.both.α := ⟨()⟩
    exact r.hall.apart.disjoint

abbrev w := r.waltz 1 1

example : r.w.a.bead () = r.a := rfl
example : r.w.b.bead () = r.b := rfl

end Ballroom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
