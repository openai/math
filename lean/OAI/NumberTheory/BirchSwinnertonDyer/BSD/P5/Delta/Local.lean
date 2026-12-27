module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Junction

/-!
# Local comparison, final application

This is for any setting; not only a geometric primary. The
witness is actual (`Trial.slot` from **any** arithmetic trial on
the actual seating with additive faithful test functor;
and this seating is tested). See Junction.lean for this
stronger statement.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits P4 Invariant Joint P3.Germ P3

theorem local_slot (s : Setting) : ∃ u : Slot s, u.Sounds ∧ u.Moves := by
  exact junction s

theorem local_vanish {B : Basin} (d : Datum B) (S : Finset Nat.Primes) hs p hp (i : Precision.Index) (D : Disk)
    (U : Entries S) (n : ℤ) (hne : n ≠ 2) :
    IsZero (diskObj i D ((localPair d S hs p hp).obj U) n) :=
  let ⟨_,h,_⟩ := local_slot ⟨B,S,hs,p,hp,U.obj,U.property,B.spare,B.spare_live,B.spare_fresh⟩
  let ⟨r,_⟩ := h d i D
  r.vanish n hne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
