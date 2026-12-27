module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GuardFlow

/-!
# Transporting ordinary slot bounds from the refined scalar frame

`transfer_killed`: a sufficient condition for lifting *arbitrary* guards from a given
ordinary quotient slot. The proof uses regularity and a criterion on each axis
(unary guard, or window pin regular). Examples:

* each window pin a nonzerodivisor on the scalar slot (e.g., a tree).
* unary guards on at least as many axes as there are cuts; use `transfer_killed_full`.
  E.g., a compact edge ij with an ordinary pin at i and known guard pin at j.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

variable {ps : List (Cut (SBase p I))} {g : Cut (SBase p I)}

theorem transfer_regular (x : Wrd I) (h : QSlot.Regular S.mat ps) :
    QSlot.Regular (S.X x) (ps.map STw.plainCut) := by
  exact S.full_regular x h

theorem transfer_reg (x : Wrd I) (h : QSlot.Regular S.mat ps)
    (hg : QSlot.Reg (QSlot S.mat ps) g) :
    QSlot.Reg (S.slot x (ps.map STw.plainCut)) (STw.plainCut g) := by
  exact S.full_reg x h hg

theorem transfer_killed
    (h : QSlot.Regular S.mat ps)
    (hb : ∀ i, QSlot.Reg (QSlot S.mat ps) (S.unet.c i) ∨
      ∃ r, QSlot.Killed (QSlot S.mat ps) (unaryCut i r))
    (hg : QSlot.Killed (QSlot S.mat ps) g) :
    S.Killed (ps.map STw.plainCut) (STw.plainCut g) := by
  exact (S.transfers_window h hb).full hg

theorem transfer_killed_full
    (h : QSlot.Regular S.mat ps)
    (A : Set I) (ha : ps.length ≤ A.ncard)
    (hb : ∀ i ∈ A, ∃ r, QSlot.Killed (QSlot S.mat ps) (unaryCut i r))
    (hg : QSlot.Killed (QSlot S.mat ps) g) :
    S.Killed (ps.map STw.plainCut) (STw.plainCut g) := by
  exact (S.transfers_full h A ha hb).full hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
