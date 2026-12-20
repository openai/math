module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Test

/-!
# Algebra of bare Q

Further concrete pairing rules available for any tested printer.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp OAI.NumberTheory.HeckeWeil.G
open scoped ENNReal

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ}

class Printer.Sane (F : Printer S D) : Prop where
  Q_prod {A B J} (hJ : 0 < J) {x y a b}
      (h : (F.bare A).Q x y J ≠ ∞) (k : (F.bare B).Q a b J ≠ ∞) :
    (F.bare (A.prod B)).Q (F.prod x a) (F.prod y b) J =
      (F.bare A).Q x y J * (F.bare B).Q a b J
  Q_perm {A B : Rows I} {J} (hJ : 0 < J) (g : A.Gate B) (x y) :
    (F.bare B).Q (F.perm g x) (F.perm g y) J = (F.bare A).Q x y J
  Q_stk (P : Slots) {A J} (hJ : 0 < J) (x y : P → F.X A) :
    (F.bare (copies P A)).Q (F.stk P x) (F.stk P y) J =
      (∑ i, (F.bare A).Q (x i) (y i) J) / Fintype.card P
  Q_mix (P : Slots) {A J} (hJ : 0 < J) (g h : P.GLQ)
      (tr : ∀ i j, entry P h i j = entry P g.symm j i) (x y) :
    (F.bare (copies P A)).Q (F.mix P h x) (F.mix P g y) J =
      (F.bare (copies P A)).Q x y J

class SaneGoal : Prop where
  sane {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {s : Spec S} {F : Printer S D} {r : Ribbon s D}
      [F.Ink] (t : F.Tested r) : F.Sane

end OAI.NumberTheory.BSD.RADCOM.Print
