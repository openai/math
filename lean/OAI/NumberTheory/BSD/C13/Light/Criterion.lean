module

public import OAI.NumberTheory.BSD.C13.Light.Blind
public import OAI.NumberTheory.BSD.C13.Light.Sep
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth

/-!
# Testing on marker diagonals

In a module with blind rank, test these properties on bare marker
diagonals over a tail:

* inclusion of compatible cuts;
* rationality of compatible cuts;
* goodness over a tail, via separate affinity of rank.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR

class SplitRank : Prop where
  good_of_sepTwo {E : Geo} {J : Scope} {C : Stage} [C.Strict] {S : Split J}
      (F : LexMod (widthChart E J) C) (h : F.Blind S) {b : Axis → ℚ}
      (ha : S.SepTwo b (fun a => (F.eval (S.diag a)).vol)) :
      ∀ ⦃x⦄, S.inTail (S.diag b) x → F.Good x
  le_of_diag {E : Geo} {J : Scope} {C : Stage} [C.Strict] {S : Split J}
      {F : LexMod (widthChart E J) C} {X Y : F.Cut}
      (h : F.Blind S) (b : Axis → ℚ)
      (ha : ∀ ⦃a⦄, S.Positive (a-b) → X.eval (S.diag a) ≤ Y.eval (S.diag a)) :
      X ≤ Y
  rational_of_diag {E : Geo} {J : Scope} {A : AC} {S : Split J}
      (F : BLex (widthChart E J) A) {X : F.gen.Cut}
      (h : F.gen.Blind S) (b : Axis → ℚ)
      (ha : ∀ ⦃a⦄, S.Positive (a-b) →
        (F.obj (.ofTag (S.diag a))).Good (X.eval (S.diag a))) :
      F.Rational X

namespace BLex
export SplitRank (rational_of_diag)
end BLex

namespace LexMod

export SplitRank (good_of_sepTwo)

variable [LexLength] {E : Geo} {J : Scope} {C : Stage} {S : Split J}
variable (F : LexMod (widthChart E J) C) {b : Axis → ℚ}

lemma sepTwo_vol (ha : ∀ ⦃x⦄, S.inTail (S.diag b) x → F.Good x) :
    S.SepTwo b (fun a => (F.eval (S.diag a)).vol) :=
  S.sepTwo_of_diagAffine (fun _ hp => (ha (S.inTail_of_positive hp)).diagAffine)

lemma sepTwo_vol_iff [SplitRank] [C.Strict] (h : F.Blind S) :
    S.SepTwo b (fun a => (F.eval (S.diag a)).vol) ↔
      ∀ ⦃x⦄, S.inTail (S.diag b) x → F.Good x :=
  ⟨F.good_of_sepTwo h, F.sepTwo_vol⟩

namespace Cut

export SplitRank (le_of_diag)
variable {F}

lemma sepTwo_len (X : F.Cut) (ha : ∀ ⦃x⦄, S.inTail (S.diag b) x → X.Good x) :
    S.SepTwo b (fun a => len (X.eval (S.diag a))) := by
  simpa only [sub_eval_vol] using X.sub.sepTwo_vol ha

lemma sepTwo_len_iff [SplitRank] [C.Strict] (X : F.Cut) (h : F.Blind S) :
    S.SepTwo b (fun a => len (X.eval (S.diag a))) ↔
      ∀ ⦃x⦄, S.inTail (S.diag b) x → X.Good x := by
  simpa only [sub_eval_vol] using (X.sub.sepTwo_vol_iff (X.blind_sub h) (b := b))

end Cut
end LexMod
end OAI.NumberTheory.BSD
