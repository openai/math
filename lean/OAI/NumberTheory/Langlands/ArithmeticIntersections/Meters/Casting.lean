module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.RowCore

/-! # Meter scripts on registers of a local metric system -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]

/-- Acting data, including anchors. -/
structure Casting (S : Script K) (p : Nat.Primes)
    (T : LMS C) (F : SGFun K.groupoid (Row.core C))
    extends Acting S p (fun A => T (F.row A)) where
  anchor (A) (r : ℝ) : T (F.row A)

namespace Casting

variable {S : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
    (P : Casting S p T F)

def play : Play S p (fun A => T (F.row A)) where
  anchor := P.anchor
  sample := P.sample
  shot := P.shot
  push e := T.act (F.iso e)
  tens x y := T.act (F.mulIso _ _) (T.mul x y)

abbrev eval := @Play.eval _ _ _ _ P.play

abbrev Correct := P.play.Correct (fun _ => dist)
abbrev GoodAt := P.play.GoodAt (fun _ => dist)

variable {D : Ac.{0}} [Tensor D] [Rows D] {U : LMS D} {G : SGFun K.groupoid (Row.core D)}

def map (f : ∀ ⦃A⦄, T (F.row A) → U (G.row A)) : Casting S p U G where
  toActing := P.toActing.map f
  anchor A r := f (P.anchor A r)

@[ext]
theorem ext (P Q : Casting S p T F) (ha : ∀ A r, P.anchor A r = Q.anchor A r)
    (hs : ∀ i, P.sample i = Q.sample i) (ht : ∀ i t, P.shot i t = Q.shot i t) :
    P = Q := by
  rcases P with ⟨⟨_,_⟩,_⟩
  rcases Q with ⟨⟨_,_⟩,_⟩
  congr 2
  · exact funext hs
  · exact funext fun _ => funext (ht _)
  · exact funext fun _ => funext (ha _)

end Casting
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
