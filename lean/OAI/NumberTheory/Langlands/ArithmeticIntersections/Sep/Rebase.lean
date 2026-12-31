module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Decor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Anchor
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Rebasing on a common subsystem

For an embedding `e : S.Embedding T`, `rebase e` on `(decor S).C` is `T`
with origins at images of references. Points deflate via `Rebase.view e`
and inflate via `Rebase.seat e`. Both maps are identity functions (at full
transparency), with different origins and rank valuations adjusted by the
basepoint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
set_option autoImplicit false
variable {R : Ac.{0}} [Tensor R] [Rows R] (S : LMS R)

variable {S} {T : LMS R} [DecorKit] (e : S.Embedding T)

open Decor

def anchor : Anchor ((decor S).pull T) where
  mark A := e (mark A)
  unit := e.map_zero 1
  mul A B := e.map_mul (mark A) (mark B)
  sum {A B} h := e.map_sum ((decor S).same h) (mark A) (mark B)
  act {A B} i := by
    change e (mark B) = T.act ((decor S).dropIso i) (e (mark A))
    rw [← mark_iso i, e.map_act]

def rebase : LMS (decor S).C := (anchor e).system

namespace Rebase

variable {A : Row (decor S).C}

def view (x : rebase e A) : T ((decor S).drop A) := x

def seat (x : T ((decor S).drop A)) : rebase e A := x

@[simp] theorem view_seat (x : T ((decor S).drop A)) : view e (seat e x) = x := rfl
@[simp] theorem seat_view (x : rebase e A) : seat e (view e x) = x := rfl

theorem view_injective : Function.Injective (fun x : rebase e A => view e x) :=
  fun _ _ h => h

@[simp] theorem view_zero : view e (0 : rebase e A) = e (mark A) := rfl

@[simp] theorem seat_mark : seat e (e (mark A)) = 0 := rfl

theorem rk_eq (x : rebase e A) :
    rk x = rk (view e x) - rk (e (mark A)) := rfl

theorem rk_seat (x : T ((decor S).drop A)) :
    rk (seat e x) = rk x - rk (e (mark A)) := rfl

theorem gap_eq (x y : rebase e A) :
    gap x y = gap (view e x) (view e y) :=
  Anchor.at_gap (o := (anchor e).mark A) x y

theorem gap_seat (x y : T ((decor S).drop A)) :
    gap (seat e x) (seat e y) = gap x y :=
  gap_eq e (seat e x) (seat e y)

end Rebase
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
