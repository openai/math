module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Both
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

/-!
# Triple coherence from empty-face coherence

To check associativity, apply faithfulness in each of the three variables.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ}

private theorem freeze' {D E : GridDom} {X Y : Grid T C} {f : Face → HMat ℕ → C.Arr}
    (m : X.Hom E Y f) {G B} (r : D.Freeze G B E) :
    (X.freeze G B).Hom D (Y.freeze G B) (fun F A => f (F ∪ G) (A + B)) := by
  convert m.freeze r using 1
  funext F A
  rw [Finset.union_comm, add_comm]

variable [C.Tensor] [C.Linear KB] [C.Rectangle] [C.Reg]
   [C.Biexact] [C.Compatible KB] [T.BasicLaws] [WallFreezeTheory]
  {t u i j o : Finset ℕ}
  {X Y Z U V W : Grid T C} {l r L R : Binary C}

public theorem triple
    (x : Clean k s X) (y : Clean k t Y) (z : Clean k u Z)
    (ui : Clean k i U) (vj : Clean k j V) (w : Clean k o W)
    (pl : Parts s t i) (pr : Parts t u j) (pL : Parts i u o) (pR : Parts s j o)
    (hl : Both (gd k s) (gd k t) X Y U l)
    (hr : Both (gd k t) (gd k u) Y Z V r)
    (hL : Both (gd k i) (gd k u) U Z W L)
    (hR : Both (gd k s) (gd k j) X V W R)
    (base : ∀ A B D, k.Valid s true A → k.Valid t true B → k.Valid u true D →
      L ∅ ∅ (A + B) D ⊚ l ∅ ∅ A B * (Z.X ∅ D).id =
        R ∅ ∅ A (B + D) ⊚ (X.X ∅ A).id * r ∅ ∅ B D)
    {F G H A B D}
    (f : (wd k s).IsFace F) (a : k.Valid s true A)
    (g : (wd k t).IsFace G) (b : k.Valid t true B)
    (h : (wd k u).IsFace H) (d : k.Valid u true D) :
    L (F ∪ G) H (A + B) D ⊚ l F G A B * (Z.X H D).id =
      R F (G ∪ H) A (B + D) ⊚ (X.X F A).id * r G H B D := by
  -- Vary first argument.
  have gh := (pr.plug g b).node h
  have bd := (pr.plug g b).valid d
  have xid (Q : C.Ob) : Q.id :ₒ Q ⟶ Q := by wt
  have left := (freeze' (hL.first h d).toHom (pl.symm.plug g b)).comp
    ((hl.first g b).toHom.tensorRight closed (x.tensorRight _).typed
      (ui.plug pl.symm g b).typed (xid _))
  rw [Grid.tensorRight_tensorRight, Grid.freeze_comm, Grid.freeze_freeze] at left
  have right := (hR.first gh bd).toHom.comp
    ((Grid.Hom.id x.typed).tensorRight closed x.typed x.typed (hr.on g b h d))
  refine (x.tensorRight _).faithful (w.plug pR.symm gh bd) left right ?_ f a
  clear left right gh bd
  intro A₀ a₀
  -- Vary second argument.
  have left := ((hL.first h d).toHom.freeze (pl.plug empty a₀)).comp
    ((hl.second empty a₀).toHom.tensorRight closed (y.tensorLeft _).typed
      (ui.plug pl empty a₀).typed (xid _))
  have right := (freeze' (hR.second empty a₀).toHom (pr.symm.plug h d)).comp
    ((hr.first h d).toHom.tensorLeft closed (y.tensorRight _).typed
      (vj.plug pr.symm h d).typed (xid _))
  rw [← Grid.tensorLeft_tensorRight, Grid.freeze_comm] at right
  refine ((y.tensorLeft _).tensorRight _).faithful
    ((w.plug pL.symm h d).plug pl empty a₀) left right ?_ g b
  clear left right
  intro B₀ b₀
  -- Vary third argument.
  have pair := (pl.plug empty a₀).node empty
  have ab := (pl.plug empty a₀).valid b₀
  have left := (hL.second pair ab).toHom.comp
    ((Grid.Hom.id z.typed).tensorLeft closed z.typed z.typed (hl.on empty a₀ empty b₀))
  have right := ((hR.second empty a₀).toHom.freeze (pr.plug empty b₀)).comp
    ((hr.second empty b₀).toHom.tensorLeft closed (z.tensorLeft _).typed
      (vj.plug pr empty b₀).typed (xid _))
  rw [Grid.tensorLeft_tensorLeft, Grid.freeze_freeze] at right
  refine (z.tensorLeft _).faithful (w.plug pL pair ab) left right ?_ h d
  intro D₀ d₀
  rw [Finset.union_empty]
  exact base _ _ _ a₀ b₀ d₀

end OAI.NumberTheory.BSD.RADCOM.C05.Generation
