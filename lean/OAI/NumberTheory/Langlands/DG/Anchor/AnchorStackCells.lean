module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorCells
public import OAI.NumberTheory.Langlands.DG.AnchorStack

/-! Layering operations and cells. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Anchor

open Shape

namespace Stack

variable {A B C : DGCat.{0}} {I J K P Q R : Shape}
  {a : Anchor B I A} {b : Anchor C J B} {c : Anchor C K A} {σ : Spl J I K}
  (w : Stack a b c σ)
  {s : (P ⋄ₖ J).Hom Q} {t : (Q ⋄ₖ I).Hom R}

include w

theorem lift_reads {Z : Diag P C} {Y : Diag Q B} {X : Diag R A}
    (f : a.Reads t Y X) (g : c.Reads (stackK σ s t) Z X) :
    b.Reads s Z Y := by
  rw [g.unique (w.reads (b.reads_extend s Y) f)]
  exact b.reads_extend ..

theorem lift_threads {z : Cord (P ⤇ C)} {y : Cord (Q ⤇ B)} {x : Cord (R ⤇ A)}
    (f : a.Threads t y x) (g : c.Threads (stackK σ s t) z x) :
    b.Threads s z y := by
  rw [g.unique (w.threads (b.threads_weave s y) f)]
  exact b.threads_weave ..

end Stack

variable {A B C D A' B' C' D' X Y Z W : DGCat.{0}}
  {I J K L N I' J' K' L' N' I'' J'' K'' L'' N'' : Shape}
  {a : Anchor A' I' A} {a' : Anchor X I'' A'} {x : Anchor X I A}
  {b : Anchor B' J' B} {b' : Anchor Y J'' B'} {y : Anchor Y J B}
  {c : Anchor C' K' C} {c' : Anchor Z K'' C'} {z : Anchor Z K C}
  {d : Anchor D' N' D} {d' : Anchor W N'' D'} {w : Anchor W N D}
  {i : Spl I'' I' I} {j : Spl J'' J' J} {k : Spl K'' K' K} {l : Spl L'' L' L} {n : Spl N'' N' N}

theorem Binary.lift_stack {σ : Spl I J K} {σ' : Spl I' J' K'} {σ'' : Spl I'' J'' K''}
    {p : Bia A B C} {q : Bia A' B' C'} {r : Bia X Y Z}
    (g : Binary x y z σ p r) (f : Binary a b c σ' p q)
    (s : Stack a a' x i) (t : Stack b b' y j) (u : Stack c c' z k)
    (h : Splines σ (σ'' ⊠ₖ σ') i j k) :
    Binary a' b' c' σ'' q r := by
  apply u.lift_reads f.reads
  rw [stack_join h, ← s.eval_eq, ← t.eval_eq]
  exact g

theorem LiftThree.lift_stack
    {σ : Spl I J L} {σ' : Spl I' J' L'} {σ'' : Spl I'' J'' L''}
    {τ : Spl L K N} {τ' : Spl L' K' N'} {τ'' : Spl L'' K'' N''}
    {p : Cell3 A B C D} {q : Cell3 A' B' C' D'} {r : Cell3 X Y Z W}
    (g : LiftThree x y z w σ τ p r) (f : LiftThree a b c d σ' τ' p q)
    (s : Stack a a' x i) (t : Stack b b' y j) (u : Stack c c' z k)
    (v : Stack d d' w n)
    (hσ : Splines σ (σ'' ⊠ₖ σ') i j l) (hτ : Splines τ (τ'' ⊠ₖ τ') l k n) :
    LiftThree a' b' c' d' σ'' τ'' q r := by
  apply v.lift_threads f.threads
  rw [stack_join hτ, stack_join hσ, ← s.eval_eq, ← t.eval_eq, ← u.eval_eq]
  exact g

end OAI.NumberTheory.Langlands.DG.Anchor
