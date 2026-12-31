module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorBinary
public import OAI.NumberTheory.Langlands.DG.CellAssoc

/-! Extension of binary and ternary cells. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Anchor

open Shape

variable {I J K L M N I' J' K' L' N' : Shape}
    {A B C D E F X Y Z U V W X' Y' Z' W' : DGCat.{0}}
    (a : Anchor X I A) (b : Anchor Y J B) (c : Anchor Z K C)
    (d : Anchor U L D) (e : Anchor V M E) (f : Anchor W N F)

section

variable (σ : Spl I J K)

/-- `H` is the extension of the binary cell `h`. -/
def LiftTwo (h : Cell2 A B C) (H : Cell2 X Y Z) : Prop :=
  c.Threads (a.eval ⋈[σ] b.eval) H h

def liftTwo (h : Cell2 A B C) : Cell2 X Y Z :=
  c.weave (a.eval ⋈[σ] b.eval) h

theorem is_liftTwo (h : Cell2 A B C) :
    LiftTwo a b c σ h (liftTwo a b c σ h) :=
  threads_weave ..

theorem liftTwo_one (h : Cell2 A B C) :
    LiftTwo (one A) (one B) (one C) diagOne h h :=
  threads_one ((simple_one A).join (simple_one B)) _

namespace LiftTwo

variable {a b c σ} {a' : Anchor X' I' A} {b' : Anchor Y' J' B}
    {c' : Anchor Z' K' C} {σ' : Spl I' J' K'}
    {h : Cell2 A B C} {H : Cell2 X Y Z} {H' : Cell2 X' Y' Z'}
    (p : LiftTwo a b c σ h H)

include p

theorem threads : c.Threads (a.eval ⋈[σ] b.eval) H h := p

theorem res {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}
    (q : LiftTwo a' b' c' σ' h H') (w : Splines σ σ' i j k)
    (x : X'.Obj) (y : Y'.Obj) :
    (c.res c' k).wire (H'.point x y) =
    H.point ((a.res a' i).obj x) ((b.res b' j).obj y) :=
  (p.threads.compare q.threads _ _ ((cross_res ..).join (cross_res ..) w) (x,y)).symm

theorem braid {τ : Spl J I K} (k : Cocomm σ τ)
    {m : Bia A B C} {n : Bia B A C} {r : Bia X Y Z} {s : Bia Y X Z}
    (u : Binary a b c σ m r) (v : Binary b a c τ n s)
    (g : BrCell m n h) :
    BrCell r s H :=
  p.threads.links u.reads (v.reads.act _ _ (k.join a.eval b.eval).symm) g.valid

end LiftTwo

section

variable {a b c σ} {d' : Anchor U J D} {e' : Anchor V K E}
    {π : Enh B D} {ρ : Enh E C} {m : Bia A B E} {n : Bia A D C}
    {r : Enh Y U} {s : Enh V Z} {g : Bia X Y V} {h : Bia X U Z}

/-- Extend a projection cell. -/
def projectTwo
    (p : Projection π ρ m n)
    (i : Unary b d' π r) (j : Unary e' c ρ s)
    (u : Binary a b e' σ m g) (v : Binary a d' c σ n h) :
    Projection r s g h where
  cell := liftTwo a b c σ p.cell
  valid :=
    (is_liftTwo ..).threads.links (j.apply u.reads) (v.apply a.reads_eta i.reads) p.valid

theorem liftTwo_projectTwo
    (p : Projection π ρ m n)
    (i : Unary b d' π r) (j : Unary e' c ρ s)
    (u : Binary a b e' σ m g) (v : Binary a d' c σ n h) :
    LiftTwo a b c σ p.cell (projectTwo p i j u v).cell :=
  is_liftTwo ..

end
end

variable (σ : Spl I J L) (τ : Spl L K N)

/-- `H` is the extension of the ternary cell `h`. -/
def LiftThree (h : Cell3 A B C F) (H : Cell3 X Y Z W) : Prop :=
  f.Threads ((a.eval ⋈[σ] b.eval) ⋈[τ] c.eval) H h

def liftThree (h : Cell3 A B C F) : Cell3 X Y Z W :=
  f.weave ((a.eval ⋈[σ] b.eval) ⋈[τ] c.eval) h

theorem is_liftThree (h : Cell3 A B C F) :
    LiftThree a b c f σ τ h (liftThree a b c f σ τ h) :=
  threads_weave ..

theorem liftThree_one (h : Cell3 A B C F) :
    LiftThree (one A) (one B) (one C) (one F) diagOne diagOne h h :=
  threads_one (((simple_one A).join (simple_one B)).join (simple_one C)) _

namespace LiftThree

variable {a b c d e f σ τ} {a' : Anchor X' I' A} {b' : Anchor Y' J' B}
    {c' : Anchor Z' K' C} {f' : Anchor W' N' F}
    {σ' : Spl I' J' L'} {τ' : Spl L' K' N'}
    {h : Cell3 A B C F} {H : Cell3 X Y Z W} {H' : Cell3 X' Y' Z' W'}
    (p : LiftThree a b c f σ τ h H)

include p

theorem threads : f.Threads ((a.eval ⋈[σ] b.eval) ⋈[τ] c.eval) H h := p

theorem res {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'} {l : L.Hom L'} {n : N.Hom N'}
    (q : LiftThree a' b' c' f' σ' τ' h H')
    (w : Splines σ σ' i j l) (v : Splines τ τ' l k n)
    (x : X'.Obj) (y : Y'.Obj) (z : Z'.Obj) :
    (f.res f' n).wire (H'.point x y z) =
    H.point ((a.res a' i).obj x) ((b.res b' j).obj y) ((c.res c' k).obj z) :=
  (p.threads.compare q.threads _ _
    (((cross_res ..).join (cross_res ..) w).join (cross_res ..) v) ((x,y),z)).symm

theorem assoc {υ : Spl J K M} {ϕ : Spl I M N} (k : Coassoc σ τ υ ϕ)
    {m : Bia A B D} {n : Bia D C F} {i : Bia B C E} {j : Bia A E F}
    {r : Bia X Y U} {s : Bia U Z W} {t : Bia Y Z V} {u : Bia X V W}
    (g : Binary a b d σ m r) (l : Binary d c f τ n s)
    (v : Binary b c e υ i t) (w : Binary a e f ϕ j u)
    (q : AssCell m n i j h) :
    AssCell r s t u H :=
  p.threads.links (l.apply g.reads c.reads_eta)
    ((w.apply a.reads_eta v.reads).act _ _ (k.join a.eval b.eval c.eval).symm) q.valid

end LiftThree
end OAI.NumberTheory.Langlands.DG.Anchor
