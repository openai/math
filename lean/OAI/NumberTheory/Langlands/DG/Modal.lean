module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorCells

/-!
# Projection of associativity

To a pair of actions and a compatibility with projection to downstairs,
and to a putative associativity isomorphism downstairs, is associated
a lifting problem on each triple of arguments. We ask for this problem
to connect (solve) universally, meaning even after extending to diagrams.

The lifting problem is functorial for restriction of shapes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Modal

open Anchor
open Shape (Spl Splines Coassoc diagOne)

/-- Active coefficient: category upstairs with projection to downstairs. -/
structure Beam where
  up : DGCat.{0}
  dn : DGCat.{0}
  proj : Enh up dn

/-- Binary actions compatible with projection. -/
structure Role (A : DGCat.{0}) (C F : Beam) where
  up : Bia A C.up F.up
  dn : Bia A C.dn F.dn
  see : Projection C.proj F.proj up dn

/-- The data on the fringe of an associativity diagram,
plus a candidate associativity cell downstairs. -/
structure Stage (A B : DGCat.{0}) (C : Beam) (D : DGCat.{0}) (E F : Beam) where
  p : Bia A B D
  q : Role D C F
  r : Role B C E
  s : Role A E F
  assoc : Cell3 A B C.dn F.dn

variable {A B D : DGCat.{0}} {C E F : Beam} (S : Stage A B C D E F)

namespace Stage

def Valid : Prop := AssCell S.p S.q.dn S.r.dn S.s.dn S.assoc

def problem (x : A.Obj) (y : B.Obj) (z : C.up.Obj) : LiftPair F.up F.dn :=
  S.q.see.problemAt S.r.see S.s.see x y z (S.p.obj x y)
    (S.assoc.point x y (C.proj.ob z))

theorem ready (g : S.Valid) (x y z) : (S.problem x y z).Ready F.proj :=
  S.q.see.problemAt_ready _ _ (AssCell.link g ..)

def Solved (x : A.Obj) (y : B.Obj) (z : C.up.Obj) : Prop := (S.problem x y z).Connects F.proj

end Stage

/-- Extension of a beam. -/
structure LiftBeam (Z : Beam) (K : Shape) (C : Beam) where
  up : Anchor Z.up K C.up
  dn : Anchor Z.dn K C.dn
  extendsProj : Unary up dn C.proj Z.proj

namespace LiftBeam

@[instance_reducible]
def trivial (C : Beam) : LiftBeam C Shape.one C :=
  ⟨one _, one _, unary_one _⟩

end LiftBeam

variable {I J K L M N : Shape} {X Y U : DGCat.{0}} {Z V W : Beam}
    (a : Anchor X I A) (b : Anchor Y J B) (c : LiftBeam Z K C)
    (d : Anchor U L D) (e : LiftBeam V M E) (f : LiftBeam W N F)
    (σ : Spl I J L) (τ : Spl L K N) (υ : Spl J K M) (ϕ : Spl I M N)

structure LiftRole (d : Anchor U L D) (c : LiftBeam Z K C) (f : LiftBeam W N F)
    (τ : Spl L K N) (s : Role D C F) (t : Role U Z W) : Prop where
  up : Binary d c.up f.up τ s.up t.up
  dn : Binary d c.dn f.dn τ s.dn t.dn
  see : LiftTwo d c.up f.dn τ s.see.cell t.see.cell

theorem liftRole_one (s : Role D C F) :
    LiftRole (one D) (.trivial C) (.trivial F) diagOne s s :=
  ⟨binary_one _, binary_one _, liftTwo_one _⟩

theorem liftRole_exists (s : Role D C F) :
    ∃ t, LiftRole d c f τ s t := by
  have g := is_binary d c.up f.up τ s.up
  have h := is_binary d c.dn f.dn τ s.dn
  exact ⟨⟨_,_,projectTwo s.see c.extendsProj f.extendsProj g h⟩,
    g,h,liftTwo_projectTwo s.see c.extendsProj f.extendsProj g h⟩

structure LiftStage (S : Stage A B C D E F) (T : Stage X Y Z U V W) : Prop where
  p : Binary a b d σ S.p T.p
  q : LiftRole d c f τ S.q T.q
  r : LiftRole b c e υ S.r T.r
  s : LiftRole a e f ϕ S.s T.s
  assoc : LiftThree a b c.dn f.dn σ τ S.assoc T.assoc

theorem liftStage_one :
    LiftStage (one A) (one B) (.trivial C) (one D) (.trivial E) (.trivial F)
      diagOne diagOne diagOne diagOne S S :=
  ⟨binary_one _, liftRole_one _, liftRole_one _, liftRole_one _, liftThree_one _⟩

theorem liftStage_exists :
    ∃ T, LiftStage a b c d e f σ τ υ ϕ S T := by
  obtain ⟨q,g⟩ := liftRole_exists c d f τ S.q
  obtain ⟨r,h⟩ := liftRole_exists c b e υ S.r
  obtain ⟨s,k⟩ := liftRole_exists e a f ϕ S.s
  exact ⟨⟨_,q,r,s,_⟩, is_binary .., g, h, k, is_liftThree ..⟩

variable {S a b c d e f σ τ υ ϕ} {T : Stage X Y Z U V W}

theorem LiftStage.valid (g : LiftStage a b c d e f σ τ υ ϕ S T)
    (h : S.Valid) (k : Coassoc σ τ υ ϕ) : T.Valid :=
  g.assoc.assoc k g.p g.q.dn g.r.dn g.s.dn h

variable {I' J' K' L' M' N' : Shape} {X' Y' U' : DGCat.{0}} {Z' V' W' : Beam}
    {a' : Anchor X' I' A} {b' : Anchor Y' J' B} {c' : LiftBeam Z' K' C}
    {d' : Anchor U' L' D} {e' : LiftBeam V' M' E} {f' : LiftBeam W' N' F}
    {σ' : Spl I' J' L'} {τ' : Spl L' K' N'} {υ' : Spl J' K' M'} {ϕ' : Spl I' M' N'}
    {T' : Stage X' Y' Z' U' V' W'}
    {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}
    {l : L.Hom L'} {m : M.Hom M'} {n : N.Hom N'}

theorem LiftRole.res {r : Role D C F} {s : Role U Z W} {t : Role U' Z' W'}
    (h : LiftRole d c f τ r s) (h' : LiftRole d' c' f' τ' r t)
    (p : Splines τ τ' l k n) (x y) :
    (f.dn.res f'.dn n).wire (t.see.atPair x y) =
    s.see.atPair ((d.res d' l).obj x) ((c.up.res c'.up k).obj y) :=
  h.see.res h'.see p ..

namespace LiftStage

variable (g : LiftStage a b c d e f σ τ υ ϕ S T)
    (g' : LiftStage a' b' c' d' e' f' σ' τ' υ' ϕ' S T')
    (wp : Splines σ σ' i j l) (wq : Splines τ τ' l k n)
    (wr : Splines υ υ' j k m) (ws : Splines ϕ ϕ' i m n)
    (v : T'.Valid)

include g g' wp wq wr ws v

theorem res_problem (x y z) :
    (T'.problem x y z).send (f.up.res f'.up n) (f.dn.res f'.dn n) =
    T.problem ((a.res a' i).obj x) ((b.res b' j).obj y) ((c.up.res c'.up k).obj z) := by
  have al := (T'.q.see.link (T'.p.obj x y) z).align (AssCell.link v x y (Z'.proj.ob z))
  have ar := (T'.s.see.link x (T'.r.up.obj y z)).align
    ((Cord.links_id x).twin (T'.r.see.link y z) T'.s.dn)
  unfold Stage.problem Projection.problemAt
  rw [LiftPair.send_eq,
    g.q.up.res_obj g'.q.up wq, g.s.up.res_obj g'.s.up ws,
    Strict.wire_seq _ _ _ al, g.q.res g'.q wq, g.assoc.res g'.assoc wp wq,
    Strict.wire_seq _ _ _ ar, g.s.res g'.s ws, g.s.dn.res_wire g'.s.dn ws,
    g.r.res g'.r wr, Strict.wire_id,
    g.p.res_obj g'.p wp, g.r.up.res_obj g'.r.up wr, c.extendsProj.res_obj c'.extendsProj]

theorem res {x y z} (h : T'.Solved x y z) :
    T.Solved ((a.res a' i).obj x) ((b.res b' j).obj y) ((c.up.res c'.up k).obj z) := by
  rw [Stage.Solved, ← g.res_problem g' wp wq wr ws v]
  exact LiftPair.Connects.send h (T'.ready v ..)
    (f.extendsProj.res_wire f'.extendsProj n)

end LiftStage
end OAI.NumberTheory.Langlands.DG.Modal
