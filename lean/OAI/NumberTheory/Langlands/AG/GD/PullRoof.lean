module

public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.GD.NormalizeAction
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
import OAI.NumberTheory.Langlands.AG.PairDescent

/-!
# Base change of a roof against a cartesian map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [CommRing k]
  {X Y Z B : Space k} {G : GD X} {H : GD Y} {I : GD Z}

namespace Restrict
variable {A : CommAlgCat.{0} k} {f : X ⟶ Y}

private lemma eq (a : Arrow (discrete Y) f A) : f.app a.left = f.app a.right :=
  a.edge.src.symm.trans a.edge.tgt

private lemma ext {a b : Arrow (discrete Y) f A} (l : a.left = b.left) (r : a.right = b.right) :
    a = b :=
  Arrow.ext l r (a.edge.src.trans ((congrArg f.app l).trans b.edge.src.symm))

private lemma cart {g : Z ⟶ B} {u : X ⟶ Z} {p : Y ⟶ B}
    (sq : IsPullback u f g p) (F : Map ((discrete Y).restrict f) ((discrete B).restrict g) u) :
    F.Cart := by
  refine isPullback_of_app F.square_src ?_ ?_
  · intro _ a b h e
    refine ext e (sq.app_ext ?_ ((eq a).symm.trans ((congrArg f.app e).trans (eq b))))
    exact (F.tgt a).symm.trans ((congrArg _ h).trans (F.tgt b))
  · intro _ a x e
    obtain ⟨y,hy,h⟩ := sq.exists_app a.right (f.app x)
      ((eq a).symm.trans ((congrArg g.app e).trans (sq.w_app x)))
    let b : Arrow (discrete Y) f _ := ⟨x,y,_,rfl,h.symm⟩
    exact ⟨b,ext ((F.src b).trans e.symm) ((F.tgt b).trans hy),rfl⟩
end Restrict

namespace Roof

variable (r : Roof (discrete B) I) {g : Y ⟶ Z} (a : Map H I g)

structure Pull where
  C : Space k
  p : C ⟶ B
  rel : RelZariski p
  s : Roof (discrete C) H
  q : s.U ⟶ r.U
  high : IsPullback s.tgt q g r.tgt
  low : IsPullback q s.src r.src p
  down : Map s.gd r.gd q
  high_arr : s.map.arr ≫ a.arr = down.arr ≫ r.map.arr
  low_arr : down.arr ≫ r.forget.arr = s.forget.arr ≫ (fromDiscrete _ p).arr

variable {r a} in
lemma Pull.cart (u : r.Pull a) : u.down.Cart := Restrict.cart u.low _

lemma pull [Zariski B] (h : a.Cart) (hz : RelZariski g) :
    Nonempty (r.Pull a) := by
  obtain ⟨P,c,hc⟩ := h.normalize
  let v : Map (pair r.src) r.gd (𝟙 _) := (pairToDiscrete _).lift _ rfl
  let Q := P.pull (v.trans r.map)
  obtain ⟨C,i,p,hp,sq,t⟩ := Q.descend_pair (hz.base (pb.isPullback ..))
  let J := (discrete C).restrict i
  let d : Map J r.gd (pb.snd ..) :=
    (((discrete C).restrictMap i).trans (fromDiscrete _ p)).lift _ sq.w.symm
  have m : ∀ ⦃A⦄ (b : J.arr A),
      P.act (r.map.arr.app (d.arr.app b)) b.left.val.1
        (by rw [r.map.src,d.src]; exact b.left.2.symm) = b.right.val.1 := by
    intro _ b
    have e := Restrict.eq (d.arr.app b)
    let l : (pair r.src).arr _ := ⟨(_, _), e⟩
    let α : Q.gd.arr _ := ⟨(l,b.left),rfl⟩
    have ht : Q.gd.tgt.app α = b.right :=
      sq.app_ext ((congrArg (·.app α) t.symm).trans (Restrict.eq b)) rfl
    refine Eq.trans ?_ (congrArg (·.val.1) ht)
    exact P.act_congr (congrArg r.map.arr.app
      (show d.arr.app b = v.arr.app l from Restrict.ext rfl rfl)) rfl
  let l := P.liftMap (d.trans r.map) _ (pb.condition ..) m
  let s : Roof (discrete C) H := ⟨_,i,_,r.cover.base sq.flip,l.trans c⟩
  refine ⟨⟨C,p,hp,s,_, pb.isPullback ..,sq.flip,d,?_,rfl⟩⟩
  change (l.arr ≫ c.arr) ≫ a.arr = _
  rw [Category.assoc,hc]
  rfl

end Roof
end OAI.NumberTheory.Langlands.AG.GD
