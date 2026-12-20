module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Plug
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

/-!
# Extending product arrows

A bivariate grid product is a family of arrows forming an isomorphism in
each variable when fixing an evaluation point in the other. Between clean
grids on disjoint axes with output on their union we can promote products
on empty faces to products on all faces:

* Extend to all faces in one variable via clean full faithfulness.
* Then compatibility with each edge of the other grid follows by faithfulness:
  the edge acts by a grid homomorphism after plugging in, so we may check
  equality of the composites over the empty face, which holds by the
  hypothesis on the original product.
* Flip factors to repeat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ}

abbrev Binary (C : Sheet) :=
  Face → Face → HMat ℕ → HMat ℕ → C.Arr

variable [C.Tensor]

structure Both (D E : GridDom) (X Y Z : Grid T C) (m : Binary C) : Prop where
  first {G B} : E.Node G → E.Valid B →
    (X.tensorRight (Y.X G B)).Iso D (Z.freeze G B) (fun F A => m F G A B)
  second {F A} : D.Node F → D.Valid A →
    (Y.tensorLeft (X.X F A)).Iso E (Z.freeze F A) (fun G B => m F G A B)

def flip (X Y : Grid T C) (m : Binary C) : Binary C :=
  fun G F B A => m F G A B ⊚ (Y.X G B).swap (X.X F A)

namespace Both

variable {D E : GridDom} {X Y Z : Grid T C} {m n : Binary C}

theorem on (h : Both D E X Y Z m)
    {F G A B} (u : D.Node F) (a : D.Valid A) (v : E.Node G) (b : E.Valid B) :
    m F G A B :ₒ X.X F A * Y.X G B ⟶ Z.X (F ∪ G) (A + B) :=
  (h.second u a).on v b

theorem congr (h : Both D E X Y Z m) (d : D.Closed) (e : E.Closed)
    (q : ∀ ⦃F G A B⦄, D.Node F → D.Valid A → E.Node G → E.Valid B →
      m F G A B = n F G A B) :
    Both D E X Y Z n where
  first v b := (h.first v b).congr d (fun _ _ u a => q u a v b)
  second u a := (h.second u a).congr e (fun _ _ => q u a)

theorem swapped (h : Both D E X Y Z m) (x : X.Typed D) (y : Y.Typed E) :
    Both E D Y X Z (flip X Y m) where
  first u a := (Grid.Iso.swapRight y _).trans (h.second u a)
  second v b := (Grid.Iso.swapLeft x _).trans (h.first v b)

variable [C.Linear KB] [C.Rectangle] [C.Reg]
   [C.Biexact] [C.Compatible KB] [T.BasicLaws] [WallFreezeTheory]
  {t u : Finset ℕ}

private theorem extend_first (h : Both (floorD k s) E X Y Z m) (p : Parts s t u)
    (x : Clean k s X) (y : Y.Typed E) (z : Clean k u Z)
    (d : E.Closed) (sub : E ≤ gd k t) :
    ∃ n, Both (gd k s) E X Y Z n ∧ ∀ G A B, n ∅ G A B = m ∅ G A B := by
  have cols (G B) : ∃ i, (∀ A, i ∅ A = m ∅ G A B) ∧
      (E.Node G → E.Valid B →
        (X.tensorRight (Y.X G B)).Iso (gd k s) (Z.freeze G B) i) := by
    by_cases r : E.Node G ∧ E.Valid B
    · obtain ⟨i, hi, e⟩ := (x.tensorRight _).fullIso
        (z.plug p.symm (sub.node r.1) (sub.valid r.2))
        (h.first r.1 r.2)
      exact ⟨i, congrFun e, fun _ _ => hi⟩
    exact ⟨fun F A => m F G A B, fun _ => rfl, fun v b => (r ⟨v,b⟩).elim⟩
  choose i e hi using cols
  refine ⟨(fun F G A B => i G B F A), ⟨fun v b => hi _ _ v b, ?_⟩, fun _ _ _ => e ..⟩
  intro F A f a
  refine ⟨⟨?_, ?_⟩, fun v b => (hi _ _ v b).iso f a⟩
  · intro G B v b
    rw [Grid.freeze_X, Finset.union_comm, add_comm]
    exact (hi _ _ v b).on f a
  · intro edge r
    -- Both composites are natural in the first variable.
    have source := (Grid.Hom.id x.typed).tensorRight closed x.typed x.typed (y r)
    have v := sub.node r.tgtF
    have b := sub.valid (r.tgtA d)
    have target := z.cross ((gd_mono p.right).active (sub.active r))
      (p.symm.plug (sub.node r.srcF) (sub.valid r.srcA)) (p.symm.plug v b)
    rw [Grid.tensorLeft_arrow]
    exact (x.tensorRight _).faithful (z.plug p.symm v b)
      ((hi _ _ r.tgtF (r.tgtA d)).toHom.comp source)
      (target.comp (hi _ _ r.srcF r.srcA).toHom)
      (fun _ c => by
        rw [e, e, ← Grid.tensorLeft_arrow]
        exact (h.second rfl c).comm r)
      f a

theorem extend (h : Both (floorD k s) (floorD k t) X Y Z m)
    (p : Parts s t u) (x : Clean k s X) (y : Clean k t Y) (z : Clean k u Z) :
    ∃ n, Both (gd k s) (gd k t) X Y Z n ∧ n ∅ ∅ = m ∅ ∅ := by
  have x0 := x.typed.restrict floor_le
  obtain ⟨l, hl, el⟩ := (h.swapped x0 (y.typed.restrict floor_le)).extend_first
    p.symm y x0 z floor_closed floor_le
  obtain ⟨n, hn, en⟩ := (hl.swapped y.typed x0).extend_first p x y.typed z closed le_rfl
  refine ⟨fun F G => if F = ∅ ∧ G = ∅ then m F G else n F G,
    hn.congr closed closed ?_, by simp⟩
  intro F G A B _ a _ b
  split
  · next w =>
    rcases w with ⟨rfl,rfl⟩
    rw [en, flip, el, flip, Arr.comp_assoc, Ob.swap_swap,
      Arr.comp_id (h.on rfl a rfl b).src]
  · rfl

theorem unique (h : Both (gd k s) (gd k t) X Y Z m)
    (h' : Both (gd k s) (gd k t) X Y Z n)
    (p : Parts s t u) (x : Clean k s X) (y : Clean k t Y) (z : Clean k u Z)
    (q : ∀ ⦃A B⦄, k.Valid s true A → k.Valid t true B → m ∅ ∅ A B = n ∅ ∅ A B)
    {F G A B} (f : (wd k s).IsFace F) (a : k.Valid s true A)
    (g : (wd k t).IsFace G) (b : k.Valid t true B) :
    m F G A B = n F G A B :=
  (x.tensorRight _).faithful (z.plug p.symm g b)
    (h.first g b).toHom (h'.first g b).toHom
    (fun _ c => (y.tensorLeft _).faithful (z.plug p empty c)
      (h.second empty c).toHom (h'.second empty c).toHom
      (fun _ d => q c d) g b)
    f a

end Both
end OAI.NumberTheory.BSD.RADCOM.C05.Generation
