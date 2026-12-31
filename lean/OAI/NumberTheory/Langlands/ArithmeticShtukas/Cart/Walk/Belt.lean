module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust

/-! # Horizontal fractions don't change the vertical tilt -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk

open LatticeModifications PIT Chord Lab _root_.CategoryTheory DG

variable {G H : Graph} {w : Walk G H}
variable {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {e : D → Prop} {e' : D' → Prop} {u : Tilt e} {u' : Tilt e'}

lemma guides {C : DGCat.{0}} {S : Streak C}
    {X : (G.box (relief e)).Rep C.Obj} {Y : (H.box (relief e)).Rep C.Obj}
    (r : (w.box (.id _)).Ride X Y) (h : u.Guides S Y) :
    u.Guides S X := by
  obtain ⟨c⟩ := h
  let tIso (t) : (S.on X).obj t ≅ X.pre (u.turn G t) :=
    ((r.post (S.obj t).h).right (c.app t)).compare (r.twist _)
  refine ⟨⟨tIso, ?_⟩⟩
  intro s v
  let z := (w.obj v.1,v.2)
  change atV (S.seg s) (X.obj v) ≫
      ((S.obj s.r).h.map (r.iso v).hom ≫ (c.app s.r).hom.app z) ≫
        (r.iso ((u.turn G s.r).obj v)).inv =
      (((S.obj s.l).h.map (r.iso v).hom ≫ (c.app s.l).hom.app z) ≫
        (r.iso ((u.turn G s.l).obj v)).inv) ≫ X.map (u.edge G s v)
  have a := atV_nat (S.seg s) (r.iso v).hom
  erw [Category.assoc ((S.obj s.r).h.map _), ← Category.assoc, ← a,
      Category.assoc, Category.assoc, Category.assoc]
  congr 1
  have b : atV (S.seg s) _ ≫ (c.app s.r).hom.app z =
      (c.app s.l).hom.app z ≫ Y.map (u.edge H s z) := c.nat s z
  erw [← Category.assoc, b, Category.assoc]
  congr 1
  exact r.vertical_inv v.1 _

lemma Follows.drives {ι : Type} {L : Lab ι} {V : Venue L} {p : ι → ℝ} {m}
    {X : (G.box (relief e)).Rep V.C.Obj} {Y : (H.box (relief e')).Rep V.C.Obj}
    {g : (relief e).Map (relief e')}
    (h : (w.box g).Follows X Y)
    (k : ∀ d t, g.obj d + u'.off t = g.obj (d + u.off t))
    (y : Drives V u' Y p m) :
    Drives V u X p m := by
  obtain ⟨S,r,a,b⟩ := y.reindex (Graph.Map.id _) g k
  exact ⟨S,r,guides h.vertical.some a,b⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk
