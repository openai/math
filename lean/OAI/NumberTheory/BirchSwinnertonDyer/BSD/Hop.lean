module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight

/-!
# Transporting representatives through a change of window

Compatibility predicate `RepBy.Along`. Combination of glass change
and step (`Step.hop`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory P2 Skip

@[expose] public noncomputable section

namespace P2.RepBy

universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X X' : Obj P} {Y Y' : Obj Q} {Z : Obj R}
variable {x x' : P}
variable (F : P ⥤ Q) [F.Additive]

/-- Compatibility of representatives through a change of observations. -/
structure Along (r : RepBy X x) (s : RepBy Y (F.obj x)) (u : Skip X Y) : Prop where
  tight : u.Tight
  square : u ≫ₛ s.skip = r.skip ≫ₛ repSkip F (𝟙 _)

lemma along_push (r : RepBy X x) (e : (Obj.change F).obj X ≅ Y) :
    r.Along F ((r.change F).pre e.symm) ⟨_,e.hom⟩ where
  tight := inferInstanceAs (IsIso e.hom)
  square := r.push_skip F e

variable {F} {r : RepBy X x} {s : RepBy Y (F.obj x)} {u : Skip X Y}

set_option backward.isDefEq.respectTransparency false in
lemma Along.trans {G : Q ⥤ R} [G.Additive]
    {t : RepBy Z (G.obj (F.obj x))} {v : Skip Y Z}
    (h : r.Along F s u) (k : s.Along G t v) :
    r.Along (F ⋙ G) t (u ≫ₛ v) where
  tight := h.tight.seq k.tight
  square := by
    rw [Skip.assoc, k.square, ← Skip.assoc, h.square,
      Skip.assoc, repSkip_seq_id]
    rfl

lemma Along.rel {r' : RepBy X' x'} {s' : RepBy Y' (F.obj x')} {u' : Skip X' Y'}
    (h : r.Along F s u) (h' : r'.Along F s' u')
    {a : x ⟶ x'} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : r.Rel r' f a)
    (sg : here f ≫ₛ u' = u ≫ₛ here g) :
    s.Rel s' g (F.map a) := by
  apply (s.rel_iff_skip).mpr
  refine h.tight.cancel rfl ?_
  rw [← Skip.assoc, ← sg, Skip.assoc, h'.square, ← Skip.assoc,
    hf.skip, Skip.assoc, repSkip_square_id, ← Skip.assoc, ← h.square, Skip.assoc]

end P2.RepBy

namespace P4.WX

variable {C : Context} {g : Glass C.R} {W V : WX C} {x : W.Box} {y : V.Box}
  {p : W.vpG g}

abbrev Box.moreRep (x : W.Box) (k : g.Over) (r : RepBy (x.secG g) p) :
    RepBy (x.secG (g.trans k)) ((k.pushVP W).obj p) :=
  (r.change (k.pushVP W)).pre (x.moreSec g k).symm

lemma Box.along_more (x : W.Box) (k : g.Over) (r : RepBy (x.secG g) p) :
    r.Along (k.pushVP W) (x.moreRep k r) (x.skip g k) :=
  r.along_push ..

namespace Step

variable (s : W.Step V)

abbrev stepRep (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y)
    (r : RepBy (x.secG g) p) : RepBy (y.secG g) ((s.pullG g).obj p) :=
  (r.change (s.pullG g)).pre (s.secIso hx hy e).symm

lemma along_step (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y)
    (r : RepBy (x.secG g) p) :
    r.Along (s.pullG g) (s.stepRep hx hy e r) (s.skip hx hy e) :=
  r.along_push ..

abbrev hopF (g : Glass C.R) : W.vp ⥤ V.vpG g := g.pushVP W ⋙ s.pullG g

variable (hx : x.Blank) (hy : y.BlankG g) (e : s.MatchBox x y)

include hx hy e

abbrev hop : Skip x.sec (y.secG g) :=
  x.skip (.clear _) g ≫ₛ s.skip (hx.push g) hy e

abbrev hopRep {a : W.vp} (r : RepBy x.sec a) :
    RepBy (y.secG g) ((s.hopF g).obj a) :=
  s.stepRep (hx.push g) hy e (x.moreRep (g := .clear _) g r)

lemma along_hop {a : W.vp} (r : RepBy x.sec a) :
    r.Along (s.hopF g) (s.hopRep hx hy e r) (s.hop hx hy e) :=
  (x.along_more g r).trans (s.along_step ..)

end Step
end P4.WX

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
