module

public import OAI.ArithmeticGeometry.Langlands.DenomCat.Category
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Tensor in the denominator category

Both numerator and denominator multiply. Use pictures to
construct the structural maps. The tensor axioms between structural
maps then follow by the same axioms in the base. Naturality
uses the formulas for composition when one arrow has a picture.
We obtain a tensor category with an embedding from the original
one (unit denominator).
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DenomCat.DC

open CategoryTheory.Langlands NumberTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C} {X X' Y Y' : DC r}

@[expose] def mul (X Y : DC r) : DC r := X.pair Y

@[expose] def unit : DC r := Obj.base r (tUnit C)

@[expose] def mulMap (f : Mor X X') (g : Mor Y Y') : Mor (mul X Y) (mul X' Y') :=
  Arrow.pair f g

lemma mul_cross (f : Mor X X') (g : Mor Y Y') :
    (mulMap f g).crossing = beside f.crossing g.crossing := rfl

lemma Picture.mulMap
    {i : IsoA X.den X'.den} {j : IsoA Y.den Y'.den}
    {f : Mor X X'} {g : Mor Y Y'} {h k}
    (p : Picture i f h) (q : Picture j g k) :
    Picture (i.tensor j) (mulMap f g) (h ⊗ₐ k) := by
  constructor
  · rw [mul_cross, ← p.source, ← q.source]
    simp only [mul, Obj.pair, beside, tInterchange]
    strings
  · rw [mul_cross, ← p.target, ← q.target]
    simp only [mul, Obj.pair, beside, tInterchange]
    strings

/-- Structural isomorphisms, with pictures. -/
def assoc (X Y Z : DC r) :
    { e : IsoA (mul (mul X Y) Z) (mul X (mul Y Z)) //
      Picture (tAssoc X.den Y.den Z.den) e.hom
        (tAssoc X.num Y.num Z.num).hom } := by
  refine Classical.indefiniteDescription _ (Picture.iso _ ?_)
  simp only [mul, Obj.pair, beside, tInterchange]
  strings

def braid (X Y : DC r) :
    { e : IsoA (mul X Y) (mul Y X) //
      Picture (tBraid X.den Y.den) e.hom (tBraid X.num Y.num).hom } := by
  refine Classical.indefiniteDescription _ (Picture.iso _ ?_)
  simp only [mul, Obj.pair, beside, tInterchange]
  strings

def left (X : DC r) :
    { e : IsoA (mul unit X) X //
      Picture (tLUnit X.den) e.hom (tLUnit X.num).hom } :=
  Classical.indefiniteDescription _ (let ⟨b, h⟩ := Bridge.left X; ⟨iso b, h⟩)

def right (X : DC r) :
    { e : IsoA (mul X unit) X //
      Picture (tRUnit X.den) e.hom (tRUnit X.num).hom } :=
  Classical.indefiniteDescription _ (let ⟨b, h⟩ := Bridge.right X; ⟨iso b, h⟩)

lemma ext {f g : Mor X Y} (h : f.crossing = g.crossing) : f = g := Arrow.ext h

lemma assoc_nat {Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    mulMap (mulMap f g) h ≫ₐ (assoc ..).1.hom = (assoc ..).1.hom ≫ₐ mulMap f (mulMap g h) := by
  apply ext
  rw [(assoc ..).2.second, (assoc ..).2.first]
  simp only [mul_cross, beside, tInterchange]
  strings

lemma braid_nat (f : Mor X X') (g : Mor Y Y') :
    mulMap f g ≫ₐ (braid ..).1.hom = (braid ..).1.hom ≫ₐ mulMap g f := by
  apply ext
  rw [(braid ..).2.second, (braid ..).2.first]
  simp only [mul_cross, beside, tInterchange]
  strings

lemma left_nat (f : Mor X X') :
    mulMap (aid unit) f ≫ₐ (left X').1.hom = (left X).1.hom ≫ₐ f := by
  apply ext
  rw [(left _).2.second, (left _).2.first, mul_cross, cross_id]
  simp only [unit, Obj.base, beside, tInterchange]
  strings

lemma right_nat (f : Mor X X') :
    mulMap f (aid unit) ≫ₐ (right X').1.hom = (right X).1.hom ≫ₐ f := by
  apply ext
  rw [(right _).2.second, (right _).2.first, mul_cross, cross_id]
  simp only [unit, Obj.base, beside, tInterchange]
  strings

open Picture in
instance : Tensor (DC r) where
  tObj := mul
  tMap := DC.mulMap
  tAssoc X Y Z := (assoc X Y Z).1
  tBraid X Y := (braid X Y).1
  tUnit := unit
  tLUnit X := (left X).1
  tRUnit X := (right X).1
  tMap_aid _ _ := rfl
  tMap_seq f f' g g' := Arrow.seq_pair f g f' g'
  add_tMap f f' g := by
    apply ext
    simp only [cross_add, mul_cross, beside, add_tMap, Mor.add_seq, Mor.seq_add]
    rfl
  tMap_add f g g' := by
    apply ext
    simp only [cross_add, mul_cross, beside, tMap_add, Mor.add_seq, Mor.seq_add]
    rfl
  tAssoc_nat := assoc_nat
  tBraid_nat := braid_nat
  tPentagon W X Y Z := detect
    (seq ((assoc ..).2.mulMap (Picture.id Z))
      ((assoc ..).2.seq ((Picture.id W).mulMap (assoc ..).2)))
    ((assoc ..).2.seq (assoc ..).2)
    (IsoA.ext (tPentagon ..)) (tPentagon ..)
  tSymmetry X Y := detect ((braid ..).2.seq (braid ..).2) (Picture.id _)
    (IsoA.ext (tSymmetry ..)) (tSymmetry ..)
  tHexagon X Y Z := detect
    ((assoc ..).2.seq ((braid ..).2.seq (assoc ..).2))
    (seq ((braid ..).2.mulMap (Picture.id Z))
      ((assoc ..).2.seq ((Picture.id Y).mulMap (braid ..).2)))
    (IsoA.ext (tHexagon ..)) (tHexagon ..)
  tLUnit_nat := left_nat
  tRUnit_nat := right_nat
  tTriangle X Y := detect
    ((assoc ..).2.seq ((Picture.id X).mulMap (left _).2))
    ((right _).2.mulMap (Picture.id Y))
    (IsoA.ext (tTriangle ..)) (tTriangle ..)

lemma num_mul (X Y : DC r) : (X ⊗ₒ Y).num = X.num ⊗ₒ Y.num := rfl
lemma den_mul (X Y : DC r) : (X ⊗ₒ Y).den = X.den ⊗ₒ Y.den := rfl
lemma swap_mul (X Y : DC r) : (X ⊗ₒ Y).swap = beside X.swap Y.swap := rfl

lemma cross_mul (f : Mor X X') (g : Mor Y Y') :
    (f ⊗ₐ g).crossing = beside f.crossing g.crossing := rfl

lemma picture_assoc (X Y Z : DC r) :
    Picture (tAssoc X.den Y.den Z.den) (tAssoc X Y Z).hom
      (tAssoc X.num Y.num Z.num).hom :=
  (assoc ..).2

lemma picture_braid (X Y : DC r) :
    Picture (tBraid X.den Y.den) (tBraid X Y).hom
      (tBraid X.num Y.num).hom :=
  (braid ..).2

lemma picture_left (X : DC r) :
    Picture (tLUnit X.den) (tLUnit X).hom (tLUnit X.num).hom :=
  (left ..).2

lemma picture_right (X : DC r) :
    Picture (tRUnit X.den) (tRUnit X).hom (tRUnit X.num).hom :=
  (right ..).2

lemma Picture.tensor
    {i : IsoA X.den X'.den} {j : IsoA Y.den Y'.den}
    {f : Mor X X'} {g : Mor Y Y'} {h k}
    (p : Picture i f h) (q : Picture j g k) :
    Picture (i.tensor j) (f ⊗ₐ g) (h ⊗ₐ k) :=
  p.mulMap q

variable (r)

@[expose] def bare (P : C) : DC r := Obj.base r P

lemma bareTri {P Q : C} (f : Mor P Q) :
    Tri (bare r P).swap (f ▷ₐ tUnit C) (f ▷ₐ tUnit C) ∧
      Tri (f ▷ₐ tUnit C) (bare r Q).swap (f ▷ₐ tUnit C) := by
  simp only [Tri, bare, Obj.base, sw, tSwapRight_hom]
  constructor <;> strings

@[expose] def plain {P Q} (f : Mor P Q) : Mor (bare r P) (bare r Q) :=
  ⟨f ▷ₐ tUnit C, (bareTri r f).1, (bareTri r f).2⟩

lemma plain_pic {P Q} (f : Mor P Q) :
    Picture (.refl (tUnit C)) (plain r f) f := by
  constructor <;> simp [plain, bare, Obj.base]

def joinMap (P Q : C) :
    { e : IsoA (bare r P ⊗ₒ bare r Q) (bare r (P ⊗ₒ Q)) //
      Picture (tRUnit (tUnit C)) e.hom (aid (P ⊗ₒ Q)) } := by
  refine Classical.indefiniteDescription _ (Picture.iso
    (A := bare r P ⊗ₒ bare r Q) (B := bare r (P ⊗ₒ Q))
    (.refl (P ⊗ₒ Q)) ?_)
  rw [swap_mul]
  simp only [bare, Obj.base, beside, tInterchange]
  strings

@[expose] def join (P Q : C) :
    IsoA (bare r P ⊗ₒ bare r Q) (bare r (P ⊗ₒ Q)) :=
  (joinMap r P Q).1

lemma join_pic (P Q : C) :
    Picture (tRUnit (tUnit C)) (join r P Q).hom (aid (P ⊗ₒ Q)) :=
  (joinMap r P Q).2

lemma join_nat {P P' Q Q' : C} (f : Mor P P') (g : Mor Q Q') :
    plain r f ⊗ₐ plain r g ≫ₐ (join ..).hom =
      (join ..).hom ≫ₐ plain r (f ⊗ₐ g) := by
  refine Picture.detect (((plain_pic ..).tensor (plain_pic ..)).seq (join_pic ..))
    ((join_pic ..).seq (plain_pic ..)) ?_ ?_ <;> strings!

lemma join_assoc (P Q R : C) :
    (join r P Q).hom ▷ₐ bare r R ≫ₐ (join ..).hom ≫ₐ plain r (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ bare r P ◁ₐ (join ..).hom ≫ₐ (join ..).hom := by
  refine Picture.detect
    (((join_pic ..).tensor (Picture.id (bare r R))).seq ((join_pic ..).seq (plain_pic ..)))
    ((picture_assoc ..).seq (((Picture.id (bare r P)).tensor (join_pic ..)).seq (join_pic ..)))
    ?_ ?_ <;> strings!

lemma join_braid (P Q : C) :
    (join r P Q).hom ≫ₐ plain r (tBraid ..).hom =
      (tBraid ..).hom ≫ₐ (join ..).hom := by
  refine Picture.detect ((join_pic ..).seq (plain_pic ..))
    ((picture_braid ..).seq (join_pic ..)) ?_ ?_ <;> strings!

lemma join_left (P : C) :
    (join r (tUnit C) P).hom ≫ₐ plain r (tLUnit ..).hom = (tLUnit ..).hom := by
  refine Picture.detect ((join_pic ..).seq (plain_pic ..)) (picture_left ..) ?_ ?_ <;> strings!

lemma join_right (P : C) :
    (join r P (tUnit C)).hom ≫ₐ plain r (tRUnit ..).hom = (tRUnit ..).hom := by
  refine Picture.detect ((join_pic ..).seq (plain_pic ..)) (picture_right ..) ?_ ?_ <;> strings!

/-- The inclusion of base wires. -/
@[expose] def embed : TFun C (DC r) where
  obj := bare r
  map f := plain r f
  map_aid _ := (plain_pic ..).detect (Picture.id _) rfl rfl
  map_seq _ _ := (plain_pic ..).detect ((plain_pic ..).seq (plain_pic ..))
    (IsoA.refl_trans _).symm rfl
  map_add _ _ := (plain_pic ..).detect ((plain_pic ..).add (plain_pic ..)) rfl rfl
  mul := join r
  unit := .refl _
  mul_nat := join_nat r
  assoc := join_assoc r
  braid := join_braid r
  lunit P := (Mor.aid_seq _).trans (join_left r P)
  runit P := (Mor.aid_seq _).trans (join_right r P)

lemma picture_embed {P Q} (f : Mor P Q) :
    Picture (.refl (tUnit C)) ((embed r).map f) f := plain_pic ..

lemma picture_embed_mul (P Q : C) :
    Picture (tRUnit (tUnit C)) ((embed r).mul P Q).hom (aid (P ⊗ₒ Q)) :=
  join_pic ..

-- Transfer rational linearity, using tensor with the unit.
omit [Tensor C] in
private lemma intIso {D : Ac} (F : AF C D) [QLinear C] {P : C} {X : D} (e : IsoA (F P) X)
    (n : ℕ) (hn : 0 < n) : Mor.IsIso (n • aid X) := by
  have h (m : ℕ) : e.inv ≫ₐ F.map (m • aid P) ≫ₐ e.hom = m • aid X := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, succ_nsmul, F.map_add, F.map_aid,
        Mor.add_seq, Mor.seq_add, ih, Mor.aid_seq, e.inv_hom]
  rw [← h]
  exact e.inv_isIso.seq ((F.map_isIso (QLinear.isIso_nsmul_aid P n hn)).seq e.hom_isIso)

instance [QLinear C] : QLinear (DC r) where
  isIso_nsmul_aid X :=
    intIso (P := tUnit C) ((embed r).toAF.seq (tRight X)) (tLUnit X)

end OAI.ArithmeticGeometry.Langlands.DenomCat.DC
