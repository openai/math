import OAI.CategoryTheory.DG.SimplicialTotal.Interchange

/-!
Ordinal sum defines two projections of the décalage diagram and homotopies for both projections.
-/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

namespace OrdinalSum

open _root_.CategoryTheory Category SimplexCategory Opposite Simplicial

set_option backward.isDefEq.respectTransparency false

variable {i i' j j' k : SimplexCategory}

abbrev Pos (i : SimplexCategory) := Fin (i.len+1)

def pos (f : i ⟶ j) : Pos i → Pos j := f.toOrderHom

lemma mono (f : i ⟶ j) : Monotone (pos f) := f.toOrderHom.monotone

lemma pos_comp (f : i ⟶ j) (g : j ⟶ k) (x) :
    pos (f ≫ g) x = pos g (pos f x) := rfl

lemma ext {f g : i ⟶ j} (h : ∀ x, pos f x = pos g x) : f = g :=
  Hom.ext _ _ (DFunLike.ext _ _ h)

def join (i j : SimplexCategory) := ⦋i.len+1+j.len⦌

def l (i j) : i ⟶ join i j :=
  Hom.mk ⟨Fin.castAdd (j.len+1), fun _ _ h => h⟩

def r (i j) : j ⟶ join i j :=
  Hom.mk ⟨Fin.natAdd (i.len+1), fun _ _ h => Nat.add_le_add_left h _⟩

lemma left_lt_right (x : Pos i) (y : Pos j) :
    pos (l i j) x < pos (r i j) y :=
  x.isLt.trans_le (Nat.le_add_right ..)

lemma split {P : Pos (join i j) → Prop}
    (left : ∀ x, P (pos (l i j) x))
    (right : ∀ x, P (pos (r i j) x)) (x) : P x :=
  Fin.addCases (m := i.len+1) (n := j.len+1) left right x

lemma doubleGenerator {f g : join i j ⟶ k}
    (left : l i j ≫ f = l i j ≫ g)
    (right : r i j ≫ f = r i j ≫ g) :
    f = g :=
  ext (split (fun x => congrArg (fun u => pos u x) left)
    (fun x => congrArg (fun u => pos u x) right))

section
variable (f : i ⟶ k) (g : j ⟶ k)

def either : Pos (join i j) → Pos k := Fin.addCases (m := i.len+1) (n := j.len+1) (pos f) (pos g)

lemma either_l (x) : either f g (pos (l i j) x) = pos f x :=
  Fin.addCases_left ..

lemma either_r (x) : either f g (pos (r i j) x) = pos g x :=
  Fin.addCases_right ..

variable (h : ∀ x y, pos f x ≤ pos g y)

def pair : join i j ⟶ k :=
  Hom.mk ⟨either f g, by
    intro x
    induction x using split <;>
      intro y <;> induction y using split <;>
      intro e <;> simp only [either_l, either_r]
    · exact mono f e
    · exact h _ _
    · exact (not_lt_of_ge e (left_lt_right ..)).elim
    · rename_i x y
      have e' : i.len+1+x.val ≤ i.len+1+y.val := e
      exact mono g (Nat.add_le_add_iff_left.mp e')⟩

lemma pair_l : l i j ≫ pair f g h = f := ext (either_l f g)

lemma pair_r : r i j ≫ pair f g h = g := ext (either_r f g)

end

def joinMap (f : i ⟶ i') (g : j ⟶ j') :
    join i j ⟶ join i' j' :=
  pair (f ≫ l i' j') (g ≫ r i' j') (fun _ _ => (left_lt_right ..).le)

@[reassoc]
lemma l_join (f : i ⟶ i') (g : j ⟶ j') :
    l i j ≫ joinMap f g = f ≫ l i' j' := pair_l ..

@[reassoc]
lemma r_join (f : i ⟶ i') (g : j ⟶ j') :
    r i j ≫ joinMap f g = g ≫ r i' j' := pair_r ..

lemma join_id (i j) : joinMap (𝟙 i) (𝟙 j) = 𝟙 _ := by
  apply OrdinalSum.doubleGenerator <;> simp [l_join, r_join]

lemma join_comp {i'' j''} (f : i ⟶ i') (g : j ⟶ j')
    (a : i' ⟶ i'') (b : j' ⟶ j'') :
    joinMap f g ≫ joinMap a b = joinMap (f ≫ a) (g ≫ b) := by
  apply OrdinalSum.doubleGenerator <;> simp [l_join_assoc, r_join_assoc, l_join, r_join]

variable {a b : i ⟶ j} (h : ∀ x, pos a x ≤ pos b x)

def interpolate (t : i ⟶ ⦋1⦌) : i ⟶ j :=
  Hom.mk ⟨fun x => if pos t x = 0 then pos a x else pos b x, by
    intro x y e
    dsimp only
    split_ifs with u v v
    · exact mono a e
    · exact (mono a e).trans (h y)
    · exact False.elim (u (le_antisymm ((mono t e).trans v.le) (Fin.zero_le _)))
    · exact mono b e⟩

lemma interpolate_apply (t x) :
    pos (interpolate h t) x = if pos t x = 0 then pos a x else pos b x := rfl

lemma interpolate_zero : interpolate h (constantEndpoint i 0) = a :=
  ext fun _ => by rw [interpolate_apply, ite_eq_left]; rfl

lemma interpolate_one : interpolate h (constantEndpoint i 1) = b :=
  ext fun _ => by rw [interpolate_apply, ite_eq_right]; exact (show (1 : Fin 2) ≠ 0 from by decide)

lemma interpolate_natural {a' b' : i' ⟶ j'} {h' : ∀ x, pos a' x ≤ pos b' x}
    (f : i ⟶ i') (g : j ⟶ j')
    (ha : a ≫ g = f ≫ a') (hb : b ≫ g = f ≫ b') (t) :
    interpolate h (f ≫ t) ≫ g = f ≫ interpolate h' t := by
  apply ext
  intro x
  rw [pos_comp, pos_comp, interpolate_apply, interpolate_apply, pos_comp]
  split
  · exact congrArg (fun u => pos u x) ha
  · exact congrArg (fun u => pos u x) hb

end OrdinalSum
end

noncomputable section

namespace OrdinalSum

open _root_.CategoryTheory Category SimplexCategory Opposite Simplicial

set_option backward.isDefEq.respectTransparency false

variable {i i' j j' k : SimplexCategory}

namespace First

def last (i j : SimplexCategory) : j ⟶ i := SimplexCategory.const _ _ (Fin.last _)

def retract (i j) : join i j ⟶ i :=
  pair (𝟙 _) (last i j) (fun x _ => Fin.le_last x)

lemma l_retract : l i j ≫ First.retract i j = 𝟙 _ := pair_l ..

lemma r_retract : r i j ≫ First.retract i j = last i j := pair_r ..

lemma order (i j) (x) : pos (last i j ≫ l i j) x ≤ pos (r i j) x :=
  (left_lt_right ..).le

def homotopy (i) (t : j ⟶ ⦋1⦌) : join i j ⟶ join i j :=
  pair (l i j) (interpolate (order i j) t) (fun x y => by
    rw [interpolate_apply]
    split
    · exact mono (l i j) (Fin.le_last x)
    · exact (left_lt_right ..).le)

lemma l_homotopy (t) : l i j ≫ homotopy i t = l i j := pair_l ..

lemma r_homotopy (t) : r i j ≫ homotopy i t = interpolate (order i j) t := pair_r ..

lemma homotopy_zero (i j) : homotopy i (constantEndpoint j 0) = First.retract i j ≫ l i j := by
  apply OrdinalSum.doubleGenerator
  · rw [l_homotopy, ← assoc, l_retract, id_comp]
  · rw [r_homotopy, interpolate_zero, ← assoc, r_retract]

lemma homotopy_one (i j) : homotopy i (constantEndpoint j 1) = 𝟙 _ := by
  apply OrdinalSum.doubleGenerator
  · rw [l_homotopy, comp_id]
  · rw [r_homotopy, interpolate_one, comp_id]

lemma retract_nat (i) (g : j ⟶ j') :
    joinMap (𝟙 i) g ≫ First.retract i j' = First.retract i j := by
  apply OrdinalSum.doubleGenerator
  · rw [l_join_assoc, l_retract, l_retract, id_comp]
  · rw [r_join_assoc, r_retract, r_retract]; rfl

lemma homotopy_nat (i) (g : j ⟶ j') (t) :
    homotopy i (g ≫ t) ≫ joinMap (𝟙 i) g = joinMap (𝟙 i) g ≫ homotopy i t := by
  apply OrdinalSum.doubleGenerator
  · rw [l_join_assoc, ← assoc (l i j), l_homotopy, l_join, l_homotopy]
  · rw [r_join_assoc, ← assoc (r i j), r_homotopy, r_homotopy]
    apply interpolate_natural _ _ _ _ (r_join ..)
    rw [assoc, l_join, id_comp, ← assoc g]; rfl

end First

namespace Second

def first (j i : SimplexCategory) : i ⟶ j := SimplexCategory.const _ _ 0

def retract (j i) : join i j ⟶ j :=
  pair (first j i) (𝟙 _) (fun _ y => Fin.zero_le y)

lemma l_retract : l i j ≫ Second.retract j i = first j i := pair_l ..

lemma r_retract : r i j ≫ Second.retract j i = 𝟙 _ := pair_r ..

lemma order (j i) (x) : pos (l i j) x ≤ pos (first j i ≫ r i j) x :=
  (left_lt_right ..).le

def homotopy (j) (t : i ⟶ ⦋1⦌) : join i j ⟶ join i j :=
  pair (interpolate (order j i) t) (r i j) (fun x y => by
    rw [interpolate_apply]
    split
    · exact (left_lt_right ..).le
    · exact mono (r i j) (Fin.zero_le y))

lemma l_homotopy (t) : l i j ≫ homotopy j t = interpolate (order j i) t := pair_l ..

lemma r_homotopy (t) : r i j ≫ homotopy j t = r i j := pair_r ..

lemma homotopy_zero (j i) : homotopy j (constantEndpoint i 0) = 𝟙 _ := by
  apply OrdinalSum.doubleGenerator
  · rw [l_homotopy, interpolate_zero, comp_id]
  · rw [r_homotopy, comp_id]

lemma homotopy_one (j i) : homotopy j (constantEndpoint i 1) = Second.retract j i ≫ r i j := by
  apply OrdinalSum.doubleGenerator
  · rw [l_homotopy, interpolate_one, ← assoc, l_retract]
  · rw [r_homotopy, ← assoc, r_retract, id_comp]

lemma retract_nat (j) (f : i ⟶ i') :
    joinMap f (𝟙 j) ≫ Second.retract j i' = Second.retract j i := by
  apply OrdinalSum.doubleGenerator
  · rw [l_join_assoc, l_retract, l_retract]; rfl
  · rw [r_join_assoc, r_retract, r_retract, id_comp]

lemma homotopy_nat (j) (f : i ⟶ i') (t) :
    homotopy j (f ≫ t) ≫ joinMap f (𝟙 j) = joinMap f (𝟙 j) ≫ homotopy j t := by
  apply OrdinalSum.doubleGenerator
  · rw [l_join_assoc, ← assoc (l i j), l_homotopy, l_homotopy]
    apply interpolate_natural _ _ _ (l_join ..)
    rw [assoc, r_join, id_comp, ← assoc f]; rfl
  · rw [r_join_assoc, ← assoc (r i j), r_homotopy, r_join, r_homotopy]

end Second
end OrdinalSum
end

noncomputable section

namespace Decalage

open _root_.CategoryTheory Category Opposite OrdinalSum

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]
variable (X : SimplexOp ⥤ C)

def row (i : SimplexCategory) : SimplexOp ⥤ C where
  obj j := X.obj (op (join i j.unop))
  map g := X.map (joinMap (𝟙 i) g.unop).op
  map_id j := by rw [unop_id,join_id,op_id,X.map_id]
  map_comp g h := by
    rw [← X.map_comp, ← op_comp, join_comp, id_comp, unop_comp]

def decalage : SimplexOp ⥤ SimplexOp ⥤ C where
  obj i := row X i.unop
  map f :=
    { app := fun _ => X.map (joinMap f.unop (𝟙 _)).op
      naturality := fun _ _ g => by
        dsimp only [row]
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, join_comp, join_comp]
        simp only [id_comp, comp_id] }
  map_id i := NatTrans.ext (funext fun j => by
    dsimp; rw [join_id, op_id, X.map_id]; rfl)
  map_comp f g := NatTrans.ext (funext fun j => by
    dsimp
    rw [← X.map_comp, ← op_comp, join_comp, id_comp])

def firstProjection : decalage X ⟶ constSecond X where
  app i :=
    { app := fun j => X.map (l i.unop j.unop).op
      naturality := fun _ _ g => by
        change X.map _ ≫ X.map _ = X.map _ ≫ 𝟙 _
        rw [← X.map_comp, ← op_comp, l_join, id_comp, comp_id] }
  naturality _ _ f := NatTrans.ext (funext fun j => by
    change X.map _ ≫ X.map _ = X.map _ ≫ X.map f
    rw [← X.map_comp, ← X.map_comp, ← op_comp, l_join, op_comp, Quiver.Hom.op_unop])

def secondProjection : decalage X ⟶ constFirst X where
  app i :=
    { app := fun j => X.map (r i.unop j.unop).op
      naturality := fun _ _ g => by
        change X.map _ ≫ X.map _ = X.map _ ≫ X.map g
        rw [← X.map_comp, ← X.map_comp, ← op_comp, r_join, op_comp, Quiver.Hom.op_unop] }
  naturality _ _ f := NatTrans.ext (funext fun j => by
    change X.map _ ≫ X.map _ = X.map _ ≫ 𝟙 _
    rw [← X.map_comp, ← op_comp, r_join, id_comp, comp_id])

def flippedSecondProjection :
    (decalage X).flip ⟶ constSecond X :=
  (flipFunctor _ _ _).map (secondProjection X)

open OrdinalSum.First in
def firstHomotopy (i : SimplexOp) : IntervalHomotopy ((decalage X).obj i) ((decalage X).obj i) where
  atTime t := X.map (homotopy i.unop t).op
  nat g t := by
    change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, Quiver.Hom.unop_op, homotopy_nat]

open OrdinalSum.First in
lemma deformationRetract_firstProjection (i) : DeformationRetract ((firstProjection X).app i) := by
  let s : (constSecond X).obj i ⟶ (decalage X).obj i :=
    { app := fun j => X.map (First.retract i.unop j.unop).op
      naturality := fun _ _ g => by
        change 𝟙 _ ≫ X.map _ = X.map _ ≫ X.map _
        rw [id_comp, ← X.map_comp, ← op_comp, retract_nat] }
  refine ⟨s, NatTrans.ext (funext fun j => ?_), firstHomotopy X i, 0, 1,
    NatTrans.ext (funext fun j => ?_), NatTrans.ext (funext fun j => ?_)⟩
  · change X.map _ ≫ X.map _ = 𝟙 _
    rw [← X.map_comp, ← op_comp, l_retract, op_id, X.map_id]
  · change X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← op_comp, homotopy_zero]
  · change X.map _ = 𝟙 _
    rw [homotopy_one, op_id, X.map_id]

open OrdinalSum.Second in
def secondHomotopy (i : SimplexOp) :
    IntervalHomotopy ((decalage X).flip.obj i) ((decalage X).flip.obj i) where
  atTime t := X.map (Second.homotopy i.unop t).op
  nat g t := by
    change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, Quiver.Hom.unop_op, Second.homotopy_nat]

open OrdinalSum.Second in
lemma deformationRetract_secondProjection (i) :
    DeformationRetract ((flippedSecondProjection X).app i) := by
  let s : (constSecond X).obj i ⟶ (decalage X).flip.obj i :=
    { app := fun j => X.map (Second.retract i.unop j.unop).op
      naturality := fun _ _ g => by
        change 𝟙 _ ≫ X.map _ = X.map _ ≫ X.map _
        rw [id_comp, ← X.map_comp, ← op_comp, Second.retract_nat] }
  refine ⟨s, NatTrans.ext (funext fun j => ?_), secondHomotopy X i, 1, 0,
    NatTrans.ext (funext fun j => ?_), NatTrans.ext (funext fun j => ?_)⟩
  · change X.map _ ≫ X.map _ = 𝟙 _
    rw [← X.map_comp, ← op_comp, Second.r_retract, op_id, X.map_id]
  · change X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← op_comp, Second.homotopy_one]
  · change X.map _ = 𝟙 _
    rw [Second.homotopy_zero, op_id, X.map_id]

end Decalage
end

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open Functor.LaxMonoidal Decalage

variable {X X' Y Y' : SimplexOp ⥤ Cochain}

attribute [local irreducible] realize

lemma weakEq_μ_nat (f : X ⟶ X') (g : Y ⟶ Y') (hf : WeakEq f) (hg : WeakEq g) :
    WeakEq (μ realize X Y) ↔ WeakEq (μ realize X' Y') := by
  have h : WeakEq (f ⊗ₘ g) := fun i => WeakEq.tensor (hf i) (hg i)
  rw [← WeakEq.left (homotopical_realize h), ← μ_natural,
    WeakEq.right (WeakEq.tensor (homotopical_realize hf) (homotopical_realize hg))]

lemma weakEq_μ_deformationRetract {A : Cochain} {f : X ⟶ constDiagram.obj A}
    (hf : DeformationRetract f)
    (Y : SimplexOp ⥤ Cochain) :
    WeakEq (μ realize X Y) := by
  rw [← WeakEq.left (deformationRetract_weakEq (hf.whisker Y)), ← μ_natural_left]
  exact WeakEq.comp ((deformationRetract_weakEq hf).whiskerRight _) (WeakEq.iso _)

lemma iteratedRealization_iff (A B : SimplexOp ⥤ SimplexOp ⥤ Cochain)
    (h : ∀ i, WeakEq (μ realize (A.obj i) (B.obj i))) :
    WeakEq (μ (iteratedRealization realize) A B) ↔ WeakEq (μ realize (A ⋙ realize) (B ⋙ realize)) :=
  WeakEq.left (homotopical_realize (show WeakEq (μ (realizeRows realize) A B) from h))

lemma iteratedRealization_flip (A B : SimplexOp ⥤ SimplexOp ⥤ Cochain) :
    WeakEq (μ (iteratedRealization realize) A B) ↔ WeakEq
      (μ (iteratedRealization realize) A.flip B.flip) := by
  rw [← WeakEq.left (WeakEq.iso (interchange.switch.app _)),
    multiplicative, WeakEq.right (WeakEq.iso _)]

def firstAugmentation (X) : decalage X ⋙ realize ⟶ X :=
  (realizeRows realize).map (firstProjection X) ≫ Functor.whiskerLeft X constAug

lemma firstAugmentation_weakEq (X) : WeakEq (firstAugmentation X) :=
  fun i => WeakEq.comp (deformationRetract_weakEq (deformationRetract_firstProjection X i))
    (WeakEq.iso (constAug.app _))

lemma iteratedRealization_recover (X Y : SimplexOp ⥤ Cochain) :
    WeakEq (μ (iteratedRealization realize) (decalage X) (constSecond Y)) ↔
      WeakEq (μ realize X Y) := by
  refine (iteratedRealization_iff (decalage X) (constSecond Y) (fun i =>
    WeakEq.iso (μ realize ((decalage X).obj i) (constDiagram.obj (Y.obj i))))).trans ?_
  exact weakEq_μ_nat (firstAugmentation X) (Functor.whiskerLeft Y constAug)
    (firstAugmentation_weakEq X) (WeakEq.iso _)

lemma iteratedRealization_column (X Y : SimplexOp ⥤ Cochain) :
    WeakEq (μ (iteratedRealization realize) (decalage X).flip (constFirst Y)) := by
  refine (iteratedRealization_iff (decalage X).flip (constFirst Y) (fun i =>
    weakEq_μ_deformationRetract (A := X.obj i) (deformationRetract_secondProjection X i) Y)).mpr ?_
  exact (weakEq_μ_nat (𝟙 ((decalage X).flip ⋙ realize)) (constantComparison realize Y) (WeakEq.id _)
      (WeakEq.iso _)).mpr
    (WeakEq.iso (μ realize ((decalage X).flip ⋙ realize) (constDiagram.obj (realize.obj Y))))

theorem weakEq_μ (X Y : SimplexOp ⥤ Cochain) : WeakEq (μ realize X Y) :=
  (iteratedRealization_recover X Y).mp ((iteratedRealization_flip _ _).mpr
      (iteratedRealization_column X Y))

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! The universal derived cocone, via the décalage span. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category Decalage
local notation "flat" => Functor.const SimplexOp

variable {C : Type*} [Category* C] [Relative C]
variable {T : (SimplexOp ⥤ C) ⥤ C}
variable {X Y : SimplexOp ⥤ C}

namespace Interchange

variable (d : Interchange T)

noncomputable def backward (X : SimplexOp ⥤ C) : decalage X ⋙ T ⟶ X :=
  Functor.whiskerRight (firstProjection X) T ≫ Functor.whiskerLeft X d.base

noncomputable def forward (T : (SimplexOp ⥤ C) ⥤ C) (X : SimplexOp ⥤ C) :
    decalage X ⋙ T ⟶ (flat).obj (T.obj X) :=
  Functor.whiskerRight (secondProjection X) T ≫ constantComparison T X

structure HomotopyInvariant (_d : Interchange T) : Prop where
  homotopical : Homotopical T
  deformationRetract {U V} {f : U ⟶ V} : DeformationRetract f → WeakEq (T.map f)

namespace HomotopyInvariant

variable {d} (h : d.HomotopyInvariant)

include h in
lemma weakEq_backward (X : SimplexOp ⥤ C) : WeakEq (d.backward X) :=
  fun i => WeakEq.comp (h.deformationRetract (deformationRetract_firstProjection X i))
    (WeakEq.iso (d.base.app (X.obj i)))

include h in
lemma weakEq_forward (X : SimplexOp ⥤ C) : WeakEq (T.map (forward T X)) := by
  rw [forward, T.map_comp]
  refine WeakEq.comp ?_ (WeakEq.iso _)
  change WeakEq ((iteratedRealization T).map (secondProjection X))
  rw [← (WeakEq.iso (d.switch.app _)).left, d.switch.naturality]
  exact WeakEq.comp (WeakEq.iso _) <|
    h.homotopical (f := (realizeRows T).map (flippedSecondProjection X)) (fun i => h.deformationRetract (deformationRetract_secondProjection X i))

/-- Derived universal cocone. -/
noncomputable def derivedCocone (X : SimplexOp ⥤ C) : DerivedHom X ((flat).obj (T.obj X)) :=
  (h.weakEq_backward X).isoHo.inv ≫ ho (forward T X)

instance (X : SimplexOp ⥤ C) : IsIso (h.homotopical.map (h.derivedCocone X)) := by
  rw [derivedCocone, h.homotopical.map_comp, h.homotopical.map_ho]
  have := (h.weakEq_forward X).isIso
  have : IsIso (h.homotopical.map (h.weakEq_backward X).isoHo.inv) :=
    h.homotopical.hoAction.isIso (h.weakEq_backward X).isoHo.inv
  infer_instance

end HomotopyInvariant
end Interchange

end

noncomputable section

open _root_.CategoryTheory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat Chains Simplicial
  Opposite

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]
variable {X Y : SimplexOp ⥤ C}

open SimplexCategory

def IntervalHomotopy.reverse (s : IntervalHomotopy X Y) :
    IntervalHomotopy (rev.op ⋙ X) (rev.op ⋙ Y) where
  atTime t := s.atTime (rev.map t)
  nat f t := by
    rw [rev.map_comp]
    exact s.nat _ _

lemma IntervalHomotopy.tip_reverse (s : IntervalHomotopy X Y) (a : Fin 2) :
    s.reverse.endpoint a.rev = Functor.whiskerLeft rev.op (s.endpoint a) := by
  apply NatTrans.ext
  funext i
  change s.atTime (rev.map (constantEndpoint i.unop a.rev)) =
    s.atTime (constantEndpoint (rev.obj i.unop) a)
  have h : rev.map (constantEndpoint i.unop a.rev) = constantEndpoint (rev.obj i.unop) a := by
    ext j
    exact congrArg Fin.val (Fin.rev_rev a)
  rw [h]

lemma DeformationRetract.reverse {f : X ⟶ Y} (h : DeformationRetract f) :
    DeformationRetract (Functor.whiskerLeft rev.op f) := by
  obtain ⟨r, e, s, a, b, start, last⟩ := h
  exact ⟨Functor.whiskerLeft rev.op r,
    congrArg (Functor.whiskerLeft rev.op) e,
    s.reverse,a.rev,b.rev,by rw [s.tip_reverse,start]; rfl,
    by rw [s.tip_reverse,last]; rfl⟩

end

end OAI.CategoryTheory.DG.SimplicialTotal
