module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Decor

/-!
# Coefficient rooms

Six rooms for the finite maneuver (one per block). Each room has:

* desired output values in a preadditive P,
* an abelian envelope H with fully faithful embedding P → H,
* optional extra structure (action/decoration) C with forgetful C → H.

This abstracts properties of the concrete realization via observations
𝒜 ↦ Obj(𝒜) and Day products.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

universe u v k l r s

structure Room where
  P : Type u
  [catP : Category.{v} P]
  [addP : Preadditive P]
  H : Type k
  [catH : Category.{l} H]
  [abH : Abelian H]
  [cops : HasCoproducts.{0} H]
  [ab4 : AB4OfSize.{0} H]
  rep : P ⥤ H
  [rep_add : rep.Additive]
  [rep_full : rep.Full]
  [rep_faith : rep.Faithful]
  [proj_rep : ∀ x, Projective (rep.obj x)]
  C : Type r
  [catC : Category.{s} C]
  [abC : Abelian C]
  O : C ⥤ H
  [O_add : O.Additive]
  [O_left : PreservesFiniteLimits O]
  [O_right : PreservesFiniteColimits O]
  [O_faith : O.Faithful]
  [O_reflects : O.ReflectsIsomorphisms]
  soft : H → Prop
  soft_rep {x} : rep.essImage x → soft x
  Mild : CochainComplex H ℤ → Prop
  lower {X} : Mild X → CochainLower X
  soft_term {X} : Mild X → ∀ i, soft (X.X i)
  mild_rep {X : CochainComplex H ℤ} [CochainLower X] :
    (∀ i, rep.essImage (X.X i)) → Mild X
  mild_zero {X} : IsZero X → Mild X
  mild_middle {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsSES f g → Mild X → Mild Z → Mild Y
  mild_right {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsSES f g → Mild X → Mild Y → Mild Z

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {A B D : Room.{u,v,k,l,r,s}}

namespace Room

attribute [instance] catP addP catH abH cops ab4 rep_add rep_full rep_faith proj_rep
  catC abC O_add O_left O_right O_faith O_reflects

variable (A)

abbrev Ch := CochainComplex A.C ℤ
abbrev View := CochainComplex A.H ℤ
abbrev see : A.Ch ⥤ A.View := cc A.O

lemma projective {x} (h : A.rep.essImage x) : Projective x := by
  obtain ⟨y,⟨e⟩⟩ := h
  exact Projective.of_iso e inferInstance

abbrev temp : Temper A.Ch where
  good X := A.Mild (A.see.obj X)
  null h := A.mild_zero (A.see.map_isZero h)
  middle h := A.mild_middle (h.map A.see)

end Room

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A join of two rooms. -/
structure Merge (T : Type*) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (A B D : Room.{u,v,k,l,r,s}) extends Forker T where
  μ : BiAdd A.P B.P D.P
  F : BiAdd A.H B.H D.H
  exactLeft {x} : A.soft x → IsExactFunctor (F.left x)
  exactRight {y} : B.soft y → IsExactFunctor (F.right y)
  cmp : μ.Compare F A.rep B.rep D.rep

namespace Merge
variable (m : Merge T A B D)

def flip : Merge T B A D where
  toForker := m.toForker.flip
  μ := m.μ.flip
  F := m.F.flip
  exactLeft := m.exactRight
  exactRight := m.exactLeft
  cmp :=
    { app := fun y x => m.cmp.app x y
      naturality := fun g f => m.cmp.naturality f g }

lemma rep_product {x y} (hx : A.rep.essImage x) (hy : B.rep.essImage y) :
    D.rep.essImage (m.F.obj x y) := by
  obtain ⟨a,⟨e⟩⟩ := hx
  obtain ⟨b,⟨f⟩⟩ := hy
  exact ⟨m.μ.obj a b, ⟨(m.cmp.app a b).symm ≪≫ m.F.iso e f⟩⟩

lemma flat₁ {X} (h : A.Mild X) : m.F.Flat₁ X :=
  fun i => m.exactLeft (A.soft_term h i)

lemma flat₂ {Y} (h : B.Mild Y) : m.F.Flat₂ Y :=
  fun i => m.exactRight (B.soft_term h i)

end Merge

variable (T A B D) in
/-- View a join in either orientation, keeping original box ordering
as `outer`. -/
structure Socket extends Merge T A B D where
  outer : BiAdd A.View B.View D.View
  left {X} : A.Mild X → IsExactFunctor (outer.left X)
  right {Y} : B.Mild Y → IsExactFunctor (outer.right Y)
  reorder (X Y) [CochainLower X] [CochainLower Y] : F.box X Y ≅ outer.obj X Y
  naturality {X X' Y Y'} [CochainLower X] [CochainLower X']
    [CochainLower Y] [CochainLower Y'] (x : X ⟶ X') (y : Y ⟶ Y') :
    F.boxMap x y ≫ (reorder X' Y').hom = (reorder X Y).hom ≫ outer.map x y

attribute [reassoc] Socket.naturality

namespace Merge
variable (m : Merge T A B D)

abbrev forward : Socket T A B D where
  toMerge := m
  outer := m.F.boxAll
  left h := m.F.boxAll_left_exact (m.flat₁ h)
  right h := m.F.boxAll_right_exact (m.flat₂ h)
  reorder _ _ _ _ := Iso.refl _
  naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

abbrev rev : Socket T B A D where
  toMerge := m.flip
  outer := m.F.boxAll.flip
  left h := m.forward.right h
  right h := m.forward.left h
  reorder Y X _ _ := (m.F.boxFlip X Y).symm
  naturality y x := m.F.flip.boxFlip_nat y x

end Merge


namespace Socket
variable (m : Socket T A B D)

def native : BiAdd A.Ch B.Ch D.View where
  obj X Y := m.outer.obj (A.see.obj X) (B.see.obj Y)
  map x y := m.outer.map (A.see.map x) (B.see.map y)
  map_id _ _ := by simp
  map_comp _ _ _ _ := by simp [BiAdd.map_comp]
  map_add₁ _ _ _ := by simp [BiAdd.map_add₁]
  map_add₂ _ _ _ := by simp [BiAdd.map_add₂]

lemma native_left {X} (h : A.temp.good X) : IsExactFunctor (m.native.left X) := by
  apply IsExactFunctor.of_ses
  intro _ _ _ f g e
  change IsSES (m.outer.map (A.see.map (𝟙 X)) (B.see.map f))
    (m.outer.map (A.see.map (𝟙 X)) (B.see.map g))
  rw [A.see.map_id]
  exact (m.left h).ses (e.map B.see)

lemma native_right {Y} (h : B.temp.good Y) : IsExactFunctor (m.native.right Y) := by
  apply IsExactFunctor.of_ses
  intro _ _ _ f g e
  change IsSES (m.outer.map (A.see.map f) (B.see.map (𝟙 Y)))
    (m.outer.map (A.see.map g) (B.see.map (𝟙 Y)))
  rw [B.see.map_id]
  exact (m.right h).ses (e.map A.see)

abbrev split : Split T A.Ch B.Ch D.Ch D.View where
  toForker := m.toForker
  F := m.native
  H := D.see
  lim := inferInstance
  colim := inferInstance
  U := A.temp
  V := B.temp
  exact₁ := m.native_right
  exact₂ := m.native_left

variable {X X' : T ⥤ A.Ch} {Y Y' : T ⥤ B.Ch} {Z Z' : T ⥤ D.Ch}
  {t x y z : T}

/-- Type annotation on iso at a spot. -/
abbrev raw (e : m.split.Expo X Y Z) (s : m.Spot t x y z) :
    m.outer.obj (A.see.obj (X.obj x)) (B.see.obj (Y.obj y)) ≅ D.see.obj (Z.obj z) :=
  e.spot s

variable {e : m.split.Expo X Y Z}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

@[reassoc]
lemma raw_nat {t' x' y' z'} (e : m.split.Expo X Y Z)
    (s : m.Spot t x y z) (s' : m.Spot t' x' y' z') (h : t ≤ t')
    (i : x ⟶ x') (j : y ⟶ y') (k : z ⟶ z') :
    m.outer.map (A.see.map (X.map i)) (B.see.map (Y.map j)) ≫ (m.raw e s').hom =
      (m.raw e s).hom ≫ D.see.map (Z.map k) :=
  e.spot_naturality s s' h i j k

@[reassoc]
lemma raw_square {d : m.split.Expo X' Y' Z'}
    (l : e.Square d f g h) (s : m.Spot t x y z) :
    m.outer.map (A.see.map (f.app x)) (B.see.map (g.app y)) ≫ (m.raw d s).hom =
      (m.raw e s).hom ≫ D.see.map (h.app z) :=
  l.spot s


@[reassoc]
lemma raw_leg {d : m.split.Expo X' Y Z'}
    (l : e.Leg d f h) (s : m.Spot t x y z) :
    m.outer.map (A.see.map (f.app x)) (𝟙 _) ≫ (m.raw d s).hom =
      (m.raw e s).hom ≫ D.see.map (h.app z) := by
  rw [← B.see.map_id]
  exact m.raw_square l s

@[reassoc]
lemma raw_leg₂ {d : m.split.Expo X Y' Z'}
    (l : e.flip.Leg d.flip g h) (s : m.Spot t x y z) :
    m.outer.map (𝟙 _) (B.see.map (g.app y)) ≫ (m.raw d s).hom =
      (m.raw e s).hom ≫ D.see.map (h.app z) := by
  have l' : e.Square d (𝟙 _) g h := l
  rw [← A.see.map_id]
  exact m.raw_square l' s

variable [CochainLower (A.see.obj (X.obj x))] [CochainLower (B.see.obj (Y.obj y))]

/-- Reorder a product comparison for bounded factors. -/
def boxAt (e : m.split.Expo X Y Z) (s : m.Spot t x y z) :
    m.F.box (A.see.obj (X.obj x)) (B.see.obj (Y.obj y)) ≅ D.see.obj (Z.obj z) :=
  m.reorder _ _ ≪≫ m.raw e s

variable [CochainLower (A.see.obj (X'.obj x))] [CochainLower (B.see.obj (Y'.obj y))]

@[reassoc]
lemma boxAt_square {d : m.split.Expo X' Y' Z'}
    (l : e.Square d f g h) (s : m.Spot t x y z) :
    m.F.boxMap (A.see.map (f.app x)) (B.see.map (g.app y)) ≫ (m.boxAt d s).hom =
      (m.boxAt e s).hom ≫ D.see.map (h.app z) := by
  simp only [boxAt, Iso.trans_hom, naturality_assoc, raw_square m l, Category.assoc]

@[reassoc]
lemma boxAt_leg {d : m.split.Expo X' Y Z'}
    (l : e.Leg d f h) (s : m.Spot t x y z) :
    m.F.boxMap (A.see.map (f.app x)) (𝟙 _) ≫ (m.boxAt d s).hom =
      (m.boxAt e s).hom ≫ D.see.map (h.app z) := by
  rw [← B.see.map_id]
  exact m.boxAt_square l s

@[reassoc]
lemma boxAt_leg₂ {d : m.split.Expo X Y' Z'}
    (l : e.flip.Leg d.flip g h) (s : m.Spot t x y z) :
    m.F.boxMap (𝟙 _) (B.see.map (g.app y)) ≫ (m.boxAt d s).hom =
      (m.boxAt e s).hom ≫ D.see.map (h.app z) := by
  rw [← A.see.map_id]
  exact m.boxAt_square (show e.Square d (𝟙 _) g h from l) s

end Socket


namespace Merge
variable (m : Merge T A B D)

abbrev split := m.forward.split

lemma rev_split : m.rev.split = m.split.flip := rfl

variable {X : T ⥤ A.Ch} {Y : T ⥤ B.Ch} {Z : T ⥤ D.Ch} {t x y z : T}

/-- Product identification (unbounded). -/
abbrev stamp (e : m.split.Expo X Y Z) (s : m.Spot t x y z) :
    m.F.boxAll.obj (A.see.obj (X.obj x)) (B.see.obj (Y.obj y)) ≅ D.see.obj (Z.obj z) :=
  m.forward.raw e s

variable [CochainLower (A.see.obj (X.obj x))] [CochainLower (B.see.obj (Y.obj y))]

lemma boxAt_stamp (e : m.split.Expo X Y Z) (s : m.Spot t x y z) :
    (m.forward.boxAt e s).hom = (m.stamp e s).hom := Category.id_comp _

lemma boxAt_rev (e : m.split.Expo X Y Z) (s : m.Spot t x y z) :
    (m.rev.boxAt e.flip s.flip).hom = (m.F.boxFlip _ _).inv ≫ (m.stamp e s).hom :=
  rfl

end Merge

end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
