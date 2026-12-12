import OAI.CategoryTheory.HorizontalBar.BarAlgebra
import OAI.Tactic.MonoidalDiagram.Rewrite

/-!
The cuts of a horizontal bar diagram split each simplicial degree across the two input bimodules.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory Limits DG
namespace Whiskering
scoped infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
scoped infixl:81 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight
end Whiskering
open scoped Whiskering

variable {A B C : BarAlgebra}

/-- Cut projections exhibiting Y as a simplicial bar. -/
structure BarPresentation (M : Bimodule A B) (N : Bimodule B.rev C)
    (Y : SimplexCategoryᵒᵖ ⥤ Bimodule A C) where
  cut {n : ℕ} (l r i j : ℕ) (h : i+j=n) :
    (Y.obj (simplex n)).obj l r ⟶ M.obj l i ⊗ N.obj j r
  weakEq {n : ℕ} (l r i j : ℕ) (h : i+j=n) : WeakEq (cut l r i j h)
  match_cut {n : ℕ} (l r i t j a b : ℕ)
      (ha : i+t=a) (hb : j+t=b) (h : a+j=n) (k : i+b=n) :
    cut l r a j h ≫ ((M.rightAction l).split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom) =
      cut l r i b k ≫ (_ ◁ₘ ((N.leftAction r).split j t hb ≫ (β_ _ _).hom))
  move (l r : ℕ) {n m i j i' j' : ℕ}
      {f : SimplexMap n m} {p : LastPreserving i i'} {q : LastPreserving j j'}
      (s : f.Twins p q) :
    (Y.map f.toHom).app l r ≫ cut l r i' j' s.tgt =
      cut l r i j s.src ≫ ((M.rightAction l).act p ⊗ₘ (N.leftAction r).act q)
  actL {l l' n : ℕ} (f : LastPreserving l l') (r i j : ℕ) (h : i+j=n) :
    ((Y.obj (simplex n)).leftAction r).act f ≫ cut l' r i j h =
      cut l r i j h ≫ (M.leftAction i).act f ▷ₘ _
  actR {r r' n : ℕ} (f : LastPreserving r r') (l i j : ℕ) (h : i+j=n) :
    ((Y.obj (simplex n)).rightAction l).act f ≫ cut l r' i j h =
      cut l r i j h ≫ _ ◁ₘ (N.rightAction j).act f
  splitL {n l : ℕ} (l₁ l₂ r i j : ℕ) (hl : l₁+l₂=l) (h : i+j=n) :
    ((Y.obj (simplex n)).leftAction r).split l₁ l₂ hl ≫ cut l₁ r i j h ▷ₘ _ =
      cut l r i j h ≫ (M.leftAction i).split l₁ l₂ hl ▷ₘ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv
  splitR {n r : ℕ} (l r₁ r₂ i j : ℕ) (hr : r₁+r₂=r) (h : i+j=n) :
    ((Y.obj (simplex n)).rightAction l).split r₁ r₂ hr ≫ cut l r₁ i j h ▷ₘ _ =
      cut l r i j h ≫ _ ◁ₘ (N.rightAction j).split r₁ r₂ hr ≫ (α_ _ _ _).inv

namespace BarPresentation

variable {M : Bimodule A B} {N : Bimodule B.rev C}
  {Y : SimplexCategoryᵒᵖ ⥤ Bimodule A C}

def Universal (g : BarPresentation M N Y) : Prop :=
  ∀ (F : BigradedDG.Morita.DGAlgebra ⥤ BigradedDG.Morita.DGAlgebra) [PreservesFiniteLimits F]
    (n l r : ℕ) (Z : BigradedDG.Morita.DGAlgebra)
    (c : ∀ (i j : ℕ), i+j=n → (Z ⟶ F.obj (M.obj l i ⊗ N.obj j r))),

    (∀ (i t j a b : ℕ)
      (ha : i+t=a) (hb : j+t=b) (h : a+j=n) (k : i+b=n),
        c a j h ≫ F.map ((M.rightAction l).split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom) =
        c i b k ≫ F.map (_ ◁ₘ ((N.leftAction r).split j t hb ≫ (β_ _ _).hom))) →
    ∃! u : Z ⟶ F.obj ((Y.obj (simplex n)).obj l r),
      ∀ (i j : ℕ) (h : i+j=n), u ≫ F.map (g.cut l r i j h) = c i j h

end BarPresentation

/-- Restriction along f. -/
structure RightRestrictionModel (M : Bimodule A B) (f : C ⟶ B) where
  bimodule : Bimodule A C
  proj : bimodule.HomOver M (𝟙 _) f
  vertex_weakEq : WeakEq (proj.app 0 0)
  lifts {D E : BarAlgebra} (X : Bimodule D E) (a : D ⟶ A) (b : E ⟶ C)
    (g : X.HomOver M a (b ≫ f)) :
    ∃ u : X.HomOver bimodule a b, ∀ l r, u.app l r ≫ proj.app l r = g.app l r

class HasUniversalBars : Prop where
  exists_universalBar {A B C : BarAlgebra} (M : Bimodule A B) (N : Bimodule B.rev C) :
    ∃ Y, ∃ g : BarPresentation M N Y, g.Universal
  nonempty_rightRestriction {A B C : BarAlgebra} (M : Bimodule A B) (f : C ⟶ B) :
    Nonempty (RightRestrictionModel M f)

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

/-! ## The tensor unit is initial -/

universe u v

class InitialUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  unitMap (X : C) : 𝟙_ C ⟶ X
  uniq {X : C} (f g : 𝟙_ C ⟶ X) : f = g

export InitialUnit (unitMap)

instance : InitialUnit BigradedDG.Morita.DGAlgebra where
  unitMap X := DGCat.TensorUnit.point X.toCategory ()
  uniq {X} f g := BigradedDG.Morita.DGAlgebra.hom_ext fun x => by
    let c : ℂ := x
    have h : x = c • ((𝟙_ BigradedDG.Morita.DGAlgebra).id ()) :=
      (@mul_one ℂ _ x).symm
    rw [h, Algebra.BigradedComplex.CochainMap.map_smul, Algebra.BigradedComplex.CochainMap.map_smul]
    exact congrArg _ ((f.map_unit ()).trans (g.map_unit ()).symm)

section Buds
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [InitialUnit C]
  {X Y Z W : C}

lemma unitMap_to (f : X ⟶ Y) : unitMap X ≫ f = unitMap Y := InitialUnit.uniq ..

lemma unitMap_tensor (X Y : C) :
    unitMap (X ⊗ Y) = (λ_ _).inv ≫ (unitMap X ⊗ₘ unitMap Y) := InitialUnit.uniq ..

lemma unitMap_one : unitMap (𝟙_ C) = 𝟙 _ := InitialUnit.uniq ..

def inLeft (X Y : C) : X ⟶ X ⊗ Y :=
  (ρ_ _).inv ≫ _ ◁ₘ unitMap _

def inRight (X Y : C) : Y ⟶ X ⊗ Y :=
  (λ_ _).inv ≫ unitMap _ ▷ₘ _

variable [Relative C] [RelativeTensor C]

omit [RelativeTensor C] in
private lemma ho_unitMap_to {X Y : C} (f : DerivedHom X Y) : ho (unitMap X) ≫ f = ho (unitMap Y) := by
  induction f using DerivedHom.induct with
  | arr g => rw [← ho_comp,unitMap_to]
  | @rev X Y g wg =>
    rw [← unitMap_to g, ho_comp, ← wg.isoHo_hom, assoc, Iso.hom_inv_id, comp_id]
  | comp _ _ hf hg => rw [← assoc,hf,hg]

instance : InitialUnit (Ho C) where
  unitMap X := ho (unitMap X.obj)
  uniq f g := by
    have := (ho_unitMap_to f).trans (ho_unitMap_to g).symm
    change ho (unitMap (𝟙_ C)) ≫ _ = _ at this
    rw [unitMap_one,ho_id,id_comp,id_comp] at this
    exact this

end Buds

section Coat
variable {C : Type u} [Category.{v} C] [Relative C]
    [MonoidalCategory C] [RelativeTensor C] {X Y Z W : C}

theorem ho_tensor (f : X ⟶ Y) (g : Z ⟶ W) :
    ho (f ⊗ₘ g) = ho f ⊗ₘ ho g := (DerivedHom.tensor_ho f g).symm

theorem ho_left (X : C) (g : Y ⟶ Z) :
    ho (X ◁ₘ g) = Ho.of X ◁ₘ ho g := (DerivedHom.left_ho X g).symm

theorem ho_right (f : X ⟶ Y) (Z : C) :
    ho (f ▷ₘ Z) = ho f ▷ₘ Ho.of Z := (DerivedHom.right_ho f Z).symm

theorem ho_assoc_hom (X Y Z : C) :
    ho ((α_ X Y Z).hom) = (α_ (Ho.of X) (Ho.of Y) (Ho.of Z)).hom := rfl

theorem ho_assoc_inv (X Y Z : C) :
    ho ((α_ X Y Z).inv) = (α_ (Ho.of X) (Ho.of Y) (Ho.of Z)).inv := rfl

theorem ho_lu_inv (X : C) :
    ho ((λ_ X).inv) = (λ_ (Ho.of X)).inv := rfl

theorem ho_ru_inv (X : C) :
    ho ((ρ_ X).inv) = (ρ_ (Ho.of X)).inv := rfl

theorem ho_swap_hom [SymmetricCategory C] (X Y : C) :
    ho ((β_ X Y).hom) = (β_ (Ho.of X) (Ho.of Y)).hom := rfl

theorem ho_unitMap [InitialUnit C] (X : C) :
    ho (unitMap X) = unitMap (Ho.of X) := rfl

theorem ho_inLeft [InitialUnit C] (X Y : C) :
    ho (inLeft X Y) = inLeft (Ho.of X) (Ho.of Y) := by
  rw [inLeft, inLeft, ho_comp, ho_ru_inv,ho_left, ho_unitMap]

theorem ho_inRight [InitialUnit C] (X Y : C) :
    ho (inRight X Y) = inRight (Ho.of X) (Ho.of Y) := by
  rw [inRight, inRight, ho_comp, ho_lu_inv,ho_right, ho_unitMap]

theorem ho_tensorμ [SymmetricCategory C] (X Y Z W : C) :
    ho (tensorμ X Y Z W) = tensorμ (Ho.of X) (Ho.of Y) (Ho.of Z) (Ho.of W) := by
  simp only [tensorμ, ho_comp, ho_left, ho_right,
    ho_assoc_hom, ho_assoc_inv, ho_swap_hom]
  rfl

end Coat

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [InitialUnit C] [SymmetricCategory C]
    {X Y Z W : C}

lemma inLeft_to (f : X ⟶ Y) (g : Z ⟶ W) :
    inLeft X Z ≫ (f ⊗ₘ g) = f ≫ inLeft Y W := by
  unfold inLeft
  monoidal_diagram [unitMap_to g]

lemma inRight_to (f : X ⟶ Y) (g : Z ⟶ W) :
    inRight X Z ≫ (f ⊗ₘ g) = g ≫ inRight Y W := by
  unfold inRight
  monoidal_diagram [unitMap_to f]

end

variable {A B C : BarAlgebra}

namespace BarAlgebra.Map

variable (f : A ⟶ B)

theorem unitIso_app : A.unitIso.inv ≫ f.app 0 = B.unitIso.inv :=
  InitialUnit.uniq ..

theorem app_zero : f.app 0 = A.unitIso.hom ≫ B.unitIso.inv := by
  rw [← unitIso_app f, Iso.hom_inv_id_assoc]

theorem weakEq_app (wf : WeakEq f) (n : ℕ) : WeakEq (f.app n) := by
  induction n with
  | zero =>
    rw [app_zero]
    exact (.iso _)
  | succ n ih =>
    apply (B.forward.weakEq n 1 rfl).left.mp
    rw [f.split]
    exact (A.forward.weakEq _ _ _).comp (ih.tensor wf)

lemma id_app (A : BarAlgebra) (n) : (𝟙 A : A ⟶ A).app n = 𝟙 _ := rfl

lemma comp_app (g : B ⟶ C) (n) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

end BarAlgebra.Map

namespace ModuleAction
variable {x y : ℕ → BigradedDG.Morita.DGAlgebra} {M : ModuleAction A x} {N : ModuleAction B y}

namespace RespectsAction
variable {f : A ⟶ B} {u : ∀ i, x i ⟶ y i}
  (p : M.RespectsAction N f u)

include p in
theorem weakEq_app (wf : WeakEq f) (w : WeakEq (u 0)) (n) : WeakEq (u n) := by
  apply (N.weakEq 0 n (Nat.zero_add n)).left.mp
  rw [p.split]
  exact (M.weakEq _ _ _).comp (w.tensor (BarAlgebra.Map.weakEq_app f wf n))

end RespectsAction

section Same
variable {N : ModuleAction A y}

lemma RespectsAction.split' {u : ∀ i, x i ⟶ y i} (p : M.RespectsAction N (𝟙 A) u)
    {n} (i j) (h : i+j=n) :
    u n ≫ N.split i j h = M.split i j h ≫ u i ▷ₘ _ := by
  rw [p.split, BarAlgebra.Map.id_app, tensorHom_id]

theorem RespectsAction.hasUnitLift {u : ∀ i, x i ⟶ y i} (p : M.RespectsAction N (𝟙 A) u)
    (w : M.HasUnitLift) : N.HasUnitLift := by
  obtain ⟨t⟩ := w
  exact ⟨{
    app := fun i => t.app i ≫ u i
    act := fun _ => by rw [←assoc,t.act,assoc,p.act,assoc]
    split := fun i j _ => by
      rw [assoc,p.split',←assoc,t.split,assoc,comp_whiskerRight] }⟩

end Same

lemma UnitLift.zero (t : M.UnitLift) (n) :
    t.app n ≫ M.split 0 n (Nat.zero_add n) = inRight _ _ := by
  rw [t.split, SegalData.zero_split, assoc, ←MonoidalCategory.comp_whiskerRight, InitialUnit.uniq (_ ≫ _) (unitMap _)]
  rfl

end ModuleAction

namespace LastPreserving

def empty (n) : LastPreserving 0 n where
  cut _ := 0
  mono := monotone_const
  le _ := le_rfl
  top _ _ := rfl
  last := rfl

def contract (n) : LastPreserving n 0 where
  cut _ := n
  mono := monotone_const
  le _ := le_rfl
  top _ _ := rfl
  last := rfl

theorem eq_empty {n} (f : LastPreserving 0 n) : f = empty n :=
  LastPreserving.ext fun _ _ => Nat.eq_zero_of_le_zero (f.le _)

theorem eq_contract {n} (f : LastPreserving n 0) : f = contract n :=
  LastPreserving.ext (fun i hi => by
    have := Nat.eq_zero_of_le_zero hi
    subst i
    exact f.last)

end LastPreserving

def ActiveMap.empty (n) : ActiveMap 0 n := ⟨.empty n,rfl⟩

namespace ModuleAction

variable {x y : ℕ → BigradedDG.Morita.DGAlgebra}
  {M : ModuleAction A x} {N : ModuleAction B y}

lemma act_empty_split (M : ModuleAction A x) (n) :
    M.act (.empty n) ≫ M.split 0 n (Nat.zero_add n) = inLeft _ _ := by
  have s : (LastPreserving.empty n).toSimplexMap.Splits (LastPreserving.id 0).toSimplexMap (ActiveMap.empty n).toSimplexMap :=
    ⟨fun _ _ => (Nat.eq_zero_of_le_zero ((LastPreserving.id 0).le _)).symm,fun _ _ => rfl⟩
  rw [M.act_split (n := 0) rfl (Nat.zero_add n) s, M.split_zero,M.act_id]
  rw [inLeft,assoc,id_tensorHom,←MonoidalCategory.whiskerLeft_comp,InitialUnit.uniq (_ ≫ _) (unitMap _)]

def insertUnit (M : ModuleAction A x) (n) : DerivedHom (A.obj n) (x n) :=
  ho (inRight _ _) ≫ (M.weakEq 0 n (Nat.zero_add n)).isoHo.inv

lemma insertUnit_split (M : ModuleAction A x) (n) :
    M.insertUnit n ≫ ho (M.split 0 n (Nat.zero_add n)) = ho (inRight _ _) := by
  rw [insertUnit,assoc,←(M.weakEq _ _ _).isoHo_hom,Iso.inv_hom_id,comp_id]

lemma UnitLift.ho_app (t : M.UnitLift) (n) : ho (t.app n) = M.insertUnit n := by
  have w := M.weakEq 0 n (Nat.zero_add n)
  rw [← cancel_mono w.isoHo.hom, w.isoHo_hom, insertUnit_split,←ho_comp,t.zero]

def leg (M : ModuleAction A x) : DerivedHom (A.obj 1) (x 0) :=
  M.insertUnit 1 ≫ ho (M.act (.contract 1))

namespace RespectsAction

variable {f : A ⟶ B} {u : ∀ n, x n ⟶ y n}
  (p : M.RespectsAction N f u)

include p

theorem insertUnit (n) : M.insertUnit n ≫ ho (u n) = ho (f.app n) ≫ N.insertUnit n := by
  have w := N.weakEq 0 n (Nat.zero_add n)
  rw [← cancel_mono w.isoHo.hom,w.isoHo_hom,assoc,assoc,insertUnit_split,
    ← ho_comp,p.split,ho_comp,← assoc,insertUnit_split,
    ← ho_comp,inRight_to,ho_comp]

theorem leg : M.leg ≫ ho (u 0) = ho (f.app 1) ≫ N.leg := by
  unfold ModuleAction.leg
  rw [assoc,← ho_comp,p.act,ho_comp,← assoc,p.insertUnit,assoc]

end RespectsAction
end ModuleAction

namespace Bimodule

abbrev vertex (M : Bimodule A B) := M.obj 0 0

lemma actL_respectsRight (M : Bimodule A B) {i j} (f : LastPreserving i j) :
    (M.rightAction i).RespectsAction (M.rightAction j) (𝟙 B) (fun n => (M.leftAction n).act f) where
  act t := (M.act_act f t).symm
  split r s h := by rw [M.actL,BarAlgebra.Map.id_app,tensorHom_id]

lemma right_hasUnitLift (M : Bimodule A B) (l) : (M.rightAction l).HasUnitLift :=
  (M.actL_respectsRight (.empty l)).hasUnitLift M.hasUnitLiftR

lemma left_hasUnitLift (M : Bimodule A B) (r) : (M.leftAction r).HasUnitLift :=
  M.swap.right_hasUnitLift r

def legR (M : Bimodule A B) : DerivedHom (B.obj 1) M.vertex := (M.rightAction 0).leg
def legL (M : Bimodule A B) : DerivedHom (A.obj 1) M.vertex := (M.leftAction 0).leg

namespace HomOver
variable {A' B' : BarAlgebra}
variable {M : Bimodule A B} {N : Bimodule A' B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (u : M.HomOver N f g)

lemma legR : M.legR ≫ ho (u.app 0 0) = ho (g.app 1) ≫ N.legR :=
  (u.right 0).leg
lemma legL : M.legL ≫ ho (u.app 0 0) = ho (f.app 1) ≫ N.legL :=
  (u.left 0).leg

def change {f' g'} (a : f = f') (b : g = g') :
    M.HomOver N f' g' where
  app := u.app
  left := by subst f'; exact u.left
  right := by subst g'; exact u.right

end HomOver

variable {M N P : Bimodule A B}

lemma id_app (M : Bimodule A B) (l r) :
    HomOver.app (𝟙 M) l r = 𝟙 _ := rfl

lemma comp_app (u : M ⟶ N) (v : N ⟶ P) (l r) :
    (u ≫ v).app l r = u.app l r ≫ v.app l r := rfl

def swapFunctor (A B : BarAlgebra) : Bimodule A B ⥤ Bimodule B A where
  obj := swap
  map := HomOver.swap
  map_id _ := rfl
  map_comp _ _ := rfl

end Bimodule

variable {I : Type u} [Category.{v} I] {A' B' : BarAlgebra}

/-- Over, for diagrams of modules. -/
structure DiagramMapOver (X : I ⥤ Bimodule A B) (Y : I ⥤ Bimodule A' B')
    (f : A ⟶ A') (g : B ⟶ B') where
  app (i : I) : (X.obj i).HomOver (Y.obj i) f g
  naturality {i j : I} (a : i ⟶ j) (l r : ℕ) :
    (X.map a).app l r ≫ (app j).app l r =
      (app i).app l r ≫ (Y.map a).app l r

namespace DiagramMapOver

variable {X Y : I ⥤ Bimodule A B}

def toNat (u : DiagramMapOver X Y (𝟙 _) (𝟙 _)) : X ⟶ Y where
  app := u.app
  naturality _ _ a := Bimodule.HomOver.ext (u.naturality a)

def ofNat (u : X ⟶ Y) : DiagramMapOver X Y (𝟙 _) (𝟙 _) where
  app := u.app
  naturality a l r := congrArg (fun v => v.app l r) (u.naturality a)

variable {Y : I ⥤ Bimodule A' B'} {f : A ⟶ A'} {g : B ⟶ B'}

def eval (u : DiagramMapOver X Y f g) (l r) :
    X ⋙ Bimodule.eval _ _ l r ⟶ Y ⋙ Bimodule.eval _ _ l r where
  app i := (u.app i).app l r
  naturality _ _ a := u.naturality a l r

end DiagramMapOver

/-- Axis index for simplicial diagrams. -/
abbrev SimplexOp := SimplexCategoryᵒᵖ

def simplicialMapOver {X : SimplexOp ⥤ Bimodule A B} {Y : SimplexOp ⥤ Bimodule A' B'}
    {f : A ⟶ A'} {g : B ⟶ B'}
    (u : ∀ n, (X.obj (simplex n)).HomOver (Y.obj (simplex n)) f g)
    (nat : ∀ {n m} (a : SimplexMap n m) l r,
      (X.map a.toHom).app l r ≫ (u m).app l r =
        (u n).app l r ≫ (Y.map a.toHom).app l r) :
    DiagramMapOver X Y f g where
  app i := u i.unop.len
  naturality a l r := by
    have := nat (SimplexMap.ofToHom a) l r
    rw [SimplexMap.toHom_of] at this
    exact this

end

end OAI.CategoryTheory.HorizontalBar
