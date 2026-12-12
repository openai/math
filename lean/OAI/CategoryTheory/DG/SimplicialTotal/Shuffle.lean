import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import OAI.CategoryTheory.DG.SimplicialTotal.AcyclicModels

/-!
We construct the shuffle on normalized chains and the coend defining simplicial realization.
-/

/-! Twisted arrows in coend orientation. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Opposite

set_option backward.isDefEq.respectTransparency false

open Category

/-- Object of the category indexing coends. -/
structure TwistedArrow (J : Type) [SmallCategory J] where
  i : J
  j : J
  mid : i ⟶ j

variable {J : Type} [SmallCategory J]

namespace TwistedArrow

@[ext]
structure Hom (x y : TwistedArrow J) where
  l : x.i ⟶ y.i
  r : y.j ⟶ x.j
  w : l ≫ y.mid ≫ r = x.mid := by cat_disch

attribute [reassoc] Hom.w

instance : SmallCategory (TwistedArrow J) where
  Hom := TwistedArrow.Hom
  id _ := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.l ≫ g.l, g.r ≫ f.r, by rw [assoc, Hom.w_assoc, Hom.w]⟩
  id_comp _ := Hom.ext (id_comp _) (comp_id _)
  comp_id _ := Hom.ext (comp_id _) (id_comp _)
  assoc _ _ _ := Hom.ext (assoc ..) (assoc ..).symm

def ends : TwistedArrow J ⥤ J × Jᵒᵖ where
  obj x := (x.i, op x.j)
  map f := (f.l, f.r.op)
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def point (i : J) : TwistedArrow J := ⟨i, i, 𝟙 _⟩

def left (x : TwistedArrow J) : x ⟶ point x.i :=
  ⟨𝟙 _, x.mid, by simp [point]⟩

def right (x : TwistedArrow J) : x ⟶ point x.j :=
  ⟨x.mid, 𝟙 _, by simp [point]⟩

lemma left_right {x y : TwistedArrow J} (f : x ⟶ y) :
    let z : TwistedArrow J := ⟨_, _, f.l⟩
    ∃ a : x ⟶ z, a ≫ z.left = x.left ∧ a ≫ z.right = f ≫ y.left := by
  refine ⟨⟨𝟙 _, y.mid ≫ f.r, by rw [id_comp]; exact f.w⟩,
    Hom.ext (id_comp _) f.w,
    Hom.ext ((id_comp _).trans (comp_id _).symm) (id_comp _)⟩

variable {C : Type*} [Category* C] {M : TwistedArrow J ⥤ C} {c : Cocone M}

lemma desc_exists (hc : IsColimit c) {Z : C}
    (k : ∀ i, M.obj (point i) ⟶ Z)
    (w : ∀ x : TwistedArrow J, M.map x.left ≫ k x.i = M.map x.right ≫ k x.j) :
    ∃ g : c.pt ⟶ Z, ∀ i, c.ι.app (point i) ≫ g = k i := by
  let d : Cocone M := {
    pt := Z
    ι := {
      app := fun x => M.map x.left ≫ k x.i
      naturality := by
        intro x y f
        let z : TwistedArrow J := ⟨_, _, f.l⟩
        obtain ⟨a, e, j⟩ := left_right f
        erw [Functor.const_obj_map, comp_id, ← assoc, ← M.map_comp,
          ← j, ← e, M.map_comp, M.map_comp, assoc, assoc]
        exact congrArg _ (w z).symm } }
  refine ⟨hc.desc d, fun i => (hc.fac d _).trans ?_⟩
  change M.map (𝟙 _) ≫ k i = _
  rw [M.map_id, id_comp]

lemma ext (hc : IsColimit c) {Z : C} {f g : c.pt ⟶ Z}
    (h : ∀ i, c.ι.app (point i) ≫ f = c.ι.app (point i) ≫ g) :
    f = g := by
  apply hc.hom_ext
  intro x
  rw [← c.w x.left, assoc, assoc, h]

end TwistedArrow

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Colimits of external tensors. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {X : I ⥤ C} {Y : J ⥤ C}
variable (u : Cocone X) (v : Cocone Y)

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

def externalCocone : Cocone (external X Y) where
  pt := u.pt ⊗ v.pt
  ι :=
    { app := fun ij => u.ι.app ij.1 ⊗ₘ v.ι.app ij.2
      naturality := fun _ _ f => by
        change (_ ⊗ₘ _) ≫ _ = _ ≫ 𝟙 _
        rw [tensorHom_comp_tensorHom, u.w, v.w, comp_id] }

variable {u v}
variable [∀ Z : C, PreservesColimitsOfShape I (tensorRight Z)]
variable [∀ Z : C, PreservesColimitsOfShape J (tensorLeft Z)]

def externalColimit (hu : IsColimit u) (hv : IsColimit v) :
    IsColimit (externalCocone u v) := IsColimit.ofExistsUnique (fun s => by
  let row (i) : Cocone (Y ⋙ tensorLeft (X.obj i)) := {
    pt := s.pt
    ι :=
      { app := fun j => s.ι.app (i, j)
        naturality := fun j k g => by
          have h := s.w (show (i, j) ⟶ (i, k) from (𝟙 _, g))
          change (X.map (𝟙 i) ⊗ₘ _) ≫ _ = _ at h
          rw [X.map_id, id_tensorHom] at h
          exact h.trans (comp_id _).symm } }
  let d i : X.obj i ⊗ v.pt ⟶ s.pt :=
    (isColimitOfPreserves (tensorLeft _) hv).desc (row i)
  have row_fac (i j) : X.obj i ◁ₘ v.ι.app j ≫ d i = s.ι.app (i, j) :=
    (isColimitOfPreserves (tensorLeft _) hv).fac (row i) j

  let col : Cocone (X ⋙ tensorRight v.pt) := {
    pt := s.pt
    ι :=
      { app := d
        naturality := fun i k f => by
          erw [Functor.const_obj_map, comp_id]
          apply (isColimitOfPreserves (tensorLeft _) hv).hom_ext
          intro j
          change _ ◁ₘ v.ι.app j ≫ _ ▷ₘ _ ≫ _ = _ ◁ₘ _ ≫ _
          rw [whisker_exchange_assoc, row_fac, row_fac]
          have h := s.w (show (i, j) ⟶ (k, j) from (f, 𝟙 _))
          change (_ ⊗ₘ Y.map (𝟙 j)) ≫ _ = _ at h
          rw [Y.map_id, tensorHom_id] at h
          exact h } }
  let hc := isColimitOfPreserves (tensorRight v.pt) hu
  let l : u.pt ⊗ v.pt ⟶ s.pt := hc.desc col
  have col_fac (i) : u.ι.app i ▷ₘ v.pt ≫ l = d i := hc.fac col i
  refine ⟨l, fun ⟨i, j⟩ => ?_, fun k h => hc.hom_ext fun i => ?_⟩
  · change (_ ⊗ₘ _) ≫ l = _
    rw [tensorHom_def', assoc, col_fac, row_fac]
  · change u.ι.app i ▷ₘ v.pt ≫ k = u.ι.app i ▷ₘ v.pt ≫ l
    rw [col_fac]
    apply (isColimitOfPreserves (tensorLeft _) hv).hom_ext
    intro j
    change _ ◁ₘ v.ι.app j ≫ _ = _ ◁ₘ _ ≫ _
    erw [row_fac, ← assoc, ← tensorHom_def']
    exact h (i, j))

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

abbrev pairs := external Δstd Δstd

def pairAug : pairs ⋙ normalizedChains ⟶ (Functor.const _).obj (𝟙_ Cochain) where
  app _ := aug _
  naturality _ _ _ := (aug_nat _).trans (comp_id _).symm

def tensorAug : external standardChains standardChains ⟶ (Functor.const _).obj (𝟙_ Cochain) where
  app _ := (aug _ ⊗ₘ aug _) ≫ (λ_ _).hom
  naturality _ _ f := by
    change (normalizedChains.map _ ⊗ₘ normalizedChains.map _) ≫ _ = _ ≫ 𝟙 _
    rw [← assoc, tensorHom_comp_tensorHom, aug_nat, aug_nat, comp_id]

lemma pairExists :
    ∃ f, f ≫ pairAug = tensorAug :=
  (cofibrant_iff _).mp cofibrant_externalChains _ (fun _ => ((hasExtraDegeneracy_std _).tensor
        (hasExtraDegeneracy_std _)).trivialFib) _

def simplexShuffle : external standardChains standardChains ⟶ pairs ⋙ normalizedChains :=
  pairExists.choose

lemma simplexShuffle_over (i j) :
    simplexShuffle.app (i, j) ≫ aug _ = (aug _ ⊗ₘ aug _) ≫ (λ_ _).hom :=
  NatTrans.congr_app pairExists.choose_spec _

@[reassoc]
lemma simplexShuffle_nat {i j i' j' : SimplexCategory} (f : i ⟶ i') (g : j ⟶ j') :
    (standardChains.map f ⊗ₘ standardChains.map g) ≫ simplexShuffle.app (i', j') =
      simplexShuffle.app (i, j) ≫ normalizedChains.map (Δstd.map f ⊗ₘ Δstd.map g) :=
  simplexShuffle.naturality (show (i, j) ⟶ (i', j') from (f, g))

variable {X Y X' Y' : SSet.{0}}

lemma pair_ext {Z : Cochain} {f g : normalizedChains.obj X ⊗ normalizedChains.obj Y ⟶ Z}
    (h : ∀ i j (x : Δstd.obj i ⟶ X) (y : Δstd.obj j ⟶ Y),
      (normalizedChains.map x ⊗ₘ normalizedChains.map y) ≫ f = (normalizedChains.map x ⊗ₘ normalizedChains.map y) ≫ g) :
    f = g :=
  (externalColimit (simplexCoconeColim X) (simplexCoconeColim Y)).hom_ext
    (fun ij => h _ _ ij.1.hom ij.2.hom)

lemma shuffleExists (X Y : SSet.{0}) :
    ∃ m : normalizedChains.obj X ⊗ normalizedChains.obj Y ⟶ normalizedChains.obj (X ⊗ Y),
      ∀ {i j} (x : Δstd.obj i ⟶ X) (y : Δstd.obj j ⟶ Y),
        (normalizedChains.map x ⊗ₘ normalizedChains.map y) ≫ m = simplexShuffle.app (i, j) ≫
          normalizedChains.map (x ⊗ₘ y) := by
  let u : Cocone (external
      (CostructuredArrow.proj Δstd X ⋙ standardChains) (CostructuredArrow.proj Δstd Y ⋙ standardChains)) :=
    { pt := normalizedChains.obj (X ⊗ Y)
      ι :=
        { app := fun ij => simplexShuffle.app (ij.1.left, ij.2.left) ≫ normalizedChains.map (ij.1.hom ⊗ₘ ij.2.hom)
          naturality := fun _ _ f => by
            change (standardChains.map f.1.left ⊗ₘ standardChains.map f.2.left) ≫ _ = _ ≫ 𝟙 _
            rw [← assoc, simplexShuffle_nat, assoc, ← normalizedChains.map_comp,
                tensorHom_comp_tensorHom,
              CostructuredArrow.w, CostructuredArrow.w, comp_id] } }

  let h := externalColimit (simplexCoconeColim X) (simplexCoconeColim Y)
  exact ⟨h.desc u, fun x y =>
    h.fac u (CostructuredArrow.mk x, CostructuredArrow.mk y)⟩

def shuffle (X Y : SSet.{0}) :
    normalizedChains.obj X ⊗ normalizedChains.obj Y ⟶ normalizedChains.obj (X ⊗ Y) :=
  (shuffleExists X Y).choose

@[reassoc]
lemma shuffle_eq {i j} (x : Δstd.obj i ⟶ X) (y : Δstd.obj j ⟶ Y) :
    (normalizedChains.map x ⊗ₘ normalizedChains.map y) ≫ shuffle X Y = simplexShuffle.app (i, j) ≫
      normalizedChains.map (x ⊗ₘ y) :=
  (shuffleExists X Y).choose_spec _ _

@[reassoc]
lemma shuffle_nat (f : X ⟶ X') (g : Y ⟶ Y') :
    (normalizedChains.map f ⊗ₘ normalizedChains.map g) ≫ shuffle X' Y' = shuffle X Y ≫
      normalizedChains.map (f ⊗ₘ g) := by
  apply pair_ext
  intro i j x y
  rw [← assoc, tensorHom_comp_tensorHom, ← normalizedChains.map_comp, ← normalizedChains.map_comp,
    shuffle_eq, shuffle_eq_assoc, ← normalizedChains.map_comp, tensorHom_comp_tensorHom]

@[reassoc]
lemma shuffle_over (X Y : SSet.{0}) :
    shuffle X Y ≫ aug (X ⊗ Y) = (aug X ⊗ₘ aug Y) ≫ (λ_ _).hom := by
  apply pair_ext
  intro i j x y
  rw [shuffle_eq_assoc, aug_nat, simplexShuffle_over, tensorHom_comp_tensorHom_assoc, aug_nat,
      aug_nat]

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Unaries, unit, braiding. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open BraidedCategory

def unitIncl : 𝟙_ Cochain ⟶ normalizedChains.obj (𝟙_ SSet.{0}) := inv (aug _)

lemma unitIncl_aug : unitIncl ≫ aug _ = 𝟙 _ := IsIso.inv_hom_id _

lemma unique_unary (p : ∀ X, normalizedChains.obj X ⟶ normalizedChains.obj X)
    (nat : ∀ {X Y} (f : X ⟶ Y), normalizedChains.map f ≫ p Y = p X ≫ normalizedChains.map f)
    (over : ∀ X, p X ≫ aug _ = aug _)
    (X) : p X = 𝟙 _ := by
  have h := standardGenerators.unique Δstd hasExtraDegeneracy_std
    (fun i => by cases i; exact inferInstance)
    (fun i => p _) (fun _ => 𝟙 _)
    (fun _ _ _ => nat _) (fun _ _ _ => by rfl)
    (fun i => by rw [over, id_comp])
  apply simplexCocone_ext
  intro n x
  rw [nat, h]
  rfl

@[reassoc]
lemma shuffle_left_nat {X Y : SSet.{0}} (f : X ⟶ Y) (Z) :
    normalizedChains.map f ▷ₘ normalizedChains.obj Z ≫ shuffle Y Z =
    shuffle X Z ≫ normalizedChains.map (f ▷ₘ Z) := by
  simpa only [normalizedChains.map_id, tensorHom_id] using shuffle_nat f (𝟙 Z)

@[reassoc]
lemma shuffle_right_nat {X Y : SSet.{0}} (Z) (f : X ⟶ Y) :
    normalizedChains.obj Z ◁ₘ normalizedChains.map f ≫ shuffle Z Y =
    shuffle Z X ≫ normalizedChains.map (Z ◁ₘ f) := by
  simpa only [normalizedChains.map_id, id_tensorHom] using shuffle_nat (𝟙 Z) f

lemma shuffle_left (X) :
    (λ_ (normalizedChains.obj X)).hom =
      unitIncl ▷ₘ normalizedChains.obj X ≫ shuffle _ X ≫ normalizedChains.map (λ_ X).hom := by
  rw [← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
  symm
  refine unique_unary (fun X => (λ_ _).inv ≫ unitIncl ▷ₘ _ ≫ shuffle _ X ≫ normalizedChains.map
      (λ_ X).hom)
    ?_ ?_ X
  · intro X Y f
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      shuffle_right_nat_assoc, ← normalizedChains.map_comp, leftUnitor_naturality]
    simp only [normalizedChains.map_comp, assoc]

  · intro X
    simp only [assoc, aug_nat, shuffle_over]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      unitIncl_aug, id_comp, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]

lemma shuffle_right (X) :
    (ρ_ (normalizedChains.obj X)).hom =
      normalizedChains.obj X ◁ₘ unitIncl ≫ shuffle X _ ≫ normalizedChains.map (ρ_ X).hom := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
  symm
  refine unique_unary (fun X => (ρ_ _).inv ≫ _ ◁ₘ unitIncl ≫ shuffle X _ ≫ normalizedChains.map
      (ρ_ X).hom)
    ?_ ?_ X
  · intro X Y f
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      shuffle_left_nat_assoc, ← normalizedChains.map_comp, rightUnitor_naturality]
    simp only [normalizedChains.map_comp, assoc]
  · intro X
    simp only [assoc, aug_nat, shuffle_over]
    rw [unitors_equal, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      unitIncl_aug, id_comp, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

lemma unique_shuffle
    (p : ∀ X Y, normalizedChains.obj X ⊗ normalizedChains.obj Y ⟶ normalizedChains.obj (X ⊗ Y))
    (nat : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
      (normalizedChains.map f ⊗ₘ normalizedChains.map g) ≫ p X' Y' = p X Y ≫ normalizedChains.map (f ⊗ₘ g))
    (over : ∀ X Y, p X Y ≫ aug _ = (aug X ⊗ₘ aug Y) ≫ (λ_ _).hom)
    (X Y) : p X Y = shuffle X Y := by

  have h := (standardGenerators.tensor standardGenerators).unique pairs
    (fun _ => (hasExtraDegeneracy_std _).tensor (hasExtraDegeneracy_std _))
    (by rintro ⟨⟨i⟩,⟨j⟩⟩; exact (inferInstance :
      (Δstd.obj ⦋i⦌ ⊗ Δstd.obj ⦋j⦌).HasDimensionLE (i+j)))
    (fun ij => p (Δstd.obj ij.1) (Δstd.obj ij.2))
    (fun ij => shuffle _ _)
    (fun _ _ _ => nat _ _) (fun _ _ _ => shuffle_nat _ _)
    (fun _ => (over _ _).trans (shuffle_over _ _).symm)
  apply pair_ext
  intro i j x y
  rw [nat, shuffle_nat]
  exact congrArg (· ≫ _) (h (i, j))

lemma shuffle_braid (X Y) :
    shuffle X Y ≫ normalizedChains.map (β_ X Y).hom =
      (β_ _ _).hom ≫ shuffle Y X := by
  rw [← cancel_epi (β_ _ _).inv, Iso.inv_hom_id_assoc]
  refine unique_shuffle
    (fun Y X => (β_ _ _).inv ≫ shuffle X Y ≫ normalizedChains.map (β_ X Y).hom)
    ?_ ?_ Y X
  · intro Y Y' X X' g f
    rw [braiding_inv_naturality_assoc, shuffle_nat_assoc, ← normalizedChains.map_comp,
      braiding_naturality]
    simp only [normalizedChains.map_comp, assoc]
  · intro Y X
    simp only [assoc, aug_nat, shuffle_over]
    rw [← braiding_inv_naturality_assoc]
    simp [unitors_equal]

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

variable (X Y Z : SSet.{0})

def lhs :
    (normalizedChains.obj X ⊗ normalizedChains.obj Y) ⊗ normalizedChains.obj Z ⟶
      normalizedChains.obj (X ⊗ (Y ⊗ Z)) :=
  (shuffle X Y ⊗ₘ 𝟙 _) ≫ shuffle _ _ ≫ normalizedChains.map (α_ _ _ _).hom

def rhs :
    (normalizedChains.obj X ⊗ normalizedChains.obj Y) ⊗ normalizedChains.obj Z ⟶
      normalizedChains.obj (X ⊗ (Y ⊗ Z)) :=
  (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ shuffle Y Z) ≫ shuffle _ _

section
variable {X Y Z} {X' Y' Z' : SSet.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

lemma lhs_nat :
    ((normalizedChains.map f ⊗ₘ normalizedChains.map g) ⊗ₘ normalizedChains.map h) ≫ lhs X' Y' Z' =
      lhs X Y Z ≫ normalizedChains.map (f ⊗ₘ (g ⊗ₘ h)) := by
  unfold lhs
  simp only [assoc]
  rw [tensorHom_comp_tensorHom_assoc, shuffle_nat, comp_id,
    ← id_comp (normalizedChains.map h), ← tensorHom_comp_tensorHom_assoc,
    shuffle_nat_assoc, ← normalizedChains.map_comp, associator_naturality, normalizedChains.map_comp]

lemma rhs_nat :
    ((normalizedChains.map f ⊗ₘ normalizedChains.map g) ⊗ₘ normalizedChains.map h) ≫ rhs X' Y' Z' =
      rhs X Y Z ≫ normalizedChains.map (f ⊗ₘ (g ⊗ₘ h)) := by

  unfold rhs
  simp only [assoc]
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    shuffle_nat, comp_id, ← id_comp (normalizedChains.map f),
    ← tensorHom_comp_tensorHom_assoc, shuffle_nat]

end

lemma lhs_over :
    lhs X Y Z ≫ aug _ = rhs X Y Z ≫ aug _ := by
  simp only [lhs, rhs, assoc, aug_nat, shuffle_over, tensorHom_comp_tensorHom_assoc, id_comp]
  conv_lhs =>
    rw [← comp_id (aug Z), ← tensorHom_comp_tensorHom_assoc]
  conv_rhs =>
    rw [← comp_id (aug X), ← tensorHom_comp_tensorHom_assoc,
      ← associator_naturality_assoc]
  rw [id_tensorHom, tensorHom_id]
  congr 1
  monoidal

abbrev triples :=
  (CategoryTheory.prod.associator SimplexCategory SimplexCategory SimplexCategory) ⋙
    external Δstd pairs

lemma lhs_eq : lhs X Y Z = rhs X Y Z := by
  have h :=
    ((standardGenerators.tensor standardGenerators).tensor standardGenerators).unique triples
    (fun _ => (hasExtraDegeneracy_std _).tensor ((hasExtraDegeneracy_std _).tensor (hasExtraDegeneracy_std _)))
    (by
      rintro ⟨⟨⟨i⟩, ⟨j⟩⟩, ⟨k⟩⟩
      rw [add_assoc _ _ k]
      exact (inferInstance :
        (Δstd.obj ⦋i⦌ ⊗ (Δstd.obj ⦋j⦌ ⊗ Δstd.obj ⦋k⦌)).HasDimensionLE (i+(j+k))))
    (fun t => lhs (Δstd.obj t.1.1) (Δstd.obj t.1.2) (Δstd.obj t.2))
    (fun _ => rhs _ _ _)
    (fun _ _ _ => lhs_nat _ _ _) (fun _ _ _ => rhs_nat _ _ _)
    (fun _ => lhs_over ..)
  apply (externalColimit (externalColimit (simplexCoconeColim X) (simplexCoconeColim Y))
      (simplexCoconeColim Z)).hom_ext
  rintro ⟨⟨x, y⟩, z⟩
  exact (lhs_nat x.hom y.hom z.hom).trans <|
    (congrArg (· ≫ _) (h ((x.left, y.left), z.left))).trans (rhs_nat ..).symm

instance : normalizedChains.LaxBraided where
  ε := unitIncl
  μ := shuffle
  μ_natural_left := shuffle_left_nat
  μ_natural_right := shuffle_right_nat

  associativity X Y Z := by
    rw [← tensorHom_id, ← id_tensorHom]
    exact lhs_eq X Y Z
  left_unitality := shuffle_left
  right_unitality := shuffle_right
  braided := shuffle_braid

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

abbrev SimplexOp := SimplexCategoryᵒᵖ

abbrev CoendIndex := TwistedArrow SimplexCategory

def coendDiagram : (SimplexOp ⥤ Cochain) ⥤ (CoendIndex ⥤ Cochain) where
  obj X := TwistedArrow.ends ⋙ external standardChains X
  map f :=
    { app := fun x => standardChains.obj x.i ◁ₘ f.app (op x.j)
      naturality := fun _ _ g => by
        change (standardChains.map g.l ⊗ₘ _) ≫ _ = _ ≫ (_ ⊗ₘ _)
        rw [← id_tensorHom, ← id_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          comp_id, id_comp]
        exact congrArg (_ ⊗ₘ ·) (f.naturality _) }
  map_id X := NatTrans.ext (funext fun x =>
    MonoidalCategory.whiskerLeft_id _ _)
  map_comp f g := NatTrans.ext (funext fun x =>
    MonoidalCategory.whiskerLeft_comp _ _ _)

instance : PreservesColimits coendDiagram := by
  apply preservesColimits_of_evaluation
  intro x
  exact inferInstanceAs (PreservesColimits
    ((evaluation SimplexOp Cochain).obj (op x.j) ⋙ tensorLeft (standardChains.obj x.i)))

/-- Normalized chain totalization. -/
def realize : (SimplexOp ⥤ Cochain) ⥤ Cochain := coendDiagram ⋙ colim

instance : PreservesColimits realize := by unfold realize; infer_instance

variable {X Y : SimplexOp ⥤ Cochain}

/-- The generating maps defining the coend. -/
def coendIncl (X : SimplexOp ⥤ Cochain) (i) : standardChains.obj i ⊗ X.obj (op i) ⟶ realize.obj X :=
  colimit.ι (coendDiagram.obj X) (TwistedArrow.point i)

lemma left_edge (x : CoendIndex) :
    (coendDiagram.obj X).map x.left =
      (standardChains.obj x.i ◁ₘ X.map x.mid.op) := by
  change standardChains.map (𝟙 _) ⊗ₘ _ = _
  rw [standardChains.map_id, id_tensorHom]
  rfl

lemma right_edge (x : CoendIndex) :
    (coendDiagram.obj X).map x.right = standardChains.map x.mid ▷ₘ _ := by
  change _ ⊗ₘ X.map (𝟙 _) = _
  rw [X.map_id, tensorHom_id]
  rfl

@[reassoc]
lemma dinatural (X : SimplexOp ⥤ Cochain) {i j} (g : i ⟶ j) :
    standardChains.obj i ◁ₘ X.map g.op ≫ coendIncl X i =
    standardChains.map g ▷ₘ X.obj (op j) ≫ coendIncl X j := by
  let x : CoendIndex := ⟨_, _, g⟩
  have h := (colimit.w (coendDiagram.obj X) x.left).trans
    (colimit.w (coendDiagram.obj X) x.right).symm
  rw [left_edge, right_edge] at h
  exact h

@[reassoc]
lemma coendIncl_map (f : X ⟶ Y) (i) :
    coendIncl X i ≫ realize.map f =
    standardChains.obj i ◁ₘ f.app (op i) ≫ coendIncl Y i :=
  colimit.ι_map (coendDiagram.map f) (TwistedArrow.point i)

lemma coendIncl_ext {Z : Cochain} {f g : realize.obj X ⟶ Z}
    (h : ∀ i, coendIncl X i ≫ f = coendIncl X i ≫ g) : f = g :=
  TwistedArrow.ext (colimit.isColimit (coendDiagram.obj X)) h

lemma coendIncl_desc {Z : Cochain}
    (k : ∀ i, standardChains.obj i ⊗ X.obj (op i) ⟶ Z)
    (h : ∀ {i j} (g : i ⟶ j),
      standardChains.obj i ◁ₘ X.map g.op ≫ k i = standardChains.map g ▷ₘ _ ≫ k j) :
    ∃ f : realize.obj X ⟶ Z, ∀ i, coendIncl X i ≫ f = k i :=
  TwistedArrow.desc_exists (colimit.isColimit (coendDiagram.obj X)) k
    (by intro x; rw [left_edge, right_edge]; exact h _)

abbrev constDiagram := Functor.const SimplexOp (C := Cochain)

lemma constExists (Z : Cochain) :
    ∃ f : realize.obj (constDiagram.obj Z) ⟶ Z, ∀ i, coendIncl _ i ≫ f = aug _ ▷ₘ Z ≫
      (λ_ _).hom := by
  refine coendIncl_desc (X := constDiagram.obj Z) (fun _ => aug _ ▷ₘ Z ≫ (λ_ Z).hom) ?_
  intro i j g
  change standardChains.obj i ◁ₘ 𝟙 Z ≫ _ = (normalizedChains.map _) ▷ₘ Z ≫ _
  rw [whiskerLeft_id, id_comp, ← comp_whiskerRight_assoc, aug_nat]

def constAug : constDiagram ⋙ realize ⟶ 𝟭 Cochain where
  app Z := (constExists Z).choose
  naturality Z Z' f := by
    change realize.map (constDiagram.map f) ≫ (constExists Z').choose = (constExists Z).choose ≫ f
    apply coendIncl_ext
    intro i
    rw [coendIncl_map_assoc,
      (constExists Z').choose_spec]
    change (normalizedChains.obj _ ◁ₘ f) ≫ aug _ ▷ₘ Z' ≫ _ = _
    rw [← assoc, whisker_exchange,
      assoc, leftUnitor_naturality, ← assoc]
    rw [← (constExists Z).choose_spec, assoc]

lemma coendIncl_constant (Z : Cochain) (i) :
    coendIncl _ i ≫ constAug.app Z = aug _ ▷ₘ Z ≫ (λ_ _).hom :=
  (constExists Z).choose_spec i

lemma coendIncl_zero_epi (Z : Cochain) : Epi (coendIncl (constDiagram.obj Z) ⦋0⦌) := by
  constructor
  intro _ f g h
  apply coendIncl_ext
  intro i
  rw [← id_comp (coendIncl _ i), ← whiskerLeft_id]
  have t := dinatural (constDiagram.obj Z) (SimplexCategory.isTerminalZero.from i)
  change _ ◁ₘ 𝟙 Z ≫ _ = _ at t
  erw [t]
  rw [assoc, assoc, h]

instance : IsIso constAug := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro Z
  let g := coendIncl (constDiagram.obj Z) ⦋0⦌
  have ep : Epi g := coendIncl_zero_epi _
  have iso : IsIso (g ≫ constAug.app Z) := by
    unfold g
    rw [coendIncl_constant]
    infer_instance
  have mon : Mono g := mono_of_mono g (constAug.app Z)
  have : IsIso g := isIso_of_mono_of_epi _
  exact IsIso.of_isIso_comp_left g (constAug.app Z)

end

end OAI.CategoryTheory.DG.SimplicialTotal
