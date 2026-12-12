import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.OplaxResolution
import OAI.CategoryTheory.DG.SimplicialTotal.ExtraDegeneracy

/-!
Iterating the free module construction gives an augmented simplicial resolution with an extra
degeneracy after forgetting the action.
-/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory Category Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

structure FreeExtension (U : C ⥤ D) where
  free : C → C
  incl (x : C) : U.obj x ⟶ U.obj (free x)
  bind {x y : C} (k : U.obj x ⟶ U.obj y) : free x ⟶ y
  fac {x y : C} (k : U.obj x ⟶ U.obj y) : incl x ≫ U.map (bind k) = k
  ext {x y : C} {f g : free x ⟶ y} :
    incl x ≫ U.map f = incl x ≫ U.map g → f = g

namespace FreeExtension

variable {n m k : ℕ}

abbrev FinOrderHom (m n : ℕ) := Fin m →o Fin n

def up (n : ℕ) : FinOrderHom n (n+1) := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

def shift (g : FinOrderHom m n) : FinOrderHom m (n+1) := (up _).comp g

def tail (g : FinOrderHom (m+1) n) : FinOrderHom m n := g.comp (up _)

def void (n : ℕ) : FinOrderHom 0 n := ⟨Fin.elim0, fun i => Fin.elim0 i⟩

lemma void_eq (f g : FinOrderHom 0 n) : f = g :=
  DFunLike.ext _ _ (fun i => Fin.elim0 i)

lemma exists_lower (g : FinOrderHom (m+1) (n+1)) (h : g 0 ≠ 0) :
    ∃ f, shift f = g := by
  choose k hk using fun i => Fin.eq_succ_of_ne_zero
    ((Fin.pos_of_ne_zero h).trans_le (g.monotone (Fin.zero_le i))).ne'
  exact ⟨⟨k, fun _ _ t => Fin.succ_le_succ_iff.mp (by rw [← hk, ← hk]; exact g.monotone t)⟩,
    DFunLike.ext _ _ (fun i => (hk i).symm)⟩

lemma shift_inj : Function.Injective (@shift n m) :=
  fun _ _ h => DFunLike.ext _ _ (fun i => Fin.succ_injective _ (DFunLike.congr_fun h i))

lemma split_index {P : ∀ m, FinOrderHom m (n+1) → Prop}
    (miss : ∀ {m} (f : FinOrderHom m n), P _ (shift f))
    (hit : ∀ {m} (g : FinOrderHom (m+1) (n+1)), g 0 = 0 → P _ g)
    (g : FinOrderHom m (n+1)) : P _ g := by
  cases m with
  | zero =>
    rw [void_eq g (shift (void _))]
    apply miss
  | succ m =>
    by_cases h : g 0 = 0
    · exact hit g h
    · obtain ⟨f, rfl⟩ := exists_lower _ h
      apply miss

variable {U : C ⥤ D} (w : FreeExtension U) (x : C)

def pow : ℕ → C
  | 0 => x
  | n+1 => w.free (pow n)

def inject (n : ℕ) : U.obj (w.pow x n) ⟶ U.obj (w.pow x (n+1)) :=
  w.incl (w.pow x n)

def mapPow : ∀ {n m}, FinOrderHom m n → (w.pow x n ⟶ w.pow x m)
  | 0, 0, _ => 𝟙 _
  | 0, _+1, f => Fin.elim0 (f 0)
  | n+1, 0, _ => w.bind (U.map (mapPow (void n)))
  | n+1, m+1, f =>
    if h : f 0 = 0 then w.bind (w.inject x n ≫ U.map (mapPow (tail f)) ≫ w.inject x m)
    else w.bind (U.map (mapPow (exists_lower f h).choose))
termination_by n m => n+m

lemma mapPow_shift (f : FinOrderHom m n) :
    w.inject x n ≫ U.map (w.mapPow x (shift f)) = U.map (w.mapPow x f) := by
  cases m with
  | zero =>
    rw [void_eq f (void n), mapPow]
    exact w.fac _
  | succ m =>
    have h : shift f 0 ≠ 0 := Fin.succ_ne_zero _
    rw [mapPow, dite_eq_right h, shift_inj (exists_lower _ h).choose_spec]
    exact w.fac _

lemma mapPow_hit (g : FinOrderHom (m+1) (n+1)) (h : g 0 = 0) :
    w.inject x n ≫ U.map (w.mapPow x g) =
      w.inject x n ≫ U.map (w.mapPow x (tail g)) ≫ w.inject x m := by
  rw [mapPow, dite_eq_left h]
  exact w.fac _

lemma pow_ext {y : C} {f g : w.pow x (n+1) ⟶ y}
    (h : w.inject x n ≫ U.map f = w.inject x n ≫ U.map g) : f = g :=
  w.ext h

lemma mapPow_id (n : ℕ) : w.mapPow x (n := n) OrderHom.id = 𝟙 _ := by
  induction n with
  | zero => rw [mapPow]
  | succ n ih =>
    apply w.pow_ext
    rw [mapPow_hit _ _ _ rfl, U.map_id]
    change _ ≫ U.map (w.mapPow x (shift OrderHom.id)) ≫ _ = _
    rw [← assoc, mapPow_shift, ih, U.map_id, id_comp, comp_id]

private lemma comp_bdd (b : ℕ) :
    ∀ {n m k : ℕ} (f : FinOrderHom m n) (g : FinOrderHom k m), n+m+k < b →
      w.mapPow x f ≫ w.mapPow x g = w.mapPow x (f.comp g) := by
  induction b with
  | zero => intros; omega
  | succ b ih =>
    rintro (_|n)
    · rintro (_|m)
      · rintro (_|k) f g _
        · rw [mapPow, mapPow, mapPow, id_comp]
        · exact Fin.elim0 (g 0)
      · exact fun f => Fin.elim0 (f 0)
    intro m k f
    -- Split the two simplicial operators at zero.
    induction f using split_index with
    | miss f =>
      intro g e
      apply w.pow_ext
      change _ = w.inject x n ≫ U.map (w.mapPow x (shift (f.comp g)))
      rw [U.map_comp, ← assoc, mapPow_shift, mapPow_shift, ← U.map_comp, ih f g (by omega)]
    | @hit m f hf =>
      intro g
      induction g using split_index with
      | miss g =>
        intro e
        apply w.pow_ext
        change _ = w.inject x n ≫ U.map (w.mapPow x ((tail f).comp g))
        rw [U.map_comp, ← assoc, mapPow_hit _ _ _ hf, assoc, assoc, mapPow_shift,
          ← U.map_comp, ih (tail f) g (by omega)]

      | hit g hg =>
        intro e
        have h : (f.comp g) 0 = 0 := by change f (g 0) = _; rw [hg,hf]
        apply w.pow_ext
        rw [mapPow_hit _ _ _ h]
        conv_rhs =>
          rw [show tail (f.comp g) = f.comp (tail g) from rfl,
            ← ih f (tail g) (by omega)]
        simp only [U.map_comp, assoc, reassoc_of% (w.mapPow_hit x f hf),
          w.mapPow_hit x g hg]

lemma mapPow_comp (f : FinOrderHom m n) (g : FinOrderHom k m) :
    w.mapPow x f ≫ w.mapPow x g = w.mapPow x (f.comp g) :=
  w.comp_bdd x _ _ _ (Nat.lt_succ_self _)

end FreeExtension

end

end OAI.CategoryTheory.DG.BarResolution

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory Category Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

namespace FreeExtension

variable {C D : Type*} [Category* C] [Category* D]
    {U : C ⥤ D} (w : FreeExtension U) (x : C)

open SimplicialObject.Augmented SimplexCategory

def bar : SimplicialObject C where
  obj i := w.pow x (i.unop.len+1)
  map f := w.mapPow x f.unop.toOrderHom
  map_id _ := w.mapPow_id ..
  map_comp _ _ := (w.mapPow_comp ..).symm

def augmentation : w.bar x ⟶ (SimplicialObject.const C).obj x where
  app i := w.mapPow x (void (i.unop.len+1))
  naturality _ _ f := by
    change w.mapPow x _ ≫ w.mapPow x _ = w.mapPow x _ ≫ 𝟙 _
    rw [mapPow_comp, comp_id]
    exact congrArg _ (void_eq ..)

lemma mapPow_add {i j : SimplexCategory} (f : i ⟶ j) :
    w.inject x (j.len+1) ≫
      U.map (w.mapPow x (SimplicialTotal.Extra.add f).toOrderHom) =
      U.map (w.mapPow x f.toOrderHom) ≫ w.inject x (i.len+1) := by
  rw [mapPow_hit _ _ _ rfl, ← assoc]
  congr 1
  exact w.mapPow_shift x f.toOrderHom

lemma inj_shift (n) :
    w.inject x n ≫ U.map (w.mapPow x (up n)) = 𝟙 _ := by
  change _ ≫ U.map (w.mapPow x (shift OrderHom.id)) = _
  rw [mapPow_shift, mapPow_id, U.map_id]

def augmentedBar : SimplicialObject.Augmented D where
  left := w.bar x ⋙ U
  right := U.obj x
  hom :=
    { app := fun i => U.map ((w.augmentation x).app i)
      naturality := fun _ _ f => by
        change U.map _ ≫ U.map _ = _ ≫ 𝟙 _
        rw [← U.map_comp, (w.augmentation x).naturality]
        change U.map (_ ≫ 𝟙 _) = _
        rw [comp_id, comp_id] }

def extra : ExtraDegeneracy (w.augmentedBar x) where
  s' := w.inject x 0
  s n := w.inject x (n+1)
  s'_comp_ε := by
    change w.inject x 0 ≫ U.map (w.mapPow x (void 1)) = 𝟙 _
    rw [void_eq (void 1) (up 0)]
    exact w.inj_shift x 0
  s₀_comp_δ₁ := by
    let g := (δ (n := 0) 1).toOrderHom
    change w.inject x 1 ≫ U.map (w.mapPow x g) =
      U.map (w.mapPow x (void 1)) ≫ w.inject x 0
    rw [mapPow_hit _ _ _ rfl, ← assoc,
      void_eq (tail g) (shift (void 1)), mapPow_shift]
  s_comp_δ₀ n := w.inj_shift x (n+1)
  s_comp_δ n i := by
    have h := w.mapPow_add x (δ i)
    rw [SimplicialTotal.Extra.add_δ] at h
    exact h
  s_comp_σ n i := by
    have h := w.mapPow_add x (σ i)
    rw [SimplicialTotal.Extra.add_σ] at h
    exact h

variable {E : Type*} [Category* E]

lemma iso_aug_app (P : D ⥤ E) (h : ∀ y : C, IsIso (P.map (w.incl y))) (i) :
    IsIso (P.map (U.map ((w.augmentation x).app i))) := by
  suffices ∀ n, IsIso (P.map (U.map (w.mapPow x (void n)))) from this _
  intro n
  induction n with
  | zero =>
    rw [mapPow, U.map_id, P.map_id]
    infer_instance
  | succ n ih =>
    have e := congrArg P.map (w.mapPow_shift x (void n))
    rw [P.map_comp] at e
    have : IsIso (P.map (w.inject x n)) := h _
    rw [void_eq (void _) (shift (void n))]
    exact IsIso.of_isIso_fac_left e

end FreeExtension

end

end OAI.CategoryTheory.DG.BarResolution

/-! Free frame (unit a bare arrow). -/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

namespace OplaxLift

open DGModule

def tensorVertical {A B : DG.DGCat} {M M' : DGModule A} {N N' : DGModule B}
    (f : M ⟶ M') (g : N ⟶ N') :
    externalTensor M N ⟶ externalTensor M' N' where
  app a := Tensor.map (f.app a.1) (g.app a.2)
  linear {a b} x m := by
    let u := externalMapOver (f := 𝟙 A) (g := 𝟙 B) (P := M') (R := N') f g
    refine (u.linear x m).trans ?_
    change ((externalTensor M' N').act a b).e ((𝟙 A ⊗ₘ 𝟙 B).map a b x) _ = _
    have : HEq ((𝟙 A ⊗ₘ 𝟙 B).map a b x) x := by rw [id_tensorHom_id]; rfl
    rw [eq_of_heq this]; rfl

namespace FreeLift

variable (s : OplaxLift)

def liftData : Data where
  M X := freeSum (s.fiberObj X)
  map {_ Y} f := descFreeSum _ fun a =>
    s.mapPiece f a ≫ insertFreeSum (s.fiberObj Y) (mapIndex f a)
  unit := descFreeSum _ fun _ => s.unitComponent
  pair X Y := descFreeSum _ fun a =>
    s.tensorComponent X Y a.1 a.2 ≫
      (insertFreeSum (s.fiberObj X) a.1 ⊗ₘ insertFreeSum (s.fiberObj Y) a.2)

def generator (X a) : s.fiberObj X a ⟶ (liftData s).fiberObj X a :=
  insertFreeSum _ _

variable {X Y Z : TotalRep}

@[reassoc]
lemma generator_mapPiece (f : X ⟶ Y) (a) :
    generator s X a ≫ (liftData s).mapPiece f a = s.mapPiece f a ≫ generator s Y (mapIndex f a) :=
  descFreeSum_fac _ (M := restrict f.base ((liftData s).M Y))
    (fun a => s.mapPiece f a ≫ generator s Y (mapIndex f a)) _

lemma generator_unit :
    generator s (𝟙_ TotalRep) () ≫ (liftData s).unitComponent = s.unitComponent :=
  descFreeSum_fac _ (M := rep (𝟙_ TotalRep)) (fun _ => s.unitComponent) _

@[reassoc]
lemma generator_tensorComponent (X Y a b) :
    generator s (X ⊗ Y) (a, b) ≫ (liftData s).tensorComponent X Y a b =
      s.tensorComponent X Y a b ≫ (generator s X a ⊗ₘ generator s Y b) :=
  descFreeSum_fac _ (M := externalTensor ((liftData s).M X) ((liftData s).M Y))
    (fun a => s.tensorComponent X Y a.1 a.2 ≫ (generator s X a.1 ⊗ₘ generator s Y a.2)) _

lemma test (X : TotalRep) {P : DGModule X.base}
    {u v : (liftData s).M X ⟶ P}
    (h : ∀ i, generator s X i ≫ (ev i).map u = generator s X i ≫ (ev i).map v) :
    u = v :=
  freeSum_ext _ h

attribute [local irreducible] liftData generator

lemma id (X) : (liftData s).map (𝟙 X) = 𝟙 _ := by
  refine test s X (fun i => ?_)
  change generator s X i ≫ (liftData s).mapPiece _ i = _
  rw [generator_mapPiece, s.id]; rfl

lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (liftData s).map (f ≫ g) = overComp ((liftData s).map f) ((liftData s).map g) := by
  refine test s X fun i => ?_
  change _ ≫ (liftData s).mapPiece (f ≫ g) i = _ ≫ (liftData s).mapPiece f i ≫
    (liftData s).mapPiece g _
  rw [generator_mapPiece, s.comp, generator_mapPiece_assoc, generator_mapPiece]; rfl

lemma natural {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (liftData s).pair X Y ≫ externalMapOver ((liftData s).map f) ((liftData s).map g) =
    (liftData s).map (f ⊗ₘ g) ≫ (pull (f ⊗ₘ g).base).map ((liftData s).pair X' Y') := by
  apply test s (X ⊗ Y)
  rintro ⟨a, b⟩
  change _ ≫ (liftData s).tensorComponent X Y a b ≫ ((liftData s).mapPiece f a ⊗ₘ
      (liftData s).mapPiece g b) =
    _ ≫ (liftData s).mapPiece (f ⊗ₘ g) (a, b) ≫ (liftData s).tensorComponent X' Y' _ _
  rw [generator_tensorComponent_assoc, tensorHom_comp_tensorHom, generator_mapPiece,
      generator_mapPiece,
    ← tensorHom_comp_tensorHom, ← Category.assoc, s.natural,
    generator_mapPiece_assoc]
  rw [Category.assoc, ← generator_tensorComponent]; rfl

lemma left (X) :
    leftInv ((liftData s).M X) =
      (liftData s).map (λ_ X).inv ≫
        (pull (λ_ X).inv.base).map
          ((liftData s).pair _ X ≫ tensorVertical (liftData s).unit (𝟙 _)) := by
  apply test s X
  intro a
  change generator s X a ≫ (λ_ _).inv =
    _ ≫ (liftData s).mapPiece (λ_ X).inv a ≫ (liftData s).tensorComponent (𝟙_ TotalRep) X () a ≫
      (liftData s).unitComponent ▷ₘ _
  rw [leftUnitor_inv_naturality, s.left,
    generator_mapPiece_assoc]

  change _ = _ ≫ generator s (𝟙_ TotalRep ⊗ X) ((), a) ≫ _
  rw [generator_tensorComponent_assoc]
  simp only [Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    generator_unit, comp_id, id_comp]

lemma right (X) :
    rightInv ((liftData s).M X) =
      (liftData s).map (ρ_ X).inv ≫
        (pull (ρ_ X).inv.base).map
          ((liftData s).pair X _ ≫ tensorVertical (𝟙 _) (liftData s).unit) := by
  apply test s X
  intro a
  change generator s X a ≫ (ρ_ _).inv =
    _ ≫ (liftData s).mapPiece (ρ_ X).inv a ≫ (liftData s).tensorComponent X (𝟙_ TotalRep) a () ≫
      _ ◁ₘ (liftData s).unitComponent
  rw [rightUnitor_inv_naturality, s.right, generator_mapPiece_assoc]
  change _ = _ ≫ generator s (X ⊗ 𝟙_ TotalRep) (a, ()) ≫ _
  rw [generator_tensorComponent_assoc]
  simp only [Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    generator_unit, comp_id, id_comp]

lemma assoc (X Y Z) :
    (liftData s).pair (X ⊗ Y) Z ≫ tensorVertical ((liftData s).pair X Y) (𝟙 _) ≫ DGModule.assoc .. =
      (liftData s).map (α_ X Y Z).hom ≫
        (pull (α_ X Y Z).hom.base).map
          ((liftData s).pair X (Y ⊗ Z) ≫ tensorVertical (𝟙 _) ((liftData s).pair Y Z)) := by
  apply test s ((X ⊗ Y) ⊗ Z)
  rintro ⟨⟨a, b⟩, c⟩
  change _ ≫ (liftData s).tensorComponent (X ⊗ Y) Z (a, b) c ≫
      (liftData s).tensorComponent X Y a b ▷ₘ _ ≫ (α_ _ _ _).hom =
    _ ≫ (liftData s).mapPiece (α_ X Y Z).hom ((a, b), c) ≫
      (liftData s).tensorComponent X (Y ⊗ Z) a (b, c) ≫ _ ◁ₘ (liftData s).tensorComponent Y Z b c

  rw [generator_mapPiece_assoc]
  change _ = _ ≫ generator s (X ⊗ (Y ⊗ Z)) (a, (b, c)) ≫ _
  rw [generator_tensorComponent_assoc, generator_tensorComponent_assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, generator_tensorComponent, generator_tensorComponent]
  have flip {P Q : Cochain} (f : P ⟶ Q) : f ≫ 𝟙 _ = 𝟙 _ ≫ f := rfl
  rw [flip (generator s X a), flip (generator s Z c),
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    tensorHom_id, id_tensorHom, Category.assoc, associator_naturality,
    reassoc_of% (s.assoc ..)]
  rfl

def oplaxLift : OplaxLift where
  toData := liftData s
  id X a := congrArg (ev a).map (id s X)
  comp f g a := congrArg (ev a).map (comp s f g)
  natural {X Y _ _} f g a b :=
    congrArg (ev (A := (X ⊗ Y).base) (a, b)).map (natural s f g)
  left X a := congrArg (ev a).map (FreeLift.left s X)
  right X a := congrArg (ev a).map (FreeLift.right s X)
  assoc X Y Z a b c :=
    congrArg (ev (A := ((X ⊗ Y) ⊗ Z).base) ((a, b), c)).map (FreeLift.assoc s X Y Z)

def incl : FiberMap s (oplaxLift s) where
  app := generator s
  comm f a := (generator_mapPiece s f a).symm
  unitComponent := generator_unit s
  tensorComponent := generator_tensorComponent s

end FreeLift

end OplaxLift

end

end OAI.CategoryTheory.DG.BarResolution

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category

namespace OplaxLift

open DGModule

namespace FreeLift

variable {s t : OplaxLift} (k : FiberMap s t)

def lift (X) : (liftData s).M X ⟶ t.M X :=
  descFreeSum _ (k.app X)

def unitMap (X a) : (liftData s).fiberObj X a ⟶ t.fiberObj X a :=
  (ev a).map (lift k X)

@[reassoc]
lemma generator_unitMap (X a) :
    generator s X a ≫ unitMap k X a = k.app X a :=
  descFreeSum_fac _ (M := t.M X) _ _

attribute [local irreducible] liftData generator lift

lemma lift_map {X Y} (f : X ⟶ Y) :
    (liftData s).map f ≫ (pull f.base).map (lift k Y) =
    lift k X ≫ t.map f := by
  apply test s X
  intro a
  change _ ≫ (liftData s).mapPiece f a ≫ unitMap k _ _ = _ ≫ unitMap k X a ≫ t.mapPiece f a
  rw [generator_mapPiece_assoc, generator_unitMap, generator_unitMap_assoc, k.comm]

lemma lift_unit : lift k _ ≫ t.unit = (liftData s).unit := by
  apply test s (𝟙_ TotalRep)
  rintro ⟨⟩
  change _ ≫ unitMap k (𝟙_ TotalRep) () ≫ t.unitComponent = _ ≫ (liftData s).unitComponent
  rw [generator_unit, generator_unitMap_assoc, k.unitComponent]

lemma lift_pair (X Y) :
    lift k (X ⊗ Y) ≫ t.pair X Y =
    (liftData s).pair X Y ≫ tensorVertical (lift k X) (lift k Y) := by
  apply test s (X ⊗ Y)
  rintro ⟨a, b⟩
  change _ ≫ unitMap k (X ⊗ Y) (a, b) ≫ t.tensorComponent X Y a b =
    _ ≫ (liftData s).tensorComponent X Y a b ≫ (unitMap k X a ⊗ₘ unitMap k Y b)
  rw [generator_tensorComponent_assoc, tensorHom_comp_tensorHom, generator_unitMap,
      generator_unitMap,
    generator_unitMap_assoc, k.tensorComponent]

def bind : oplaxLift s ⟶ t where
  app := unitMap k
  linear X := (lift k X).linear
  comm f a := congrArg (ev a).map (lift_map k f)
  unitComponent := congrArg (ev (A := (𝟙_ TotalRep).base) ()).map (lift_unit k)
  tensorComponent X Y a b :=
    congrArg (ev (A := (X ⊗ Y).base) (a, b)).map (lift_pair k X Y)

lemma eta {f g : oplaxLift s ⟶ t} (h : (incl s).seq f.toFiberMap = (incl s).seq g.toFiberMap) :
    f = g := by
  apply OplaxLift.Hom.ext
  funext X
  have e : f.module X = g.module X :=
    test s X fun a => congrArg (fun b => FiberMap.app b X a) h
  exact congrArg DGModule.Hom.app e

end FreeLift

structure UnderlyingLift where
  obj : OplaxLift

instance : Category UnderlyingLift where
  Hom s t := FiberMap s.obj t.obj
  id _ := FiberMap.id _
  comp := FiberMap.seq
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forgetLinearity : OplaxLift ⥤ UnderlyingLift where
  obj s := ⟨s⟩
  map f := f.toFiberMap
  map_id _ := rfl
  map_comp _ _ := rfl

def evaluation (X : TotalRep) (a : Index X) : UnderlyingLift ⥤ Cochain where
  obj s := s.obj.fiberObj X a
  map f := f.app X a
  map_id _ := rfl
  map_comp _ _ := rfl

def freeExtension : FreeExtension forgetLinearity where
  free := FreeLift.oplaxLift
  incl := FreeLift.incl
  bind := FreeLift.bind
  ext := FreeLift.eta
  fac k := FiberMap.ext (funext fun X => funext fun a => FreeLift.generator_unitMap k X a)

variable (s : OplaxLift)

def bars := freeExtension.bar s

def counit : s.bars ⟶ (SimplicialObject.const OplaxLift).obj s :=
  freeExtension.augmentation s

lemma hp_bars (i X) : ((s.bars.obj i).M X).ProjectivelyCofibrant :=
  projCof_freeSum _

lemma iso_counit (i) :
    IsIso ((evaluation (𝟙_ TotalRep) ()).map (forgetLinearity.map (s.counit.app i))) :=
  freeExtension.iso_aug_app s (evaluation (𝟙_ TotalRep) ()) (fun t => iso_scalar_insertFreeSum
      (t.M (𝟙_ TotalRep))) i

end OplaxLift

end

end OAI.CategoryTheory.DG.BarResolution
