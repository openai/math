import OAI.CategoryTheory.HorizontalBar.UniversalBar

/-!
Horizontal algebras and bimodules admit lengthwise external tensor products compatible with bar
presentations.
-/

/-! Pointwise in lengths. -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

local instance muIso (X Y Z W : BigradedDG.Morita.DGAlgebra) : IsIso (tensorμ X Y Z W) := by
  unfold tensorμ; infer_instance

namespace SegalData

def pair {x y : ℕ → BigradedDG.Morita.DGAlgebra} {e : x 0 ≅ 𝟙_ BigradedDG.Morita.DGAlgebra}
    {f : y 0 ≅ 𝟙_ BigradedDG.Morita.DGAlgebra}
    (b : SegalData x e) (c : SegalData y f) :
    SegalData (fun n => x n ⊗ y n) ((e ⊗ᵢ f) ≪≫ λ_ _) where
  act w := b.act w ⊗ₘ c.act w
  split i j h := (b.split i j h ⊗ₘ c.split i j h) ≫ tensorμ _ _ _ _
  act_id i := by rw [b.act_id,c.act_id,id_tensorHom_id]
  act_seq u v := by rw [b.act_seq,c.act_seq,tensorHom_comp_tensorHom]
  act_split h k s := by monoidal_diagram_light [b.act_split h k s,c.act_split h k s]
  split_zero i := by monoidal_diagram_light [b.split_zero,c.split_zero]
  zero_split i := by monoidal_diagram_light [b.zero_split,c.zero_split]
  coassoc i j k a d p q h t := by
    monoidal_diagram_light [b.coassoc i j k a d p q h t, c.coassoc i j k a d p q h t]
  weakEq i j h := ((b.weakEq i j h).tensor (c.weakEq i j h)).comp (.iso _)

def tensorUnit : SegalData (fun _ => 𝟙_ BigradedDG.Morita.DGAlgebra) (.refl _) where
  act _ := 𝟙 _
  split _ _ _ := (λ_ _).inv
  act_id _ := rfl
  act_seq _ _ := InitialUnit.uniq ..
  act_split _ _ _ := InitialUnit.uniq ..

  split_zero _ := InitialUnit.uniq ..
  zero_split _ := InitialUnit.uniq ..
  coassoc _ _ _ _ _ _ _ _ _ := InitialUnit.uniq ..
  weakEq _ _ _ := .iso _

end SegalData

variable {A B C D : BarAlgebra}

namespace BarAlgebra

def pair (A B : BarAlgebra) : BarAlgebra where
  obj n := A.obj n ⊗ B.obj n
  unitIso := (A.unitIso ⊗ᵢ B.unitIso) ≪≫ λ_ _
  forward := A.forward.pair B.forward
  backward := A.backward.pair B.backward
  backward_act w := congrArg₂ tensorHom (A.backward_act w) (B.backward_act w)
  backward_split i j h k := by
    simp only [SegalData.pair]
    monoidal_diagram_light [A.backward_split i j h k, B.backward_split i j h k]

def tensorUnit : BarAlgebra where
  obj _ := 𝟙_ BigradedDG.Morita.DGAlgebra
  unitIso := .refl _
  forward := SegalData.tensorUnit
  backward := SegalData.tensorUnit
  backward_act _ := InitialUnit.uniq ..
  backward_split _ _ _ _ := InitialUnit.uniq ..

def paired (f : A ⟶ B) (g : C ⟶ D) : pair A C ⟶ pair B D where
  app n := f.app n ⊗ₘ g.app n
  act w := by
    simp only [pair, SegalData.pair]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.act, g.act]
  split i j h := by
    simp only [pair, SegalData.pair]
    monoidal_diagram_light [f.split i j h, g.split i j h]

def pointIso (e : ∀ n, A.obj n ≅ B.obj n)
    (act : ∀ {i j} (w : ActiveMap i j), A.forward.act w ≫ (e j).hom = (e i).hom ≫ B.forward.act w)
    (peel : ∀ {n} (i j : ℕ) (h : i+j = n),
      (e n).hom ≫ B.forward.split i j h = A.forward.split i j h ≫ ((e i).hom ⊗ₘ (e j).hom)) :
    A ≅ B where
  hom := ⟨_, act, peel⟩
  inv := {
    app n := (e n).inv
    act := by
      intro i j w
      rw [← cancel_epi (e i).hom, Iso.hom_inv_id_assoc, ←assoc,
        ← act, assoc, Iso.hom_inv_id, comp_id]
    split := by
      intro n i j h
      rw [← cancel_epi (e n).hom, Iso.hom_inv_id_assoc, ←assoc, peel, assoc,
        tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, comp_id] }
  hom_inv_id := Map.ext fun n => (e n).hom_inv_id
  inv_hom_id := Map.ext fun n => (e n).inv_hom_id

def struct_alpha (A B C : BarAlgebra) : pair (pair A B) C ≅ pair A (pair B C) :=
  pointIso (fun n => α_ (A.obj n) (B.obj n) (C.obj n))
    (by intros; simp only [pair, SegalData.pair]; monoidal_diagram_light)
    (by intros; simp only [pair, SegalData.pair]; monoidal_diagram_light)

def struct_lambda (A : BarAlgebra) : pair tensorUnit A ≅ A :=
  pointIso (fun n => λ_ (A.obj n))
    (by intros; simp only [pair, SegalData.pair, tensorUnit, SegalData.tensorUnit]; monoidal_diagram_light)
    (by intros; simp only [pair, SegalData.pair, tensorUnit, SegalData.tensorUnit]; monoidal_diagram_light)

def struct_rho (A : BarAlgebra) : pair A tensorUnit ≅ A :=
  pointIso (fun n => ρ_ (A.obj n))
    (by intros; simp only [pair, SegalData.pair, tensorUnit, SegalData.tensorUnit]; monoidal_diagram_light)
    (by intros; simp only [pair, SegalData.pair, tensorUnit, SegalData.tensorUnit]; monoidal_diagram_light)

def struct_beta (A B : BarAlgebra) : pair A B ≅ pair B A :=
  pointIso (fun n => β_ (A.obj n) (B.obj n))
    (by intros; simp only [pair, SegalData.pair]; monoidal_diagram_light)
    (by intros; simp only [pair, SegalData.pair]; monoidal_diagram_light)

@[instance_reducible] private def monoidalStruct : MonoidalCategoryStruct BarAlgebra where
  tensorObj := pair
  tensorUnit := tensorUnit
  whiskerLeft A _ _ f := paired (𝟙 A) f
  whiskerRight f B := paired f (𝟙 B)
  tensorHom := paired
  associator := struct_alpha
  leftUnitor := struct_lambda
  rightUnitor := struct_rho

instance : MonoidalCategory BarAlgebra :=
  @MonoidalCategory.mk _ _ monoidalStruct
    (fun f g => Map.ext fun n => tensorHom_def (f.app n) (g.app n))
    (fun A B => Map.ext fun n => id_tensorHom_id (A.obj n) (B.obj n))
    (fun f g h k => Map.ext fun n =>
      tensorHom_comp_tensorHom (f.app n) (g.app n) (h.app n) (k.app n))
    (fun A B => Map.ext fun n => whiskerLeft_id (A.obj n) (B.obj n))
    (fun A B => Map.ext fun n => id_whiskerRight (A.obj n) (B.obj n))
    (fun f g h => Map.ext fun n => associator_naturality (f.app n) (g.app n) (h.app n))
    (fun f => Map.ext fun n => leftUnitor_naturality (f.app n))
    (fun f => Map.ext fun n => rightUnitor_naturality (f.app n))
    (fun A B C D => Map.ext fun n => pentagon (A.obj n) (B.obj n) (C.obj n) (D.obj n))
    (fun A B => Map.ext fun n => triangle (A.obj n) (B.obj n))

instance : SymmetricCategory BarAlgebra where
  braiding := struct_beta
  braiding_naturality_left f Z := Map.ext fun n =>
    BraidedCategory.braiding_naturality_left (f.app n) (Z.obj n)
  braiding_naturality_right X _ _ f := Map.ext fun n =>
    BraidedCategory.braiding_naturality_right (X.obj n) (f.app n)
  hexagon_forward A B C := Map.ext fun n =>
    BraidedCategory.hexagon_forward (A.obj n) (B.obj n) (C.obj n)
  hexagon_reverse A B C := Map.ext fun n =>
    BraidedCategory.hexagon_reverse (A.obj n) (B.obj n) (C.obj n)
  symmetry A B := Map.ext fun n =>
    SymmetricCategory.symmetry (A.obj n) (B.obj n)

instance : RelativeTensor BarAlgebra where
  tensor {_ _ _ _} {f g} hf hg :=
    WeakEq.tensor (f := f.app 1) (g := g.app 1) hf hg

instance : InitialUnit BarAlgebra where
  unitMap A := {
    app n := unitMap (A.obj n)
    act _ := InitialUnit.uniq ..
    split _ _ _ := InitialUnit.uniq .. }
  uniq _ _ := Map.ext fun _ => InitialUnit.uniq ..

lemma tensor_app (f : A ⟶ B) (g : C ⟶ D) (n) :
    (f ⊗ₘ g).app n = f.app n ⊗ₘ g.app n := rfl

end BarAlgebra

def derivedEvalOne : Ho BarAlgebra ⥤ Ho BigradedDG.Morita.DGAlgebra :=
  (show Homotopical (BarAlgebra.eval 1) from fun _ _ _ w => w).lift

def evalOne (f : DerivedHom A B) : DerivedHom (A.obj 1) (B.obj 1) :=
  derivedEvalOne.map f

lemma evalOne_id (A : BarAlgebra) : evalOne (𝟙 (Ho.of A)) = 𝟙 _ :=
  derivedEvalOne.map_id _

lemma evalOne_comp (f : DerivedHom A B) (g : DerivedHom B C) :
    evalOne (f ≫ g) = evalOne f ≫ evalOne g :=
  derivedEvalOne.map_comp _ _

instance (f : DerivedHom A B) [IsIso f] : IsIso (evalOne f) :=
  inferInstanceAs (IsIso (derivedEvalOne.map f))

lemma evalOne_ho (f : A ⟶ B) :
    evalOne (ho f) = ho (f.app 1) :=
  (show Homotopical (BarAlgebra.eval 1) from fun _ _ _ w => w).map_ho _

lemma evalOne_left (C : BarAlgebra) (f : DerivedHom A B) :
    evalOne ((Ho.of C) ◁ₘ f) =
      (Ho.of (C.obj 1)) ◁ₘ evalOne f := by
  have := Ho.naturality
    (tensorLeft (Ho.of C) ⋙ derivedEvalOne)
    (derivedEvalOne ⋙ tensorLeft (Ho.of (C.obj 1)))
    (fun _ => 𝟙 _) (fun g => by
      rw [comp_id, id_comp]
      change evalOne ((Ho.of C) ◁ₘ ho g) =
        (Ho.of (C.obj 1)) ◁ₘ evalOne (ho g)
      rw [← ho_left, evalOne_ho, evalOne_ho, ← ho_left]
      rfl) f
  rw [comp_id, id_comp] at this
  exact this

lemma evalOne_right (C : BarAlgebra) (f : DerivedHom A B) :
    evalOne (f ▷ₘ (Ho.of C)) =
      evalOne f ▷ₘ (Ho.of (C.obj 1)) := by
  have := Ho.naturality
    (tensorRight (Ho.of C) ⋙ derivedEvalOne)
    (derivedEvalOne ⋙ tensorRight (Ho.of (C.obj 1)))
    (fun _ => 𝟙 _) (fun g => by
      rw [comp_id, id_comp]
      change evalOne (ho g ▷ₘ (Ho.of C)) =
        evalOne (ho g) ▷ₘ (Ho.of (C.obj 1))
      rw [← ho_right, evalOne_ho, evalOne_ho, ← ho_right]
      rfl) f
  rw [comp_id, id_comp] at this
  exact this

lemma evalOne_tensor (f : DerivedHom A B) (g : DerivedHom C D) :
    evalOne (f ⊗ₘ g) = evalOne f ⊗ₘ evalOne g := by
  rw [tensorHom_def, evalOne_comp, evalOne_left, evalOne_right, tensorHom_def]

def reverseMapFunctor : Ho BarAlgebra ⥤ Ho BarAlgebra :=
  (show Homotopical BarAlgebra.reverse from fun _ _ _ w => w).lift

def reverseMap (f : DerivedHom A B) : DerivedHom A.rev B.rev :=
  reverseMapFunctor.map f

lemma reverseMap_id (A : BarAlgebra) : reverseMap (𝟙 (Ho.of A)) = 𝟙 _ :=
  reverseMapFunctor.map_id _

lemma reverseMap_comp (f : DerivedHom A B) (g : DerivedHom B C) :
    reverseMap (f ≫ g) = reverseMap f ≫ reverseMap g :=
  reverseMapFunctor.map_comp _ _

instance (f : DerivedHom A B) [IsIso f] : IsIso (reverseMap f) :=
  inferInstanceAs (IsIso (reverseMapFunctor.map f))

lemma reverseMap_ho (f : A ⟶ B) :
    reverseMap (ho f) = ho (BarAlgebra.reverse.map f) :=
  (show Homotopical BarAlgebra.reverse from fun _ _ _ w => w).map_ho _

-- Reversing an external tensor gives the external tensor of reversals.
private lemma ho_map_heq {C D : Type*} [Category* C] [Relative C] [Category* D]
    (F G : Ho C ⥤ D) (obj : ∀ X, F.obj (Ho.of X) = G.obj (Ho.of X))
    (map : ∀ {X Y} (f : X ⟶ Y), HEq (F.map (ho f)) (G.map (ho f)))
    {X Y} (f : DerivedHom X Y) : HEq (F.map f) (G.map f) := by
  have sq {W W' Z Z' : D} (w : W = W') (z : Z = Z') (p : W ⟶ Z) (q : W' ⟶ Z') :
      HEq p q ↔ p ≫ eqToHom z = eqToHom w ≫ q := by
    subst W'
    subst Z'
    simp
  exact (sq (obj X) (obj Y) _ _).mpr (Ho.naturality F G (fun x => eqToHom (obj x))
    (fun g => (sq (obj _) (obj _) _ _).mp (map g)) f)

private lemma barAlgebra_hext {A B A' B' : BarAlgebra} (h : A = A') (k : B = B')
    {f : A ⟶ B} {g : A' ⟶ B'} (e : ∀ n, HEq (f.app n) (g.app n)) :
    HEq (ho f) (ho g) := by
  subst A'
  subst B'
  have hg : f = g := BarAlgebra.Map.ext fun n => eq_of_heq (e n)
  rw [hg]

private lemma pair_rev (A B : BarAlgebra) : (A ⊗ B).rev = A.rev ⊗ B.rev := rfl

private lemma rev_left_strict (C : BarAlgebra) (g : A ⟶ B) :
    HEq (reverseMap ((Ho.of C) ◁ₘ ho g)) ((Ho.of C.rev) ◁ₘ reverseMap (ho g)) := by
  rw [← ho_left, reverseMap_ho, reverseMap_ho, ← ho_left]
  exact barAlgebra_hext (pair_rev C A) (pair_rev C B) fun n =>
    HEq.refl (𝟙 (C.obj n) ⊗ₘ g.app n)

private lemma ho_pair_rev (A B : BarAlgebra) :
    reverseMapFunctor.obj ((Ho.of A) ⊗ (Ho.of B)) = (Ho.of A.rev) ⊗ (Ho.of B.rev) :=
  congrArg Ho.of (pair_rev A B)

private lemma reverseMap_left_heq (C : BarAlgebra) (f : DerivedHom A B) :
    HEq (reverseMap ((Ho.of C) ◁ₘ f)) ((Ho.of C.rev) ◁ₘ reverseMap f) :=
  ho_map_heq (tensorLeft (Ho.of C) ⋙ reverseMapFunctor)
    (reverseMapFunctor ⋙ tensorLeft (Ho.of C.rev)) (ho_pair_rev C) (rev_left_strict C) f

private lemma rev_right_strict (C : BarAlgebra) (g : A ⟶ B) :
    HEq (reverseMap (ho g ▷ₘ Ho.of C)) (reverseMap (ho g) ▷ₘ Ho.of C.rev) := by
  rw [← ho_right, reverseMap_ho, reverseMap_ho, ← ho_right]
  exact barAlgebra_hext (pair_rev A C) (pair_rev B C) fun n =>
    HEq.refl (g.app n ⊗ₘ 𝟙 (C.obj n))

private lemma reverseMap_right_heq (C : BarAlgebra) (f : DerivedHom A B) :
    HEq (reverseMap (f ▷ₘ Ho.of C)) (reverseMap f ▷ₘ Ho.of C.rev) :=
  ho_map_heq (tensorRight (Ho.of C) ⋙ reverseMapFunctor)
    (reverseMapFunctor ⋙ tensorRight (Ho.of C.rev)) (fun X => ho_pair_rev X C)
      (rev_right_strict C) f

private lemma comp_heq_of_obj_eq {C : Type*} [Category* C] {X Y Z X' Y' Z' : C}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst X'
  subst Y'
  subst Z'
  rw [eq_of_heq hf, eq_of_heq hg]

private lemma reverseMap_tensor_heq (f : DerivedHom A B) (g : DerivedHom C D) :
    HEq (reverseMap (f ⊗ₘ g)) (reverseMap f ⊗ₘ reverseMap g) := by
  rw [tensorHom_def, reverseMap_comp, tensorHom_def]
  exact comp_heq_of_obj_eq (ho_pair_rev A C) (ho_pair_rev B C) (ho_pair_rev B D)
    (reverseMap_right_heq C f) (reverseMap_left_heq B g)

lemma reverseMap_tensor (f : DerivedHom A B) (g : DerivedHom C D) :
    reverseMap (f ⊗ₘ g) = reverseMap f ⊗ₘ reverseMap g :=
  eq_of_heq (reverseMap_tensor_heq f g)

lemma evalOne_reverseMap (f : DerivedHom A B) : evalOne (reverseMap f) = evalOne f := by
  have := Ho.naturality (reverseMapFunctor ⋙ derivedEvalOne) derivedEvalOne
    (fun _ => 𝟙 _) (fun g => by
      rw [comp_id, id_comp]
      change evalOne (reverseMap (ho g)) = evalOne (ho g)
      rw [reverseMap_ho, evalOne_ho, evalOne_ho]; rfl) f
  rw [comp_id, id_comp] at this
  exact this

lemma reverseMap_twice (f : DerivedHom A B) : reverseMap (reverseMap f) = f := by
  have := Ho.naturality (reverseMapFunctor ⋙ reverseMapFunctor) (𝟭 _)
    (fun _ => 𝟙 _) (fun g => by
      rw [comp_id, id_comp]
      change reverseMap (reverseMap (ho g)) = ho g
      rw [reverseMap_ho, reverseMap_ho]; rfl) f
  rw [comp_id, id_comp] at this
  exact this

end

end OAI.CategoryTheory.HorizontalBar

/-! ## External tensor for bimodules and grafts -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C A' B' C' : BarAlgebra}

attribute [local instance] muIso

namespace BarAlgebra

lemma act_tensor (A B : BarAlgebra) {i j} (w : ActiveMap i j) :
    (A ⊗ B).forward.act w = A.forward.act w ⊗ₘ B.forward.act w := rfl

lemma split_tensor (A B : BarAlgebra) {n} (i j) (h : i+j = n) :
    (A ⊗ B).forward.split i j h =
      (A.forward.split i j h ⊗ₘ B.forward.split i j h) ≫ tensorμ _ _ _ _ := rfl

lemma unitIso_tensor (A B : BarAlgebra) :
    (A ⊗ B).unitIso = (A.unitIso ⊗ᵢ B.unitIso) ≪≫ λ_ _ := rfl

end BarAlgebra

namespace ModuleAction

variable {x y x' y' : ℕ → BigradedDG.Morita.DGAlgebra} (P : ModuleAction A x) (Q : ModuleAction B y)

def extTensor : ModuleAction (A ⊗ B) (fun n => x n ⊗ y n) where
  act f := P.act f ⊗ₘ Q.act f
  split i j h := (P.split i j h ⊗ₘ Q.split i j h) ≫ tensorμ _ _ _ _
  act_id i := by rw [P.act_id,Q.act_id,id_tensorHom_id]
  act_seq f g := by rw [P.act_seq,Q.act_seq,tensorHom_comp_tensorHom]
  act_split h k s := by
    rw [BarAlgebra.act_tensor]
    monoidal_diagram_light [P.act_split h k s, Q.act_split h k s]
  split_zero i := by
    rw [BarAlgebra.unitIso_tensor]
    monoidal_diagram_light [P.split_zero, Q.split_zero]
  coassoc i j k a b p q h t := by
    rw [BarAlgebra.split_tensor]
    monoidal_diagram_light [P.coassoc i j k a b p q h t, Q.coassoc i j k a b p q h t]
  weakEq i j h := ((P.weakEq i j h).tensor (Q.weakEq i j h)).comp (.iso _)

lemma extTensor_act {i j} (f : LastPreserving i j) :
    (P.extTensor Q).act f = P.act f ⊗ₘ Q.act f := rfl

lemma extTensor_split {n} (i j) (h : i+j = n) :
    (P.extTensor Q).split i j h = (P.split i j h ⊗ₘ Q.split i j h) ≫ tensorμ _ _ _ _ := rfl

variable {P Q}

lemma hasUnitLift_extTensor (hP : P.HasUnitLift) (hQ : Q.HasUnitLift) :
    (P.extTensor Q).HasUnitLift := by
  obtain ⟨v⟩ := hP
  obtain ⟨w⟩ := hQ
  exact ⟨{
    app n := v.app n ⊗ₘ w.app n
    act f := by
      rw [BarAlgebra.act_tensor, extTensor_act]
      monoidal_diagram_light [v.act f, w.act f]
    split i j h := by
      rw [BarAlgebra.split_tensor, extTensor_split]
      monoidal_diagram_light [v.split i j h, w.split i j h] }⟩

lemma RespectsAction.extTensor {P' : ModuleAction A' x'} {Q' : ModuleAction B' y'}
    {a : A ⟶ A'} {b : B ⟶ B'}
    {u : ∀ n, x n ⟶ x' n} {v : ∀ n, y n ⟶ y' n}
    (h : P.RespectsAction P' a u) (k : Q.RespectsAction Q' b v) :
    (P.extTensor Q).RespectsAction (P'.extTensor Q') (a ⊗ₘ b) (fun n => u n ⊗ₘ v n) where
  act f := by
    rw [extTensor_act, extTensor_act]
    monoidal_diagram_light [h.act f, k.act f]
  split i j t := by
    rw [extTensor_split, extTensor_split, BarAlgebra.tensor_app]
    monoidal_diagram_light [h.split i j t, k.split i j t]

variable (P Q)

lemma insertUnit_extTensor (n) :
    (P.extTensor Q).insertUnit n = P.insertUnit n ⊗ₘ Q.insertUnit n := by
  have w := (P.extTensor Q).weakEq 0 n (Nat.zero_add n)
  rw [← cancel_mono w.isoHo.hom, w.isoHo_hom, insertUnit_split, extTensor_split]
  have p := P.insertUnit_split n
  have q := Q.insertUnit_split n
  simp only [ho_comp, ho_tensor, ho_tensorμ, ho_inRight] at p q ⊢
  unfold inRight at *
  monoidal_diagram_light +ho +full [p, q, unitMap_tensor (Ho.of (x 0)) (Ho.of (y 0))]

lemma leg_extTensor : (P.extTensor Q).leg = P.leg ⊗ₘ Q.leg := by
  unfold leg
  rw [insertUnit_extTensor, extTensor_act, ho_tensor]
  exact tensorHom_comp_tensorHom ..

end ModuleAction

namespace Bimodule

def extTensor (M : Bimodule A B) (N : Bimodule A' B') :
    Bimodule (A ⊗ A') (B ⊗ B') where
  obj l r := M.obj l r ⊗ N.obj l r
  leftAction r := (M.leftAction r).extTensor (N.leftAction r)
  rightAction l := (M.rightAction l).extTensor (N.rightAction l)
  hasUnitLiftL := ModuleAction.hasUnitLift_extTensor M.hasUnitLiftL N.hasUnitLiftL
  hasUnitLiftR := ModuleAction.hasUnitLift_extTensor M.hasUnitLiftR N.hasUnitLiftR
  act_act f g := by
    simp only [ModuleAction.extTensor_act]
    monoidal_diagram_light [M.act_act f g, N.act_act f g]
  actL f i j h := by
    simp only [ModuleAction.extTensor_act, ModuleAction.extTensor_split]
    monoidal_diagram_light [M.actL f i j h, N.actL f i j h]
  actR f i j h := by
    simp only [ModuleAction.extTensor_act, ModuleAction.extTensor_split]
    monoidal_diagram_light [M.actR f i j h, N.actR f i j h]
  split_comm i j k l h e := by
    simp only [ModuleAction.extTensor_split]
    monoidal_diagram_light [M.split_comm i j k l h e, N.split_comm i j k l h e]

lemma legR_extTensor (M : Bimodule A B) (N : Bimodule A' B') :
    (M.extTensor N).legR = M.legR ⊗ₘ N.legR :=
  (M.rightAction 0).leg_extTensor (N.rightAction 0)

variable {M : Bimodule A B} {M' : Bimodule A' B'}

def HomOver.extTensor {D D' : BarAlgebra} {N : Bimodule C D} {N' : Bimodule C' D'}
    {a : A ⟶ C} {a' : A' ⟶ C'} {b : B ⟶ D} {b' : B' ⟶ D'}
    (u : M.HomOver N a b) (v : M'.HomOver N' a' b') :
    (M.extTensor M').HomOver (N.extTensor N') (a ⊗ₘ a') (b ⊗ₘ b') where
  app l r := u.app l r ⊗ₘ v.app l r
  left r := (u.left r).extTensor (v.left r)
  right l := (u.right l).extTensor (v.right l)

def extTensorMap {N : Bimodule A B} {N' : Bimodule A' B'} (u : M ⟶ N) (v : M' ⟶ N') :
    M.extTensor M' ⟶ N.extTensor N' :=
  (u.extTensor v).change (id_tensorHom_id ..) (id_tensorHom_id ..)

universe u v

def extTensorDiagram {I : Type u} [Category.{v} I] (Y : I ⥤ Bimodule A B)
    (Y' : I ⥤ Bimodule A' B') :
    I ⥤ Bimodule (A ⊗ A') (B ⊗ B') where
  obj i := (Y.obj i).extTensor (Y'.obj i)
  map f := extTensorMap (Y.map f) (Y'.map f)
  map_id i := by
    rw [Y.map_id, Y'.map_id]
    exact HomOver.ext fun l r => id_tensorHom_id ((Y.obj i).obj l r) ((Y'.obj i).obj l r)
  map_comp f g := by
    rw [Y.map_comp, Y'.map_comp]
    exact HomOver.ext fun l r =>
      (tensorHom_comp_tensorHom
        ((Y.map f).app l r) ((Y'.map f).app l r)
        ((Y.map g).app l r) ((Y'.map g).app l r)).symm

end Bimodule

namespace BarPresentation

variable {M : Bimodule A B} {N : Bimodule B.rev C} {Y : SimplexOp ⥤ Bimodule A C}
    {M' : Bimodule A' B'} {N' : Bimodule B'.rev C'} {Y' : SimplexOp ⥤ Bimodule A' C'}

private def partnerExtTensor (N : Bimodule B.rev C) (N' : Bimodule B'.rev C') :
    Bimodule (B ⊗ B').rev (C ⊗ C') := N.extTensor N'

private def extTensorBarPresentation (g : BarPresentation M N Y) (g' : BarPresentation M' N' Y') :
    BarPresentation (M.extTensor M') (partnerExtTensor N N') (Bimodule.extTensorDiagram Y Y') where
  cut l r i j h := (g.cut l r i j h ⊗ₘ g'.cut l r i j h) ≫ tensorμ _ _ _ _
  weakEq l r i j h :=
    ((g.weakEq l r i j h).tensor (g'.weakEq l r i j h)).comp (.iso _)

  match_cut l r i t j a b ha hb p q := by
    dsimp only [partnerExtTensor, Bimodule.extTensor, ModuleAction.extTensor]
    monoidal_diagram_light [g.match_cut l r i t j a b ha hb p q, g'.match_cut l r i t j a b ha hb p q]
  move := by
    intro l r n m i j i' j' f u v s
    change ((Y.map f.toHom).app l r ⊗ₘ (Y'.map f.toHom).app l r) ≫ _ = _
    dsimp only [partnerExtTensor, Bimodule.extTensor, ModuleAction.extTensor]
    monoidal_diagram_light [g.move l r s, g'.move l r s]
  actL f r i j h := by
    dsimp only [partnerExtTensor, Bimodule.extTensorDiagram, Bimodule.extTensor,
        ModuleAction.extTensor]
    monoidal_diagram_light [g.actL f r i j h, g'.actL f r i j h]
  actR f l i j h := by
    dsimp only [partnerExtTensor, Bimodule.extTensorDiagram, Bimodule.extTensor,
        ModuleAction.extTensor]
    monoidal_diagram_light [g.actR f l i j h, g'.actR f l i j h]
  splitL l l' r i j p q := by
    dsimp only [partnerExtTensor, Bimodule.extTensorDiagram, Bimodule.extTensor,
        ModuleAction.extTensor]
    monoidal_diagram_light [g.splitL l l' r i j p q, g'.splitL l l' r i j p q]
  splitR l r r' i j p q := by
    dsimp only [partnerExtTensor, Bimodule.extTensorDiagram, Bimodule.extTensor,
        ModuleAction.extTensor]
    monoidal_diagram_light [g.splitR l r r' i j p q, g'.splitR l r r' i j p q]

def extTensor (g : BarPresentation M N Y) (g' : BarPresentation M' N' Y') :
    BarPresentation (M.extTensor M') (N.extTensor N') (Bimodule.extTensorDiagram Y Y') :=
  extTensorBarPresentation g g'

end BarPresentation

end

end OAI.CategoryTheory.HorizontalBar
