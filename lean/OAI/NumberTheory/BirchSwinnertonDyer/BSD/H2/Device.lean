module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Devices

Objects of a symmetric monoidal category carry metric spaces, with
a coherent isometric action and product of states. Used for the metric/tensor
part of Raw geometry and for the EA lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2

universe u v w

structure Device (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  pt : C → Type w
  [metric (A : C) : MetricSpace (pt A)]
  act {A B : C} (e : A ≅ B) : pt A → pt B
  ten {A B : C} : pt A → pt B → pt (A ⊗ B)
  act_refl {A : C} (x : pt A) : act (Iso.refl _) x = x
  act_trans {A B D : C} (e : A ≅ B) (f : B ≅ D) (x : pt A) :
    act (e ≪≫ f) x = act f (act e x)
  dist_act {A B : C} (e : A ≅ B) (x y : pt A) :
    dist (act e x) (act e y) = dist x y
  dist_ten_left {A B : C} (x : pt A) (y y' : pt B) :
    dist (ten x y) (ten x y') = dist y y'
  dist_ten_right {A B : C} (x x' : pt A) (y : pt B) :
    dist (ten x y) (ten x' y) = dist x x'

  act_tensor {A B A' B' : C} (e : A ≅ A') (f : B ≅ B') (x : pt A) (y : pt B) :
    act (e ⊗ᵢ f) (ten x y) = ten (act e x) (act f y)
  act_assoc {A B D : C} (x : pt A) (y : pt B) (z : pt D) :
    act (α_ A B D) (ten (ten x y) z) = ten x (ten y z)
  act_braid {A B : C} (x : pt A) (y : pt B) :
    act (β_ A B) (ten x y) = ten y x

scoped notation:74 e:75 " ◃ " x:74 => Device.act _ e x
scoped notation:70 x:71 " ⊗ₛ " y:70 => Device.ten _ x y

namespace Device

attribute [instance] metric
attribute [simp] act_refl act_trans dist_act dist_ten_left dist_ten_right
  act_tensor act_assoc act_braid

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {A B A' B' D : C} {X : Device C}

@[simp] theorem symm_act_act (e : A ≅ B) (x : X.pt A) : e.symm ◃ e ◃ x = x := by
  rw [← act_trans]; simp

@[simp] theorem act_symm_act (e : A ≅ B) (x : X.pt B) : e ◃ e.symm ◃ x = x :=
  symm_act_act e.symm x

def iso (X : Device C) (e : A ≅ B) : X.pt A ≃ᵢ X.pt B where
  toFun := X.act e
  invFun := X.act e.symm
  left_inv x := symm_act_act e x
  right_inv x := act_symm_act e x
  isometry_toFun := Isometry.of_dist_eq (X.dist_act e)

theorem act_injective (X : Device C) (e : A ≅ B) : Function.Injective (X.act e) :=
  (X.iso e).injective

@[simp] theorem act_inj (e : A ≅ B) (x y : X.pt A) : e ◃ x = e ◃ y ↔ x = y :=
  (X.act_injective e).eq_iff

theorem act_eq_iff (e : A ≅ B) (x : X.pt A) (y : X.pt B) : e ◃ x = y ↔ x = e.symm ◃ y := by
  rw [← act_inj e x, act_symm_act]

/-- Rewrite actions using coherence identities on the underlying morphisms. -/
theorem act_congr {e f : A ≅ B} (h : e.hom = f.hom) (x : X.pt A) :
    e ◃ x = f ◃ x := by
  rw [show e = f from Iso.ext h]

@[simp] theorem act_assoc_symm (x : X.pt A) (y : X.pt B) (z : X.pt D) :
    (α_ A B D).symm ◃ (x ⊗ₛ y ⊗ₛ z) = (x ⊗ₛ y) ⊗ₛ z := by
  rw [act_eq_iff]; simp

@[simp] theorem act_braid_symm (x : X.pt A) (y : X.pt B) :
    (β_ B A).symm ◃ (x ⊗ₛ y) = y ⊗ₛ x := by
  rw [act_eq_iff]; simp

@[simp] theorem act_whiskerLeft (f : B ≅ B') (x : X.pt A) (y : X.pt B) :
    whiskerLeftIso A f ◃ (x ⊗ₛ y) = x ⊗ₛ f ◃ y := by
  rw [show whiskerLeftIso A f = Iso.refl A ⊗ᵢ f by ext; simp]
  rw [act_tensor, act_refl]

@[simp] theorem act_whiskerRight (e : A ≅ A') (x : X.pt A) (y : X.pt B) :
    whiskerRightIso e B ◃ (x ⊗ₛ y) = e ◃ x ⊗ₛ y := by
  rw [show whiskerRightIso e B = e ⊗ᵢ Iso.refl B by ext; simp]
  rw [act_tensor, act_refl]

theorem isometry_act (X : Device C) (e : A ≅ B) : Isometry (X.act e) :=
  (X.iso e).isometry

@[continuity, fun_prop] theorem continuous_act (X : Device C) (e : A ≅ B) : Continuous (X.act e) :=
  (X.isometry_act e).continuous

theorem isometry_ten_left (x : X.pt A) (B : C) :
    Isometry (fun y : X.pt B => x ⊗ₛ y) :=
  Isometry.of_dist_eq (X.dist_ten_left x)

theorem isometry_ten_right (A : C) (y : X.pt B) :
    Isometry (fun x : X.pt A => x ⊗ₛ y) :=
  Isometry.of_dist_eq (fun _ _ => X.dist_ten_right ..)

@[simp] theorem ten_left_inj (x : X.pt A) (y y' : X.pt B) :
    x ⊗ₛ y = x ⊗ₛ y' ↔ y = y' :=
  (isometry_ten_left x B).injective.eq_iff

@[simp] theorem ten_right_inj (x x' : X.pt A) (y : X.pt B) :
    x ⊗ₛ y = x' ⊗ₛ y ↔ x = x' :=
  (isometry_ten_right A y).injective.eq_iff

theorem dist_ten_le (x x' : X.pt A) (y y' : X.pt B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ≤ dist x x' + dist y y' := by
  simpa using dist_triangle (x ⊗ₛ y) (x' ⊗ₛ y) (x' ⊗ₛ y')

theorem lipschitz_ten (X : Device C) (A B : C) :
    LipschitzWith 2 (fun p : X.pt A × X.pt B => p.1 ⊗ₛ p.2) := by
  refine LipschitzWith.of_dist_le_mul (fun p q => (dist_ten_le ..).trans ?_)
  rw [NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

@[fun_prop] theorem continuous_ten (X : Device C) (A B : C) :
    Continuous (fun p : X.pt A × X.pt B => p.1 ⊗ₛ p.2) :=
  (X.lipschitz_ten A B).continuous

variable {R : Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
open Functor.LaxMonoidal Functor.Monoidal

/-- Pull back along a braided functor. -/
def pull (X : Device R) (F : C ⥤ R) [F.Braided] : Device C where
  pt A := X.pt (F.obj A)
  act e x := F.mapIso e ◃ x
  ten x y := μIso F _ _ ◃ (x ⊗ₛ y)
  act_refl _ := by simp
  act_trans _ _ _ := by rw [Functor.mapIso_trans, act_trans]
  dist_act _ _ _ := dist_act ..
  dist_ten_left _ _ _ := by simp
  dist_ten_right _ _ _ := by simp
  act_tensor e f x y := by
    rw [← act_tensor, ← act_trans, ← act_trans]
    exact act_congr (μ_natural F e.hom f.hom).symm _
  act_braid {A B} x y := by
    rw [← act_braid _ x y, ← act_trans, ← act_trans]
    exact act_congr (Functor.LaxBraided.braided (F := F) A B) _
  act_assoc {A B D} x y z := by
    rw [← act_whiskerRight, ← act_whiskerLeft, ← act_assoc _ x y z]
    simp only [← act_trans, Iso.trans_assoc]
    exact act_congr (Functor.LaxMonoidal.associativity F A B D) _

/-- One state per object. -/
abbrev Family (X : Device C) := ∀ A, X.pt A

/-- Equivariant, multiplicative family of states. -/
structure Coherent {X : Device C} (c : X.Family) : Prop where
  act {A B : C} (e : A ≅ B) : e ◃ c A = c B
  tensor (A B : C) : c (A ⊗ B) = c A ⊗ₛ c B

def Family.pull {X : Device R} (c : X.Family) (F : C ⥤ R) [F.Braided] :
    (X.pull F).Family := fun A => c (F.obj A)

theorem Coherent.pull {X : Device R} {c : X.Family} (h : Coherent c)
    (F : C ⥤ R) [F.Braided] : Coherent (c.pull F) where
  act e := h.act (F.mapIso e)
  tensor A B :=
    (h.act (μIso F A B)).symm.trans (congrArg (X.act _) (h.tensor _ _))

section Comp

variable {R' : Type*} [Category R'] [MonoidalCategory R'] [SymmetricCategory R']
  (Y : Device R') (F : C ⥤ R) [F.Braided] (G : R ⥤ R') [G.Braided]

theorem pull_comp_act (e : A ≅ B) (x : Y.pt (G.obj (F.obj A))) :
    (Y.pull (F ⋙ G)).act e x = ((Y.pull G).pull F).act e x := rfl

theorem pull_comp_ten (x : Y.pt (G.obj (F.obj A))) (y : Y.pt (G.obj (F.obj B))) :
    (Y.pull (F ⋙ G)).ten x y = ((Y.pull G).pull F).ten x y := by
  change Y.act (μIso (F ⋙ G) A B) (Y.ten x y) =
    G.mapIso (μIso F A B) ◃ μIso G _ _ ◃ (x ⊗ₛ y)
  rw [← act_trans]
  exact act_congr rfl _

end Comp
end Device

section Shuffle

open BraidedCategory
variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- Canonical interchange isomorphism. -/
def shuffle4 (A B D E : C) : (A ⊗ B) ⊗ D ⊗ E ≅ (A ⊗ D) ⊗ B ⊗ E :=
  α_ _ _ _ ≪≫
  (A ◁ᵢ (α_ _ _ _).symm) ≪≫
  (A ◁ᵢ ((β_ B D) ▷ᵢ E)) ≪≫
  (A ◁ᵢ (α_ _ _ _)) ≪≫
  (α_ _ _ _).symm

theorem shuffle4_hom (A B D E : C) :
    (shuffle4 A B D E).hom = tensorμ A B D E := rfl

theorem shuffle4_symm (A B D E : C) :
    (shuffle4 A B D E).symm = shuffle4 A D B E := by
  ext
  simp [shuffle4, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- Swap the two B factors. -/
def flipSnd (A B : C) :
    (A ⊗ B) ⊗ A ⊗ B ≅ (A ⊗ B) ⊗ A ⊗ B :=
  shuffle4 A B A B ≪≫ ((A ⊗ A) ◁ᵢ (β_ B B)) ≪≫ shuffle4 A A B B

theorem flipSnd_symm (A B : C) :
    (flipSnd A B).symm = flipSnd A B := by
  ext
  simp [flipSnd, shuffle4, SymmetricCategory.braiding_swap_eq_inv_braiding]

open Functor.Monoidal Functor.LaxMonoidal
variable {R : Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
variable (F : C ⥤ R) [F.Braided]

def mapFour (A B D E : C) :
    (F.obj A ⊗ F.obj B) ⊗ F.obj D ⊗ F.obj E ≅ F.obj ((A ⊗ B) ⊗ D ⊗ E) :=
  (μIso F _ _ ⊗ᵢ μIso F _ _) ≪≫ μIso F _ _

theorem mapFour_shuffle4 (A B D E : C) :
    mapFour F A B D E ≪≫ F.mapIso (shuffle4 A B D E) =
      shuffle4 .. ≪≫ mapFour F A D B E := by
  ext
  simp only [mapFour, Iso.trans_hom, Category.assoc]
  exact (tensorμ_comp_μ_tensorHom_μ_comp_μ F A B D E).symm

private theorem mapFour_braid (A B : C) :
    mapFour F A A B B ≪≫ F.mapIso ((A ⊗ A) ◁ᵢ (β_ B B)) =
      (_ ◁ᵢ (β_ (F.obj B) (F.obj B))) ≪≫ mapFour F A A B B := by
  ext
  simp only [mapFour, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom,
    tensorIso_hom, μIso_hom, Category.assoc]
  rw [← μ_natural_right, tensorHom_comp_whiskerLeft_assoc,
    whiskerLeft_comp_tensorHom_assoc, Functor.LaxBraided.braided]

theorem mapFour_flipSnd (A B : C) :
    mapFour F A B A B ≪≫ F.mapIso (flipSnd A B) =
      flipSnd .. ≪≫ mapFour F A B A B := by
  unfold flipSnd
  rw [Functor.mapIso_trans, ← Iso.trans_assoc, mapFour_shuffle4, Iso.trans_assoc,
      Iso.trans_assoc]
  congr 1
  rw [Functor.mapIso_trans, ← Iso.trans_assoc, mapFour_braid, Iso.trans_assoc,
      mapFour_shuffle4, Iso.trans_assoc]

namespace Device

variable {A B D E : C} {X : Device C} {Y : Device R}

@[simp] theorem act_shuffle4 (a : X.pt A) (b : X.pt B) (d : X.pt D) (e : X.pt E) :
    shuffle4 .. ◃ ((a ⊗ₛ b) ⊗ₛ d ⊗ₛ e) = (a ⊗ₛ d) ⊗ₛ b ⊗ₛ e := by
  simp [shuffle4]

@[simp] theorem act_flipSnd (a a' : X.pt A) (b b' : X.pt B) :
    flipSnd .. ◃ ((a ⊗ₛ b) ⊗ₛ a' ⊗ₛ b') = (a ⊗ₛ b') ⊗ₛ a' ⊗ₛ b := by
  simp [flipSnd]

/-- Swap test on a point. -/
def Swap (x : X.pt (A ⊗ B)) : Prop :=
  flipSnd .. ◃ (x ⊗ₛ x) = x ⊗ₛ x

theorem pull_swap (x : Y.pt (F.obj A ⊗ F.obj B)) :
    Swap (A := A) (B := B) (X := Y.pull F) (Y.act (μIso F A B) x) ↔ Swap x := by
  change (F.mapIso (flipSnd A B)) ◃
    μIso F _ _ ◃ (μIso F A B ◃ x ⊗ₛ μIso F A B ◃ x) =
    μIso F _ _ ◃ (μIso F A B ◃ x ⊗ₛ μIso F A B ◃ x) ↔ _
  rw [← act_tensor, ← act_trans, ← act_trans, ← act_trans, ← Iso.trans_assoc]
  change (mapFour F A B A B ≪≫ _) ◃ _ = mapFour F A B A B ◃ _ ↔ _
  rw [mapFour_flipSnd, act_trans, act_inj]
  rfl

end Device
end Shuffle
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
