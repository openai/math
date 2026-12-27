module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ForgetAb
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Integral amplification

Given a wire functor `W` on abelian groups, we amplify a ℤp-module by the tower
of `W` applied to its reductions mod p-powers and passage to inverse limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency false in
/-- A map to the limit of a tower is an isomorphism if its composite with each
projection in a tail is an isomorphism. -/
lemma iso_of_iso_proj {C : Type*} [Category* C] {X : ℕᵒᵖ ⥤ C} {t : Cone X} (ht : IsLimit t)
    {S : C} (f : S ⟶ t.pt) (n : ℕ) (h : ∀ i, n ≤ i → IsIso (f ≫ t.π.app (op i))) :
    IsIso f := by
  have hn := h n le_rfl
  let g : t.pt ⟶ S := t.π.app (op n) ≫ inv (f ≫ t.π.app (op n))
  have fac : f ≫ g = 𝟙 _ := by unfold g; rw [← Category.assoc, IsIso.hom_inv_id]
  have w (i) (hi : n ≤ i) :
      g ≫ f ≫ t.π.app (op i) = t.π.app (op i) := by
    let u := (homOfLE hi).op
    have := h i hi
    have : IsIso ((f ≫ t.π.app (op i)) ≫ X.map u) := by rw [Category.assoc, t.w]; exact hn
    have : IsIso (X.map u) := IsIso.of_isIso_comp_left (f ≫ t.π.app (op i)) _
    rw [← cancel_mono (X.map u), Category.assoc, Category.assoc f, t.w]
    simp [g]
  refine ⟨g, fac, ht.hom_ext ?_⟩
  rintro ⟨i⟩
  rw [Category.id_comp, ← t.w (homOfLE (show i ≤ max i n from le_max_left ..)).op,
    ← Category.assoc, Category.assoc g, w _ (le_max_right ..)]

end BSD.SharedCat

namespace BSD.P4

open CategoryTheory Limits Opposite SharedCat Common

universe u

variable (p : Nat.Primes) {A : Type*} [Category* A]
variable (W : ModuleCat.{u} ℤ ⥤ A)

/-- Amplification tower. -/
def ampTower : ModuleCat.{u} ℤ_[p] ⥤ ℕᵒᵖ ⥤ A :=
  modPowTower p ⋙ (Functor.whiskeringRight _ _ _).obj (forgetAb _ ⋙ W)

instance [Abelian A] [W.Additive] : (ampTower p W).Additive := by
  unfold ampTower
  infer_instance

variable [HasCountableLimits A]

/-- Amplification. -/
def amp : ModuleCat.{u} ℤ_[p] ⥤ A :=
  ampTower p W ⋙ lim

instance [Abelian A] [W.Additive] : (amp p W).Additive := by
  have : (lim (J := ℕᵒᵖ) (C := A)).Additive := Functor.additive_of_preserves_binary_products _
  unfold amp
  infer_instance

namespace amp

variable {p} (M : ModuleCat.{u} ℤ_[p])

/-- Projection to precision n. -/
def π (n : ℕ) : (amp p W).obj M ⟶
    W.obj ((forgetAb _).obj (((modPowTower p).obj M).obj (op n))) :=
  limit.π ((ampTower p W).obj M) (op n)

@[reassoc]
lemma transition {n m : ℕ} (u : op n ⟶ op m) :
    π W M n ≫ W.map ((forgetAb _).map (((modPowTower p).obj M).map u)) = π W M m :=
  limit.w ((ampTower p W).obj M) u

lemma hom_ext {X : A} {f g : X ⟶ (amp p W).obj M}
    (h : ∀ n, f ≫ π W M n = g ≫ π W M n) :
    f = g :=
  limit.hom_ext (F := (ampTower p W).obj M) fun n => h n.unop

@[reassoc]
lemma map_π {M N : ModuleCat.{u} ℤ_[p]} (f : M ⟶ N) (n : ℕ) :
    (amp p W).map f ≫ π W N n =
    π W M n ≫ W.map ((forgetAb _).map (((modPowTower p).map f).app (op n))) :=
  limMap_π ((ampTower p W).map f) (op n)

/-- Reduction cone after wire. -/
def cone : Cone ((ampTower p W).obj M) where
  pt := W.obj ((forgetAb _).obj M)
  π :=
    { app := fun n => W.map ((forgetAb _).map (modPowTower.π M n.unop))
      naturality := by
        rintro ⟨n⟩ ⟨m⟩ u
        erw [Category.id_comp, ← W.map_comp, ← Functor.map_comp, modPowTower.π_transition] }


/-- Map into the amplification. -/
def η : W.obj ((forgetAb _).obj M) ⟶ (amp p W).obj M :=
  limit.lift _ (cone W M)

@[reassoc]
lemma η_π (n : ℕ) :
    η W M ≫ π W M n = W.map ((forgetAb _).map (modPowTower.π M n)) :=
  limit.lift_π (cone W M) (op n)

@[reassoc]
lemma η_naturality {M N : ModuleCat.{u} ℤ_[p]} (f : M ⟶ N) :
    W.map ((forgetAb _).map f) ≫ η W N = η W M ≫ (amp p W).map f := by
  apply hom_ext
  intro n
  rw [Category.assoc, η_π, Category.assoc, map_π, η_π_assoc,
    ← W.map_comp, ← Functor.map_comp, ← W.map_comp, ← Functor.map_comp, modPowTower.π_map]

instance [W.PreservesEpimorphisms] (n : ℕ) : Epi (π W M n) :=
  epi_of_epi_fac (η_π W M n)


lemma isIso_η (n : ℕ) (h : ∀ x : M, p.val ^ n • x = 0) : IsIso (η W M) := by
  refine iso_of_iso_proj (limit.isLimit ((ampTower p W).obj M)) _ n ?_
  intro i hi
  change IsIso (η W M ≫ π W M i)
  rw [η_π]
  have : IsIso (modPowTower.π M i) := by
    apply modPowTower.isIso_π
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    intro x
    rw [pow_add, mul_smul, h]
  infer_instance

end amp

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
