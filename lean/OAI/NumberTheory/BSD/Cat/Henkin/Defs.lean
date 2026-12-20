module

public import OAI.NumberTheory.BSD.Cat.Seed
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Logic.Small.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open AddSeed

/-! ## Generic elements -/

namespace Stage

/-- Every element has a least cut. Every cut has a generic element.
In particular this choice of concrete elements ensures that infima of
arbitrary families, when they exist, are set-theoretically exact. -/
class Generic (C : Stage) : Prop where
  least {X : C.Obj} (x : X) :
    ∃ U : X.Cut, ∀ V : X.Cut, x ∈ V ↔ U ≤ V
  element {X : C.Obj} (U : X.Cut) :
    ∃ x : X, ∀ V : X.Cut, x ∈ V ↔ U ≤ V

variable {C : Stage} [C.Generic] {X Y : C.Obj}

namespace Obj

/-- Least cut containing an element. -/
def hull (X : C.Obj) (x : X) : X.Cut := (Generic.least x).choose

theorem hull_le {x : X} {U : X.Cut} : X.hull x ≤ U ↔ x ∈ U :=
  ((Generic.least x).choose_spec _).symm

@[simp] theorem mem_hull (x : X) : x ∈ X.hull x :=
  hull_le.mp le_rfl

theorem hull_surjective : Function.Surjective X.hull := by
  intro U
  obtain ⟨x,h⟩ := Generic.element U
  exact ⟨x, eq_of_forall_ge_iff fun V => hull_le.trans (h V)⟩

theorem hull_image (f : X ⟶ₒ Y) (x : X) :
    Y.hull (f x) = f.map (X.hull x) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [hull_le, f.gc, hull_le, Hom.mem_comap]

end Obj
end Stage

/-! ## Additive hyperdoctrines -/

/-- Data of wire-indexed predicates and (possibly degenerate)
length. In addition to these fields, we will require regularity
(`Doctrine.Regular`), which in particular holds in the strict
case (where length is strictly monotone).

Allow a preorder to facilitate constructions with representatives.
Use `pull` and `push` for inverse and direct image. -/
structure Doctrine (S : AddSeed) where
  Cut : S.Obj → Type*
  [order (X) : Preorder (Cut X)]
  [bounds (X) : BoundedOrder (Cut X)]
  [min (X) : Min (Cut X)]
  le_inf {X} {U V W : Cut X} : U ≤ V ⊓ W ↔ U ≤ V ∧ U ≤ W
  pull {X Y : S.Obj} (f : X ⟶ₚ Y) : Cut Y → Cut X
  push {X Y : S.Obj} (f : X ⟶ₚ Y) : Cut X → Cut Y
  gc {X Y : S.Obj} (f : X ⟶ₚ Y) : GaloisConnection (push f) (pull f)
  pull_id {X} (U V : Cut X) : U ≤ pull (S.id X) V ↔ U ≤ V
  pull_comp {X Y Z : S.Obj} (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) (U : Cut X) (W : Cut Z) :
    U ≤ pull (g ∘ₚ f) W ↔ U ≤ pull f (pull g W)
  pull_zero {X Y} (U : Cut X) (V : Cut Y) : U ≤ pull 0 V
  pull_sub {X Y : S.Obj} (f g : X ⟶ₚ Y) (V : Cut Y) :
    pull f V ⊓ pull g V ≤ pull (f - g) V
  wt {X} (U : Cut X) : ℝ
  wt_mono {X} : Monotone (wt (X := X))
  wt_bot (X) : wt (⊥ : Cut X) = 0
  wt_push {X Y : S.Obj} (f : X ⟶ₚ Y) (U : Cut X) :
    wt (push f U) + wt (U ⊓ pull f ⊥) = wt U

namespace Doctrine
attribute [instance] order bounds min

variable {S : AddSeed} (D : Doctrine S)

/-- Whenever the image of `U` under `f` is contained in
the image of `V` under `g`, this inclusion admits a relational
witness over all of `U`. -/
def Regular : Prop :=
  ∀ {X Y Z : S.Obj} (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z) (U : D.Cut X) (V : D.Cut Y),
    D.push f U ≤ D.push g V →
    ∃ W : D.Cut (S.prod X Y),
      U ≤ D.push (S.fst X Y) W ∧ D.push (S.fst X Y) W ≤ U ∧
      D.push (S.snd X Y) W ≤ V ∧ D.push (f ∘ₚ S.fst X Y - g ∘ₚ S.snd X Y) W ≤ ⊥

def Small : Prop :=
  ∀ X, _root_.Small.{1} (Antisymmetrization (D.Cut X) (· ≤ ·))

/-- A stronger condition than `Regular` when available. -/
def Strict : Prop :=
  ∀ ⦃X⦄ ⦃U V : D.Cut X⦄, U ≤ V → D.wt U = D.wt V → V ≤ U

open HeckeWeil.AR

/-- Realization by objects, arrows and predicates, generating the
entire Stage. -/
structure Realization (C : Stage) extends S.Model C where
  cut {X} : D.Cut X → (obj X).Cut
  cut_le {X} {U V : D.Cut X} : cut U ≤ cut V ↔ U ≤ V
  surj (X) : Function.Surjective (cut (X := X))
  cut_pull {X Y : S.Obj} (f : X ⟶ₚ Y) (V : D.Cut Y) :
    cut (D.pull f V) = (map f).comap (cut V)
  cut_push {X Y : S.Obj} (f : X ⟶ₚ Y) (U : D.Cut X) :
    cut (D.push f U) = (map f).map (cut U)
  len_cut {X} (U : D.Cut X) : len (cut U) = D.wt U
  gen : toModel.Generates

/-- Target of theorem `ShaFiniteness.Doctrine.realize`. -/
def Realizable : Prop :=
  ∃ (C : Stage), C.Bounded ∧ C.Generic ∧ Nonempty (D.Realization C)

namespace Realization

variable {D} {C : Stage} (R : D.Realization C) {X : S.Obj}

attribute [simp] cut_le len_cut

@[simp] theorem cut_bot : R.cut (⊥ : D.Cut X) = ⊥ := by
  apply le_bot_iff.mp
  obtain ⟨U,h⟩ := R.surj X ⊥
  rw [← h]
  exact R.cut_le.mpr bot_le

@[simp] theorem cut_top : R.cut (⊤ : D.Cut X) = ⊤ := by
  apply top_le_iff.mp
  obtain ⟨U,h⟩ := R.surj X ⊤
  rw [← h]
  exact R.cut_le.mpr le_top

theorem cut_inf (U V : D.Cut X) : R.cut (U ⊓ V) = R.cut U ⊓ R.cut V := by
  apply eq_of_forall_le_iff
  intro A
  obtain ⟨W,rfl⟩ := R.surj X A
  simp only [cut_le, D.le_inf, le_inf_iff]

theorem cut_eq {U V : D.Cut X} : R.cut U = R.cut V ↔ U ≤ V ∧ V ≤ U := by
  rw [le_antisymm_iff]
  simp

theorem vol_obj : (R.obj X).vol = D.wt (⊤ : D.Cut X) := by
  rw [← R.len_cut, R.cut_top]
  rfl

end Realization

end Doctrine

/-! ## Regular additive categories -/

namespace AddSeed

variable (S : AddSeed)

def Mono {X Y : S.Obj} (f : X ⟶ₚ Y) : Prop :=
  ∀ ⦃Z : S.Obj⦄ ⦃g h : Z ⟶ₚ X⦄, f ∘ₚ g = f ∘ₚ h → g = h

def Epi {X Y : S.Obj} (f : X ⟶ₚ Y) : Prop :=
  ∀ ⦃Z : S.Obj⦄ ⦃g h : Y ⟶ₚ Z⦄, g ∘ₚ f = h ∘ₚ f → g = h

structure Kernel {K X Y : S.Obj} (i : K ⟶ₚ X) (f : X ⟶ₚ Y) : Prop where
  mono : S.Mono i
  zero : f ∘ₚ i = 0
  lift {A : S.Obj} (g : A ⟶ₚ X) : f ∘ₚ g = 0 → ∃ h, i ∘ₚ h = g

structure Regular where
  cover {X Y : S.Obj} (f : X ⟶ₚ Y) : Prop
  exists_kernel {X Y : S.Obj} (f : X ⟶ₚ Y) :
    ∃ (K : S.Obj) (i : K ⟶ₚ X), S.Kernel i f
  exists_factor {X Y : S.Obj} (f : X ⟶ₚ Y) :
    ∃ (Z : S.Obj) (e : X ⟶ₚ Z) (m : Z ⟶ₚ Y), cover e ∧ S.Mono m ∧ m ∘ₚ e = f
  epi_of_cover {X Y : S.Obj} {e : X ⟶ₚ Y} : cover e → S.Epi e
  desc_of_cover {K X Y Z : S.Obj} {i : K ⟶ₚ X} {e : X ⟶ₚ Y} (f : X ⟶ₚ Z) :
    S.Kernel i e → cover e → f ∘ₚ i = 0 → ∃ h, h ∘ₚ e = f
  stable_cover {X Y W : S.Obj} {e : X ⟶ₚ Y} (f : W ⟶ₚ Y) :
    cover e → ∃ (Z : S.Obj) (g : Z ⟶ₚ X) (p : Z ⟶ₚ W), cover p ∧ f ∘ₚ p = e ∘ₚ g
  wt : S.Obj → ℝ
  mono_wt {X Y : S.Obj} {i : X ⟶ₚ Y} : S.Mono i → wt X ≤ wt Y
  wt_cover {K X Y : S.Obj} {i : K ⟶ₚ X} {e : X ⟶ₚ Y} :
    S.Kernel i e → cover e → wt K + wt Y = wt X

namespace Regular
variable {S} (R : S.Regular)

/-- Full realization generating by quotients. -/
structure Envelope (C : Stage) extends S.Model C where
  full : toModel.Full
  faithful : toModel.Faithful
  mono {X Y : S.Obj} {i : X ⟶ₚ Y} : S.Mono i → Function.Injective (map i)
  cut {X} (U : (obj X).Cut) : ∃ (Y : S.Obj) (i : Y ⟶ₚ X), S.Mono i ∧ (map i).range = U
  kernel {K X Y : S.Obj} {i : K ⟶ₚ X} {f : X ⟶ₚ Y} :
    S.Kernel i f → (map i).range = (map f).ker
  surj {X Y : S.Obj} {e : X ⟶ₚ Y} : R.cover e → Function.Surjective (map e)
  vol (X) : (obj X).vol = R.wt X
  covers : toModel.Covers
  gen : toModel.Generates

def HasEnvelope : Prop :=
  ∃ (C : Stage), C.Bounded ∧ C.Generic ∧ Nonempty (R.Envelope C)

end ShaFiniteness.AddSeed.Regular
