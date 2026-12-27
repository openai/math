module
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Shapes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MeasureCut
public import Mathlib.CategoryTheory.EpiMono


@[expose] public section

/-!
## Integer powers of an automorphism
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

structure Rotation (X : C) where
  rot : ℤ → (X ⟶ X)
  rot_zero : rot 0 = 𝟙 X
  rot_add a b : rot (a+b) = rot a ≫ rot b

namespace Rotation

attribute [simp] rot_zero

variable {X Y : C}

def ofAut (f : Aut X) : Rotation X where
  rot z := (f^z).hom
  rot_zero := by rw [zpow_zero]; rfl
  rot_add a b := by rw [add_comm, zpow_add]; rfl

@[simp] lemma ofAut_rot_one (f : Aut X) :
    (ofAut f).rot 1 = f.hom := by change (f^(1 : ℤ)).hom = _; rw [zpow_one]

variable (R : Rotation X) (S : Rotation Y)

@[reassoc] lemma comp (a b : ℤ) : R.rot a ≫ R.rot b = R.rot (a+b) :=
  (R.rot_add a b).symm

@[reassoc] lemma comp_eq {a b c : ℤ} (e : a+b=c) :
    R.rot a ≫ R.rot b = R.rot c := by rw [comp,e]

def iso (z : ℤ) : X ≅ X where
  hom := R.rot z
  inv := R.rot (-z)
  hom_inv_id := by simp [comp]
  inv_hom_id := by simp [comp]

instance (z) : IsIso (R.rot z) := (R.iso z).isIso_hom

def map (F : C ⥤ D) : Rotation (F.obj X) where
  rot z := F.map (R.rot z)
  rot_zero := by simp
  rot_add _ _ := by rw [rot_add,F.map_comp]

@[reassoc]
lemma commute (f : X ⟶ Y) (h : R.rot 1 ≫ f = f ≫ S.rot 1) (z) :
    R.rot z ≫ f = f ≫ S.rot z := by
  refine Int.inductionOn' z 0 (by simp) (fun k _ ih => ?_) (fun k _ ih => ?_)
  · rw [rot_add, rot_add, Category.assoc, h, ← Category.assoc, ih, Category.assoc]
  · rw [← cancel_mono (S.rot 1), Category.assoc, ← h,
      R.comp_eq_assoc (by omega : k-1+1=k), ih, Category.assoc, comp, sub_add_cancel]

@[ext]
lemma ext {R S : Rotation X} (h : R.rot 1 = S.rot 1) : R = S := by
  have f : R.rot = S.rot := funext fun z => by simpa using R.commute S (𝟙 X) (by simpa) z
  cases R; cases S
  cases f
  rfl

end Rotation

end
end BSD.P5.Delta

/-! ## Pinned data -/

namespace BSD.P5.Delta
noncomputable section

open CategoryTheory P3.Stars Filter

universe v u
variable {ι : Type} [DecidableEq ι] {k : Schedule ι}

/-- Pinned objects and basic maps. -/
structure Table (k : Schedule ι) (C : Type u) [Category.{v} C] where
  seat : Desk k → C
  send {B D : Desk k} : B ≤ D → (seat B ⟶ seat D)
  star : Venue k → C
  deep : Venue k → ℕ

variable {C D : Type*} [Category* C] [Category* D]

namespace Table

abbrev Ready (X : Table k C) (B : Desk k) (S : Venue k) : Prop :=
  Venue.Ready B S (X.deep S)

/-- Laws needed on these maps. -/
structure Proper (X : Table k C) : Prop where
  send_id (B : Desk k) : X.send (le_refl B) = 𝟙 _
  send_send {B D E : Desk k} (u : B ≤ D) (v : D ≤ E) :
    X.send u ≫ X.send v = X.send (u.trans v)
  critical {B D : Desk k} (u : B.Critical D) : IsIso (X.send u.le)
  shorten {B D : Desk k} (u : B ≤ D) (e : B.face = D.face) : IsSplitEpi (X.send u)

abbrev map (X : Table k C) (F : C ⥤ D) : Table k D where
  seat B := F.obj (X.seat B)
  star S := F.obj (X.star S)
  deep := X.deep
  send u := F.map (X.send u)

omit [DecidableEq ι] in
lemma Proper.map {X : Table k C}
    (h : X.Proper) (F : C ⥤ D) : (X.map F).Proper where
  send_id B := by simp [Table.map,h.send_id]
  send_send u v := by simp only [Table.map, ← F.map_comp, h.send_send]
  critical u := by
    have := h.critical u
    change IsIso (F.map _)
    infer_instance
  shorten u e := by
    have := h.shorten u e
    change IsSplitEpi (F.map _)
    infer_instance

/-- Action of an integral coefficient operation. -/
structure Operator (X : Table k C) where
  seat (B) : X.seat B ⟶ X.seat B
  star (S) : X.star S ⟶ X.star S
  commute_send {B D : Desk k} (u : B ≤ D) :
    seat B ≫ X.send u = X.send u ≫ seat D

attribute [reassoc] Operator.commute_send

def Operator.map {X : Table k C} (α : X.Operator) (F : C ⥤ D) : (X.map F).Operator where
  seat B := F.map (α.seat B)
  star S := F.map (α.star S)
  commute_send u := by simpa only [F.map_comp] using! congrArg F.map (α.commute_send u)

abbrev pin (X : Table k C) := X.seat (Desk.reference k)

abbrev Operator.pin {X : Table k C} (α : X.Operator) := α.seat (Desk.reference k)

end Table

/-- Pinned objects including static turns at enough depth (admissibility
can choose to exclude shallow inputs even for unchanged center). -/
structure Ledger (k : Schedule ι) (C : Type u) [Category.{v} C] extends Table k C where
  admits : Venue k → Venue k → Prop
  turn {S T} : admits S T → S.Turn T
  often {S T : Venue k} : S.Turn T → ∀ᶠ n in atTop, admits (S.repin n) T
  step {S T} : admits S T → (star S ⟶ star T)
  /-- Only used on short venues and sectors. -/
  cut (S : Venue k) (σ : Set (ι → ℝ)) : star S ⟶ star S

abbrev Ledger.map (L : Ledger k C) (F : C ⥤ D) : Ledger k D where
  toTable := L.toTable.map F
  admits := L.admits
  turn := L.turn
  often := L.often
  step u := F.map (L.step u)
  cut S σ := F.map (L.cut S σ)

/-- On event `U`, every matching winding on `T` gives this power when
transporting from i to the root. -/
def Relative (T : Venue k) (i : ι) (U : Set k.Sky) (w : ℤ) : Prop :=
  ∀ ⦃r m⦄, r ∈ U → k.Meets T.toAster m r → m i - m T.root = w

/-! ## Shared interface

The installation only needs actual band data: venues, turns, cuts,
coefficient operations. We therefore retain this shared part of the
ledger explicitly as `Keys`. On the arithmetic side we extend it by
a handle (ledger and operators), then build the phase test on the
resulting ledger.
-/

variable {A : Type*} [Category* A]

/-- Part of a ledger that refers only to actual star data. -/
structure Keys (k : Schedule ι) (A : Type*) [Category* A] (J : Type*) where
  star : Venue k → A
  admits : Venue k → Venue k → Prop
  turn {S T} : admits S T → S.Turn T
  often {S T : Venue k} : S.Turn T → ∀ᶠ n in atTop, admits (S.repin n) T
  step {S T} : admits S T → (star S ⟶ star T)
  cut (S : Venue k) (σ : Set (ι → ℝ)) : star S ⟶ star S
  coeff (a : J) (S : Venue k) : star S ⟶ star S

variable {J : Type*}

/-- A handle extending keys to a ledger. -/
structure Handle (y : Keys k A J) where
  seat : Desk k → A
  send {B D : Desk k} : B ≤ D → (seat B ⟶ seat D)
  deep : Venue k → ℕ
  coeff (a : J) (B) : seat B ⟶ seat B
  natural (a : J) {B D : Desk k} (u : B ≤ D) :
    coeff a B ≫ send u = send u ≫ coeff a D

variable {y : Keys k A J}

abbrev Handle.ledger (h : Handle y) : Ledger k A :=
  { y, h with }

abbrev Handle.op (h : Handle y) (a : J) : h.ledger.Operator where
  seat := h.coeff a
  star := y.coeff a
  commute_send := h.natural a

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
