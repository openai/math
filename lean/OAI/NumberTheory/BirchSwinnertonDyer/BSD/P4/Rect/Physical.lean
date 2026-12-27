module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Physical residue settings

For the arithmetic construction we also use a larger range than the raw quiver:
physical stars without span bound, arbitrary (not necessarily standard)
backdrops. Backdrops are ordered by base increase, scale notwithstanding.

`Packet` and `Contact` give step and plate settings and the transition relation generated
by sight arrows. A transition corresponds to more restrictions in the slot calculus.

`Backdrop.deed` is the ribbon of sections (`D.wide` later the Wide system), with
given primary and physical cutoff. Its support lies in the `foot`.

Axes admissibility:
* `Here C f`: face accessible. Missing-face packets have value zero.
* `Free P A`: a horizontal pool leaves `A` free for operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars


/-- Accessible face. -/
abbrev Here (C : Context) (f : Finset ℝ) : Prop := (f : Set ℝ) ⊆ C.model.axes

/-- Room for horizontal operations. -/
abbrev Free {C : Context} (P : Pool C) (A : Set ℝ) : Prop := Disjoint P.active A

inductive Packet where
  | cell (A : Plate)
  | step (s : Scene) (I : Slab)

open Packet

inductive Contact (n : ℕ) : Packet → Packet → Prop
  | act {A B} (h : A ≤ B) : Contact n (cell A) (cell B)
  | turn {s t I J} (h : Pass s t I J) : Contact n (step s I) (step t J)
  | showCell {s B} (h : Thick n s B) : Contact n (step s (B.slab s.root)) (cell B)
  | skim {s B} (h : Gen s B) : Contact n (cell B) (step s (B.slab s.root))
  | trans {p q r} : Contact n p q → Contact n q r → Contact n p r


variable {n m : ℕ}
@[refl] theorem Contact.refl : ∀ p, Contact n p p
  | cell _ => .act le_rfl
  | step _ _ => .turn (.self _ le_rfl)

def Packet.face : Packet → Finset ℝ
  | cell A => A.face
  | step s _ => s.face

@[simp] theorem Packet.cell_face (A : Plate) : (cell A).face = A.face := rfl

@[simp] theorem Packet.step_face (s I) : (step s I).face = s.face := rfl

theorem Contact.face {p q} (h : Contact n p q) : p.face ⊆ q.face := by
  induction h with
  | act h => exact h.1
  | turn h => exact h.le.1
  | showCell h => exact h.face.le
  | skim h => exact h.face.ge
  | trans _ _ a b => exact a.trans b


theorem Contact.weaken {p q} (h : Contact n p q) (le : m ≤ n) : Contact m p q := by
  induction h with
  | act h => exact .act h
  | turn h => exact .turn h
  | showCell h => exact .showCell (h.weaken le)
  | skim h => exact .skim h
  | trans _ _ a b => exact .trans a b

namespace Backdrop

variable {C : Context} (D : Backdrop C) (s t : Scene)

instance : Preorder (Backdrop C) where
  le D E := D.base ≤ E.base
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

theorem le_def {D E : Backdrop C} : D ≤ E ↔ D.base ≤ E.base := Iff.rfl

/-- Footprint (further support, e.g. halo, may be used by some constructions). -/
def foot (f : Finset ℝ) : Set ℝ := ↑f ∪ D.live

@[simp] theorem nominal_foot (C : Context) (f : Finset ℝ) :
    (nominal C).foot f = f := by simp [foot]

theorem live_foot (f : Finset ℝ) : D.live ⊆ D.foot f :=
  Set.subset_union_right

theorem face_foot (f : Finset ℝ) : (f : Set ℝ) ⊆ D.foot f :=
  Set.subset_union_left

@[simp] theorem foot_empty : D.foot ∅ = D.live := by simp [foot]


theorem foot_finite (f) : (D.foot f).Finite :=
  f.finite_toSet.union D.box.finite_live

theorem foot_mono : Monotone D.foot :=
  fun _ _ h ↦ Set.union_subset_union h le_rfl

theorem foot_axes {f} (h : Here C f) : D.foot f ⊆ C.model.axes :=
  Set.union_subset h D.axes

/-- Backdrops agree as regards base poles on spectators (off a given face).
On axes of the face they differ only by pins. -/
structure SameOff (D E : Backdrop C) (f : Finset ℝ) : Prop where
  off : ∀ i ∉ f, D.base i = E.base i
  pin : ∀ i, (E.base i - D.base i).IsPin

theorem SameOff.foot {D E : Backdrop C} {f : Finset ℝ} (h : D.SameOff E f) :
    D.foot f = E.foot f := by
  ext i
  change (i ∈ f ∨ D.base i ≠ _) ↔ (i ∈ f ∨ E.base i ≠ _)
  by_cases hi : i ∈ f
  · simp [hi]
  · rw [h.off i hi]

/-- Scalar ribbon of a physical star. -/
@[instance_reducible]
def ribbon : Ribbon := ⟨s.uniform, D.base, 1, D.factor s.root⟩

@[simp] theorem ribbon_star : (D.ribbon s).star = s.uniform := rfl

@[simp] theorem ribbon_base : (D.ribbon s).base = D.base := rfl

@[simp] theorem ribbon_scale : (D.ribbon s).scale = D.factor s.root := rfl

@[simp] theorem ribbon_coeff : (D.ribbon s).coeff = 1 := rfl

@[simp] theorem ribbon_axes : (D.ribbon s).axes C = D.foot s.face := rfl

@[simp] theorem ribbon_width : (D.ribbon s).width = D.width := rfl


theorem ribbon_passive : (D.ribbon s).Passive :=
  fun i _ ↦ D.nonneg i

theorem ribbon_valid {s : Scene} (h : Here C s.face) :
    (D.ribbon s).Valid C :=
  ⟨D.foot_finite _, D.foot_axes h, s.arithmetic_uniform, fun i _ ↦ D.nonneg i, D.pos _⟩

theorem ribbon_nominal (C : Context) :
    (nominal C).ribbon s = ⟨s.uniform, fun _ ↦ C.R.ref, 1, 1⟩ := rfl

/-- Primary ribbon of a physical star. -/
abbrev deed (Y : Primary) (s : Scene) (c : ℝ) :=
  (D.ribbon s).prim Y c

theorem deed_valid (Y : Primary) {s : Scene} (h : Here C s.face) (c) :
    (D.deed Y s c).Valid C :=
  (D.ribbon_valid h).tag _

end Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
