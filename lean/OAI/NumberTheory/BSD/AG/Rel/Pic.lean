module
public import OAI.NumberTheory.BSD.AG.VB.LineSection
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Picard group

`Pic X`, the quotient of `Line X`
by isomorphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y Z : Space}
variable {K L M N : Line X}


def Pic.trivialSubgroup (X : Space) : AddSubgroup (Line X) where
  carrier := {L | Nonempty (L.Iso 0)}
  zero_mem' := ⟨.refl _⟩
  add_mem' := by
    rintro L M ⟨e⟩ ⟨d⟩
    exact ⟨by simpa using e.add d⟩
  neg_mem' := by
    rintro L ⟨e⟩
    exact ⟨by simpa using e.neg⟩

def Pic (X : Space) := (Line X) ⧸ Pic.trivialSubgroup X

namespace Pic

instance : AddCommGroup (Pic X) :=
  inferInstanceAs (AddCommGroup ((Line X) ⧸ trivialSubgroup X))

/-- Class of a line. -/
def cl : Line X →+ Pic X :=
  QuotientAddGroup.mk' _

theorem cl_surjective : Function.Surjective (cl (X := X)) :=
  QuotientAddGroup.mk'_surjective _

theorem cl_zero : cl L = 0 ↔ Nonempty (L.Iso 0) :=
  QuotientAddGroup.eq_zero_iff _

theorem cl_eq : cl L = cl M ↔ Nonempty (L.Iso M) := by
  rw [← sub_eq_zero, ← map_sub, cl_zero]
  constructor
  · rintro ⟨e⟩; exact ⟨by simpa using e.add (.refl M)⟩
  · rintro ⟨e⟩; exact ⟨by simpa using e.sub (.refl M)⟩

def lift {G : Type*} [AddCommGroup G] (f : Line X →+ G)
    (h : ∀ {L M : Line X}, L.Iso M → f L = f M) : Pic X →+ G :=
  QuotientAddGroup.lift _ f (by
    rintro L ⟨e⟩
    exact (h e).trans (map_zero f))

@[simp] theorem lift_cl {G : Type*} [AddCommGroup G] (f : Line X →+ G)
    (h : ∀ {L M : Line X}, L.Iso M → f L = f M) (L : Line X) :
    lift f h (cl L) = f L := rfl

/-- Pullback on classes. -/
def pull (f : Hom Y X) : Pic X →+ Pic Y :=
  lift (cl.comp (Line.pullHom f)) (fun e => cl_eq.mpr ⟨e.pull f⟩)

@[simp] theorem pull_cl (f : Hom Y X) (L : Line X) :
    pull f (cl L) = cl (L.pull f) := rfl

@[simp] theorem pull_id (x : Pic X) : pull (.id X) x = x := by
  obtain ⟨L,rfl⟩ := cl_surjective x
  rfl

theorem pull_comp (f : Hom Y X) (g : Hom Z Y) (x : Pic X) :
    pull (f.comp g) x = pull g (pull f x) := by
  obtain ⟨L,rfl⟩ := cl_surjective x
  rfl

end Pic

theorem Line.Iso.cl_eq (e : L.Iso M) : Pic.cl L = Pic.cl M :=
  Pic.cl_eq.mpr ⟨e⟩

end OAI.NumberTheory.BSD.AG
