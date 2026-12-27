module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
## Two utilities for specifying systems

`X.reface` replaces the bounds with provably equal ones. This can make
them definitionally known to callers even if X itself is opaque or
specified conditionally.

`blank` makes a system on a zero object with any bounds.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Wide

section

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]

@[instance_reducible]
def reface (X : Wide V C) (c d : ℝ) (hc : X.ceil = c) (hd : X.floor = d) :
    Wide V C where
  ceil := c
  floor := d
  localData := X.localData
  E := X.E
  inc ha := X.inc (hc.le.trans ha)
  read v _ l _ ha := X.read v l (hc.le.trans ha)
  inc_refl ha := X.inc_refl _
  inc_inc ha := X.inc_inc _
  inc_read ha := X.inc_read _
  read_tr v _ _ _ _ _ ha := X.read_tr v _
  exact := by subst c d; exact X.exact

theorem reface_eq (X : Wide V C) (c d : ℝ) (hc : X.ceil = c) (hd : X.floor = d) :
    X.reface c d hc hd = X := by
  subst c d; rfl

end

variable (V : Type) {C : Type u} [Category.{v} C] [Preadditive C]
variable {Z : C} (h : IsZero Z) (c d : ℝ)

def blankData (h : IsZero Z) (c d : ℝ) : Data V C where
  ceil := c
  floor := d
  localData _ := {
    B := fun _ _ => Z
    tr := fun _ _ => 0
    empty := fun _ => h
    tr_refl := fun _ _ => h.eq_of_src ..
    tr_tr := fun _ _ _ _ => h.eq_of_src .. }
  E _ := Z
  inc _ _ := 0
  read _ _ _ _ _ _ := 0
  inc_refl _ := h.eq_of_src ..
  inc_inc _ _ _ := h.eq_of_src ..
  inc_read _ _ _ _ _ _ := h.eq_of_src ..
  read_tr _ _ _ _ _ _ _ _ _ _ := h.eq_of_src ..

def blankBasis : (blankData V h c d).Basis :=
  let s : Splitting (0 : Z ⟶ Z) (0 : Z ⟶ Z) :=
    ⟨0,0,h.eq_of_src ..,h.eq_of_src ..,h.eq_of_src ..,h.eq_of_src ..⟩
  ⟨fun _ => ⟨fun _ _ => s⟩,fun _ _ => s,fun _ _ _ => ⟨0,h.eq_of_src ..⟩⟩

def blank (h : IsZero Z) (c d : ℝ) : Wide V C := (blankBasis V h c d).toWide
def blankFrame : (blank V h c d).Frame := blankBasis V h c d

theorem blank_isSplit : (blank V h c d).IsSplit := (blankFrame V h c d).isSplit


abbrev zero (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] (c d : ℝ) :
    Wide V C := blank V (isZero_zero C) c d

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
