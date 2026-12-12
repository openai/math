import OAI.Algebra.BigradedComplex.LocalNilpotence

/-!
The eleven slots join pairs of seams. Each slot and each match belongs to one of four polygon caps.
Nine matches are on handles and two are on the cable.
-/

namespace OAI

namespace Geometry.ExoticSphere.Incidence

abbrev Seam := Fin 8

abbrev Cap := Fin 4

abbrev Slot := Fin 11

abbrev Match := Fin 11

def slots : List Slot := List.finRange 11

def seams : List Seam := List.finRange 8

@[simp] theorem mem_slots (i : Slot) : i ∈ slots := List.mem_finRange i

@[simp] theorem mem_seams (i : Seam) : i ∈ seams := List.mem_finRange i

/-- The two incident seams, in increasing order. -/
def ends : Slot → Seam × Seam
  | 0 => (0, 3)
  | 1 => (0, 6)
  | 2 => (5, 7)
  | 3 => (0, 5)
  | 4 => (1, 3)
  | 5 => (2, 3)
  | 6 => (1, 4)
  | 7 => (1, 7)
  | 8 => (4, 6)
  | 9 => (2, 4)
  | 10 => (2, 5)

def lo (s) := (ends s).1

def hi (s) := (ends s).2

theorem lo_lt : ∀ s, lo s < hi s := by decide

/-- The polygon containing slot s. -/
def slotCap : Slot → Cap
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 => 1
  | 6 | 7 | 8 => 2
  | 9 | 10 => 3

/-- Polygon of the match. -/
def matchCap : Match → Cap := slotCap

def firstSlot : Cap → Slot
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | 3 => 9

@[simp] theorem slotCap_firstSlot : ∀ i, slotCap (firstSlot i) = i := by decide

def Incident (i : Seam) (s : Slot) := lo s = i ∨ hi s = i

instance (i s) : Decidable (Incident i s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Slots incident to a fixed seam in increasing order. -/
def incidentSlots (i : Seam) : List Slot :=
  slots.filter (fun s => decide (Incident i s))

theorem incidentSlots_perm :
    List.Perm (seams.flatMap incidentSlots) (slots ++ slots) := by decide

def seamsExceptThree : List Seam := seams.erase 3

theorem seams_perm_three_last :
    seams.Perm (seamsExceptThree ++ [3]) := by decide

theorem mem_seamsExceptThree : ∀ i : Seam, i ∈ seamsExceptThree ↔ i ≠ 3 := by decide

def handleMatch : Fin 9 → Match
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 6
  | 4 => 9
  | 5 => 5
  | 6 => 8
  | 7 => 2
  | 8 => 10

/-- The two cable matches. -/
def cableMatch : Fin 2 → Match
  | 0 => 1
  | 1 => 7

noncomputable section

open OAI.Algebra.BigradedComplex OAI.Algebra.BigradedComplex.OrderedProduct

variable {k A : Type} [Field k] [CharZero k] [Ring A] [_root_.Algebra k A]

/-- Degree-zero cohomology classes attached to slots and seams. -/
structure CohomologyLabels (U : DGAlgebra k A) where
  slot : Slot → U.DegreeZero
  seam : Seam → U.DegreeZero

namespace CohomologyLabels

variable {U : DGAlgebra k A} (R : CohomologyLabels U)

def seamProduct : U.DegreeZero := word seams R.seam

def slotProduct : U.DegreeZero := word slots R.slot

end CohomologyLabels

end

end Geometry.ExoticSphere.Incidence

end OAI
