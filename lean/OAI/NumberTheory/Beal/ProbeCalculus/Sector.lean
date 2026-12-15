module
public import OAI.NumberTheory.Beal.Cone.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cone.Sector

/-- Sectors with disjoint interiors. -/
def Apart (I J : Sector) : Prop :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- Split I into J followed by K. -/
def Split (I J K : Sector) : Prop :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi

/-- Partition of I in a finite set of sectors. -/
structure Partition (I : Sector) (p : Finset Sector) : Prop where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J

variable {I J K : Sector}

theorem Apart.symm (h : I.Apart J) : J.Apart I := or_comm.mp h

theorem Split.left_le (h : I.Split J K) : J ≤ I :=
  le_iff.mpr ⟨h.1.le, h.2.1.le.trans (K.lt.le.trans h.2.2.le)⟩

theorem Split.right_le (h : I.Split J K) : K ≤ I :=
  le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩

theorem Split.apart (h : I.Split J K) : J.Apart K := .inl h.2.1.le

end OAI.NumberTheory.Beal.Cone.Sector
