module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Pad
public import OAI.NumberTheory.Langlands.Rack.Defs

/-!
# Positions of the finite Jensen configuration

Use the vertex weights from the chamber. Samples are chosen there (the
location of the outer sample is immaterial as its height is zero).
Window rank conventions affect no order or harmonic equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open BLine

variable {p : ℕ} [Fact p.Prime] {a : Params p} (D : Chamber a)

/-- Classical outer disk. -/
def Params.disk (a : Params p) : Set (C p) := {z | ‖z‖ ≤ pRad p a.d}

lemma Params.center_disk (a : Params p) : a.center ∈ a.disk := by
  change ‖a.center‖ ≤ _
  rw [a.norm_center]
  exact a.center_inner.le

namespace Chamber

abbrev Site := Places D.box

abbrev stage : Stage D.box D.Site := placeStage D.center_mem

def location : D.Site → C p
  | none => a.center
  | some v => D.sample v

def jump : D.Site → ℤ
  | none => a.j
  | some v => D.k v

def height : D.Site → ℝ
  | none => a.centerHeight
  | some v => extend D.H v

lemma frozen_eq {X : Type*} (r : ℤ → ℝ → X) (i : D.Site) :
    D.frozen r i = r (D.jump i) (D.height i) := by cases i <;> rfl

lemma location_disk (i : D.Site) : D.location i ∈ a.disk := by
  cases i with
  | none => exact Params.center_disk _
  | some v => exact (D.sample_norm v.2).le

lemma jump_allowed (i : D.Site) : a.Allowed (D.jump i) := by
  cases i with
  | none => exact .inl rfl
  | some v => exact D.k_allowed v.2

lemma trunk_disk {z : C p} (hz : pt z ∈ D.box.trunk) : z ∈ a.disk := by
  change ‖z‖ ≤ _
  simpa [pt_apply] using (D.eval_lt hz).le

variable [IsAlgClosed (C p)]

lemma height_mem (i : D.Site) : D.height i ∈ Set.Icc 0 a.peak := by
  cases i with
  | none => exact ⟨a.center_pos.le, D.center_le_peak⟩
  | some v => exact ⟨D.bd_nonneg _ v.2, D.bd_peak _ v.2⟩

def mass (v : D.box.bd) : ℝ := D.box.weight (pt a.center) v

lemma mass_pos (v : D.box.bd) : 0 < D.mass v :=
  D.sep.weight_pos D.center_mem v.2

lemma sum_mass : ∑ v, D.mass v = 1 := by
  rw [← D.box.sum_weight (D.box.trunk_subset D.center_mem)]
  exact Finset.sum_attach _ _

abbrev test : JensenTest D.Site := placeTest D.center_mem

lemma source (f) : D.test.source f = ∑ v, D.mass v * f (some v) := rfl

lemma shift_mem (f) : f ∈ D.test.h ↔ ∑ v, D.mass v * f (some v) = f none := placeTest_mem ..

lemma height_shift : D.height ∈ D.test.h := by
  have h := D.box.trunk_subset D.center_mem
  rw [shift_mem, show D.height none = a.centerHeight from rfl, ← D.center_H, ← (D.harm _ h).extend_pt, D.harm.extend_eq_sum h]
  rw [← Finset.sum_attach D.box.bd]
  rfl

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

/-- The finite primitive criterion follows from Joint. Here the order
condition of calculus:primitives is expressed by quantifying over all
upper bounds (and with a larger word class). -/
theorem order {g} (h : Rack.Joint D.test S g) {A} {x : D.Site → S A}
    (hx : Rack.In D.test S g x) (z : S A) (hz : ∀ v, x (some v) ≤ z) :
    x none ≤ z := by
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg ..)
  refine (h.test hx z).trans ?_
  rw [D.source, Finset.sum_eq_zero]
  intro v _
  rw [gap_eq_zero.mpr (hz v), mul_zero]

end Chamber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
