module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import Mathlib.Order.Closure

/-!
# Serre saturation

A lower continuous gap gives a meet-preserving closure operator.
(S4 of Paper 9.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

namespace Gap

variable {α : Type*}

section Ops
variable [Lattice α]

instance : Zero (Gap α) where
  zero := ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => add_zero _, fun _ _ => rfl, fun _ _ => rfl⟩

@[simp] theorem zero_apply (x y : α) : (0 : Gap α) x y = 0 := rfl

instance : Add (Gap α) where
  add a b := ⟨fun x y => a x y + b x y, fun h => by rw [a.zero h, b.zero h, add_zero],
    fun h k => by rw [add_add_add_comm, a.add h k, b.add h k],
    fun _ _ => by rw [a.sup,b.sup], fun _ _ => by rw [a.inf,b.inf]⟩

@[simp] theorem add_apply (a b : Gap α) (x y) : (a + b) x y = a x y + b x y := rfl

instance : SMul ℝ≥0∞ (Gap α) where
  smul c a := ⟨fun x y => c * a x y, fun h => by rw [a.zero h, mul_zero],
    fun h k => by rw [← mul_add, a.add h k],
    fun _ _ => by rw [a.sup], fun _ _ => by rw [a.inf]⟩

@[simp] theorem smul_apply (c : ℝ≥0∞) (a : Gap α) (x y) : (c • a) x y = c * a x y := rfl

end Ops

variable [CompleteLattice α] {g : Gap α}

theorem lower_zero : (0 : Gap α).Lower :=
  fun _ _ => by simp only [zero_apply, ENNReal.iSup_zero]

theorem Lower.add {g' : Gap α} (h : g.Lower) (h' : g'.Lower) : (g + g').Lower := by
  intro ι x dir y
  simp only [add_apply]
  rw [h dir, h' dir]
  refine ENNReal.iSup_add_iSup fun i j => ?_
  obtain ⟨k,a,b⟩ := dir i j
  exact ⟨k, add_le_add (g.mono_left a) (g'.mono_left b)⟩

/-- Saturation by zero-length enlargement. -/
def sat (g : Gap α) (y : α) := ⨆ x : {x // g x y = 0}, (x : α)

variable {x y : α}

theorem le_sat_of_zero (h : g x y = 0) : x ≤ g.sat y :=
  le_iSup_of_le (⟨x,h⟩ : {x // g x y = 0}) le_rfl

theorem le_sat (g : Gap α) (x) : x ≤ g.sat x := le_sat_of_zero (g.self _)

theorem sat_mono (g : Gap α) : Monotone g.sat :=
  fun _ _ h => iSup_le fun x => le_sat_of_zero (g.zero_trans x.prop (g.zero h))

namespace Lower

variable (hg : g.Lower)
include hg

theorem sat_zero (y : α) : g (g.sat y) y = 0 := by
  unfold sat
  rw [hg]
  · exact nonpos_iff_eq_zero.mp (iSup_le fun x => x.prop.le)
  · exact fun a b => ⟨⟨a.val ⊔ b.val, g.sup_zero.mpr ⟨a.prop,b.prop⟩⟩, le_sup_left, le_sup_right⟩

theorem le_sat_iff : x ≤ g.sat y ↔ g x y = 0 :=
  ⟨fun h => g.zero_trans (g.zero h) (hg.sat_zero y), le_sat_of_zero⟩

theorem sat_left (x y : α) : g (g.sat x) y = g x y :=
  g.congr_left (hg.sat_zero x) (g.zero (g.le_sat x))

theorem sat_right (x y : α) : g x (g.sat y) = g x y :=
  g.congr_right (hg.sat_zero y) (g.zero (g.le_sat y))

theorem sat_le_sat : g.sat x ≤ g.sat y ↔ g x y = 0 := by
  rw [hg.le_sat_iff, hg.sat_left]

theorem sat_inf (x y : α) : g.sat (x ⊓ y) = g.sat x ⊓ g.sat y := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_inf_iff, hg.le_sat_iff, hg.le_sat_iff, hg.le_sat_iff, g.inf_zero]

/-- Saturation as closure operator. -/
def closure : ClosureOperator α :=
  ClosureOperator.mk₂ g.sat g.le_sat (fun _ _ h => hg.sat_le_sat.mpr (hg.le_sat_iff.mp h))

end Lower
end Gap

end OAI.NumberTheory.Langlands.BlochKato.Section
