module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles
import Mathlib.Data.Fintype.BigOperators

/-! # Chart associated to a pole space -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable (P : Type) [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def Chart.ofPoles : Chart P where
  width := Poles.width
  mono := Poles.width_mono
  H := Poles.H P
  width_H := (Poles.width_box (1,0)).trans (add_zero _)

@[simp] theorem Chart.width_ofPoles : (Chart.ofPoles P).width = Poles.width := rfl

@[simp] theorem Chart.H_ofPoles : (Chart.ofPoles P).H = Poles.H P := rfl

theorem poles_strong : ∃ e : P, Strong e := by
  refine ⟨Poles.rect P (1,1), ?_, ?_⟩
  · rw [← map_zero (Poles.rect P)]
    exact Poles.box_mono ⟨zero_le_one, zero_le_one⟩
  intro x
  let p := Poles.cover x
  refine ⟨max (max p.1 p.2) 1, lt_max_of_lt_right one_pos, ?_⟩
  rw [← map_smul]
  apply (Poles.cover_le x _).mp
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one] using
    (show p ≤ (max (max p.1 p.2) 1, max (max p.1 p.2) 1) from
     ⟨(le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..)⟩)

theorem Chart.localVol_ofPoles {n : ℕ} (c : Local P n) :
    (Chart.ofPoles P).localVol c = Poles.vol c.1 * Poles.vol c.2 := by
  rw [localVol, Fintype.prod_sum_type, Poles.vol, Poles.vol,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
