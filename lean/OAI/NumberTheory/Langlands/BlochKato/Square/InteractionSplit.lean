module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Interaction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exterior splits and construction of gauge path
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {C : Canopy}

namespace Interaction

variable [MulAction Sym C.Crown] (I : Interaction C)

/-- Exterior inequality for two smaller stamps implies a shift split on all
natural crowns. -/
theorem split_nat (p q r : C.P) (hq : C.wt q ≤ C.wt p) (hr : C.wt r ≤ C.wt p)
    (h : ∀ d, Wide d →
      C.shift p ⊤ (C.wt p+d) ≤ C.shift q ⊤ (C.wt p+d) ⊔ C.shift r ⊤ (C.wt p+d))
    {x} (hx : I.reader.Natural x) :
    C.shift p x ≤ C.shift q x ⊔ C.shift r x := by
  have a := I.split p q r (C.wt p) h x
  rw [sub_self] at a
  have b := I.reader.dominates 0 x
  rw [C.zero,map_zero] at b
  have qpos : 0 ≤ C.wt p - C.wt q := fun i => sub_nonneg.mpr (hq i)
  have rpos : 0 ≤ C.wt p - C.wt r := fun i => sub_nonneg.mpr (hr i)
  exact (C.mono p b).trans (a.trans (sup_le_sup
    (C.mono q (hx qpos)) (C.mono r (hx rpos))))

theorem splits (p q : C.P) (w e : Width)
    (hp : C.wt p = w) (hq : C.wt q = w)
    (h : ∀ d, Wide d → C.shift p ⊤ (e+d) ⊔ C.shift q ⊤ (e+d) = ⊤) :
    I.reader.Splits p q w e := by
  intro x
  have a := I.split 0 p q e (fun d hd => by rw [h d hd]; exact le_top) x
  rwa [C.zero,map_zero,sub_zero,hp,hq] at a

end Interaction

open Filter Topology
open scoped NNReal

namespace GaugePath

def step (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)

theorem step_anti : Antitone step :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)

theorem step_le (n) : step n ≤ 1 := by simp [step]

def ray (f : ℝ≥0 →+ C.P) (h : ∀ t i, C.wt (f t) i = t) : GaugePath C where
  full := f 1
  small n := f (step n)
  back n := f (1 - step n)
  sum n := by rw [← map_add, tsub_add_cancel_of_le (step_le n)]
  grows {n m} le := by
    refine ⟨f (step n - step m), ?_, ?_⟩
    · rw [← map_add]
      congr 1
      apply add_right_cancel (b := step m)
      rw [tsub_add_cancel_of_le (step_le m), add_assoc,
        tsub_add_cancel_of_le (step_anti le), tsub_add_cancel_of_le (step_le n)]
    · rw [← map_add, add_tsub_cancel_of_le (step_anti le)]
  wide n i := by rw [h]; unfold step; positivity
  limit := by
    rw [tendsto_pi_nhds]
    intro i
    have k : Tendsto (fun n => (step n : ℝ)) atTop (𝓝 0) := by
      simp [step,-one_div,tendsto_one_div_add_atTop_nhds_zero_nat]
    simpa [h,NNReal.coe_sub (step_le _)] using k.const_sub 1

end GaugePath

end OAI.NumberTheory.Langlands.BlochKato.Square
