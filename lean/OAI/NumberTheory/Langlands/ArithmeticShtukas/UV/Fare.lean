module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Unary yaw fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT

open Classical in
/-- The URI yaw fee, independent of stencil or quantity. -/
def fare (c : ℝ) (_ : Qty) (s : Set Unit) : ℝ := if () ∈ s then c else 0

lemma fare_univ (c : ℝ) (w : Qty) : fare c w Set.univ = c :=
  ite_eq_left (Set.mem_univ ())

lemma fare_empty (c : ℝ) (w : Qty) : fare c w ∅ = 0 :=
  ite_eq_right (Set.notMem_empty ())

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
