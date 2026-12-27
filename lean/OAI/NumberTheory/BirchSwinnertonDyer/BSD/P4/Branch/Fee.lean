module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FeeTame

/-!
# The removal cost as a pole fee

The fee in a branch removal is a nonnegative shift supported at
one chosen place. This is used both for function-space estimates
and for insertion cubes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


namespace Branch

/-- Pole charged at removal. -/
abbrev costPole (b : Branch) (X Y : Ribbon) : Wide.Pole (Place ℚ) :=
  Finsupp.single b.place (b.cost X Y)

section

variable (b : Branch) (X Y : Ribbon)

lemma costPole_nonneg : 0 ≤ b.costPole X Y :=
  Finsupp.single_nonneg.mpr (b.cost_nonneg ..)

lemma fee_eq_shift : b.fee X Y = Wide.Fee.shift (b.costPole X Y) := rfl

lemma fee_pay (p) : (b.fee X Y).pay p = p + b.costPole X Y :=
  Wide.Fee.shift_pay ..

lemma le_fee_pay (p) : p ≤ (b.fee X Y).pay p := by
  rw [fee_pay]; exact le_add_of_nonneg_right (b.costPole_nonneg X Y)

lemma fee_edge (v) (k) : (b.fee X Y v).edge k = k - b.costPole X Y v :=
  Wide.Toll.shift_edge ..

lemma fee_edge_le (v) (k) : (b.fee X Y v).edge k ≤ k := by
  rw [fee_edge]; exact sub_le_self _ (b.costPole_nonneg X Y v)

end


namespace Ctrl

variable {I : Type} {u : I → ℝ} {b : I → Branch} {X Y : I → Ribbon}
variable (h : Ctrl u b X) (hx : Ribbon.Geo u X) (hy : Ribbon.Geo u Y)
variable (hf : ∀ i, (b i).Fits (X i) (Y i))
include h hx hy hf

/-- Exponential-linear bound on pole bills. -/
lemma costPole : Wide.PoleCtrl u (fun i => (b i).costPole (X i) (Y i)) :=
  .single h.place (h.cost hx hy hf)

/-- Fee tameness follows; in particular both forward and backward
pole bounds are moderate whenever the input pole is. -/
lemma fee_tame : Wide.Fee.Tame Place.sizeR u (fun i => (b i).fee (X i) (Y i)) :=
  .shift (h.costPole hx hy hf).smallPole

end Ctrl
end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
