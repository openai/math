module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit
public import OAI.NumberTheory.Langlands.Digit.Scale

/-!
# Common normalization for digit shells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Filter

abbrev digitScale (o : OrdFrame) : Digit.Scale where
  u := o.U.ultra
  n := Nat.factorial
  M i := o.M i
  tends := tendsto_atTop_mono Nat.self_le_factorial (tendsto_id'.mpr o.free)
  pos := Eventually.of_forall fun _ => by positivity

theorem digitFiniteRate_iff (o : OrdFrame) (D : ℕ → Type) :
    o.digitScale.FiniteRate D ↔ o.labScale.Regular D := by
  refine exists_congr fun _ => eventually_congr (.of_forall fun i => ?_)
  exact (div_le_iff₀ (o.R_pos i)).symm

theorem digitFiniteRate (o : OrdFrame) (D : Lab o.kit) :
    o.digitScale.FiniteRate (fun i => D.seq i) :=
  (o.digitFiniteRate_iff _).mpr D.ok_seq

theorem digitRate (o : OrdFrame) (D : Lab o.kit) :
    o.digitScale.rate (fun i => D.seq i) = o.labScale.rate D := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
