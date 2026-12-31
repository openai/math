module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Format
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit
public import OAI.NumberTheory.Langlands.LabScale.Make

/-!
# Ordinary tape label
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open OrdFrame Filter Topology

variable {o : OrdFrame} (K : Type) [Field K] [NumberField K]
  (m : Axes o) (W : Width o)

/-- The finite groups. -/
abbrev vec (n : ℕ) := m.ι n → OKMod K (W.L n)

theorem vec_card (n : ℕ) :
    Nat.card (vec K m W n) = (W.L n : ℕ) ^ (Nat.card (m.ι n) * Module.finrank ℚ K) := by
  rw [vec, Nat.card_fun, OKMod.card, mul_comm, pow_mul]

theorem vec_tends :
    Tendsto (fun n => logCard (vec K m W n) / o.R n) o.U.f
      (𝓝 (m.ρ * Module.finrank ℚ K * W.w)) := by
  apply ((m.tends.mul_const (Module.finrank ℚ K : ℝ)).mul W.tends).congr
  intro n
  rw [OrdFrame.R, logCard, vec_card, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  ring

theorem vec_regular : o.labScale.Regular (vec K m W) :=
  LabScale.regular_of_tendsto (vec_tends ..)

/-- The ordinary replica. -/
abbrev vecRep : Replica o.labScale.family :=
  o.labScale.make (vec K m W) (vec_regular ..)

/-- Ordinary tape. -/
abbrev vecLab : ALab o.kit := (vecRep K m W).obj

theorem vec_rate :
    o.labScale.rate (vecLab K m W).lab = m.ρ * Module.finrank ℚ K * W.w :=
  tendsto_nhds_unique (o.labScale.tendsto_rate _) (vec_tends ..)

/-- Coordinatewise reduction to another width. For a width with prime-power modulus,
this is the digit map, exactly with the centering convention in `realization:box`. -/
def read (U : Width o) (n : ℕ) (x : vec K m W n) : vec K m U n :=
  fun j => OKMod.mk _ _ (x j).rep

def readMap (U : Width o) :
    (vecLab K m W).lab.Map (vecLab K m U).lab :=
  ⟨o.U.map (read K m W U), ⟨fun n => ⟨read K m W U n, trivial⟩, fun _ => rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
