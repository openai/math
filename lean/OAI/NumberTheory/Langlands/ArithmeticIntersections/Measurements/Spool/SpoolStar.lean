module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool.SpoolLaw
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.Score.ConstLaw

/-! # Repeated epsilon-free XOR gate on three spooled bit registers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory
open scoped Ac

variable {I : Type} {c : Clock I}

namespace Spool

/-- Full tensor-power matrix realizing a slot-wise gate. -/
theorem power_move {b : I → ℕ} {α : Type} {X : PureWire c}
    (e : Layout b α X) (t : α → α) (g : ∀ i, X.idx i → X.idx i)
    (h : ∀ i x j, e i (g i x) j = t (e i x j)) :
    power e (moveMatrix t) = fun i => moveMatrix (g i) := by
  classical
  funext i
  ext x y
  rw [power, Matrix.of_apply]
  simp_rw [moveMatrix_apply, ← h]
  rw [Finset.prod_boole]
  simp [← funext_iff]

abbrev bit (c : Clock I) : Layout (fun i => c.n i ^ 2) Bool c.bit :=
  fun _ => .refl _

/-- Three bit registers. -/
abbrev triple (c : Clock I) := zip (bit c) (zip (bit c) (bit c))

/-- The two-leaf star permutation on single bits. -/
def fork (z : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (z.1, xor z.1 z.2.1, xor z.1 z.2.2)

abbrev star (c : Clock I) := (Control.add c).both (Control.add c)

theorem power_fork (c : Clock I) :
    power (triple c) (moveMatrix fork) =
      (fun i => moveMatrix (fun z => (star c).perm i z)) :=
  power_move _ _ _ (fun _ _ _ => rfl)

variable {K : Ac} [Tensor K] {F : Frame c K}

theorem gate_power (h : F.Law) :
    (h.control (star c)).hom = F.map _ _ (power (triple c) (moveMatrix fork)) := by
  rw [power_fork]
  rfl

variable [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]

theorem bit_single {x : Assignment F} {v} (hx : x.Gaussian v) :
    Spool F _ _ _ (bit c) (x.flag c.bit) :=
  single (bit c) (.of_forall (fun _ => by simp [Clock.bit, Clock.ofBits])) hx

theorem zero_gaussian (h : F.Valid) : (0 : Assignment F).Gaussian 0 where
  nonneg := le_rfl
  tensor X Y := (F.pack_zero_zero ..).symm
  natural X Y m r := by
    change (F.map X Y m).push ((0 : Score _).ge r) ≤ (0 : Score _).ge r
    by_cases a : r ≤ 0 <;> simp [Score.zero_def, Score.ge_constant, a]
  law X := by
    change ((0 : Score _).law) = _
    simp [Score.zero_def, Score.law_constant, Sb.rk_top, h.len_obj]
    rfl

theorem star_law (h : F.Valid) {x y : Assignment F} {v w}
    (hx : x.Gaussian v) (hy : y.Gaussian w) :
    let leaves := F.pack _ _ (x.flag c.bit) (y.flag c.bit)
    let f := F.right c.bit _ leaves
    ((carry (h.control (star c)).toIsoA f).pairLaw f).map (fun z => z.1 - z.2) =
      gaussianReal 0 (motion h.toLaw (star c) leaves).toNNReal := by
  have sp := (bit_single (zero_gaussian h)).tensor ((bit_single hx).tensor (bit_single hy))
  rw [Assignment.flag_zero, Frame.zero_pack] at sp
  exact sp.law h (divisible_sq c) _ _ (gate_power h.toLaw)

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
