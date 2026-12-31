module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamCurve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup

/-!
# F-order-one and F-box price formulas in log-frequency
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


/-- Three lanes after canceling the constant active baseline.
  `f` is the increment only. -/
def translate (a b mass side wt c d : ℝ) (f : ℝ → ℝ) :=
  (mass-side)*c + side*d + wt * ∫ u in Ioc (-log b) (-log a), f u

/-- Cost, the negative of twice the correction. -/
def cost (a b mass side wt : ℝ) (σ : Rise) (x : Mode) :=
  translate a b mass side wt x.m x.n (fun u => x.h * latch σ a b u)

/-- Distance-squared per rate. `mass` includes the spectator; `side` is
the spectator mass; thus `mass-side` is the basic log-cardinality. -/
def energy (a b mass side wt : ℝ) (σ τ : Rise) (x y : Mode) :=
  translate a b mass side wt ((x.m-y.m)^2) ((x.n-y.n)^2)
    (fun u => (x.m + x.h * latch σ a b u - (y.m + y.h * latch τ a b u))^2 - (x.m-y.m)^2)

lemma symmetric (a b mass side wt) (σ τ : Rise) (x y : Mode) :
    energy a b mass side wt σ τ x y = energy a b mass side wt τ σ y x := by
  unfold energy
  rw [sub_sq_comm x.m,sub_sq_comm x.n]
  congr 1
  funext u
  rw [sub_sq_comm (x.m + _)]

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X]
variable (b : Beam p X D)

local notation "basic" => log (Nat.card X)
local notation "side" => log (Nat.card D)

lemma compact (c d : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (k : ∀ u, u ∉ Ioo (-log b.t.b) (-log b.t.a) → f u = c) :
    b.balance (log b.t.M*c) (Line.cost b.t.lo b.t.hi f) (log b.t.M*d) =
      translate b.t.a b.t.b basic side b.weight c d (fun u => f u - c) := by
  have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (f := fun u => f u - c) measurableSet_Ioc
    (Ioc_subset_Ioc b.t.low (show -log b.t.a ≤ b.t.hi from le_rfl))
    (fun u hu => sub_eq_zero.mpr (k u fun hy => hu.2 (Ioo_subset_Ioc_self hy)))
  unfold Beam.balance Line.cost translate
  rw [← h, integral_sub (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (integrable_const _),
    setIntegral_const, smul_eq_mul, volume_real_Ioc_of_le b.t.order,b.t.len]
  field_simp [(log_pos b.t.one_lt).ne']
  ring

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
