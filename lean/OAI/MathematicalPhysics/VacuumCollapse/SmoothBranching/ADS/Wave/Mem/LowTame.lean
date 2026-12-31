module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Scales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierBand

/-!
# A budget used in membrane estimates

Allow losses to any positive power of the large logarithm (`K.logSize`).
This refines pricing at zero and is used in particular to express
Schwartz bounds on normalized packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

/-- Subpower losses with respect to the large logarithm. -/
abbrev haze : Budget := ksubpow K.logSize

theorem haze_le_thin : haze ≤ thin := ksubpow_le_thin _

theorem haze_logSize : 1 ≺ₖ[haze] K.logSize :=
  KHuge.strict_subpow K.real_lt_logSize

theorem haze_bound_iff {x y : K} :
    x ≲ₖ[haze] y ↔ ∀ n : ℕ, |x|^n ≤ K.logSize * |y|^n :=
  KHuge.bound_subpow_iff K.real_lt_logSize

theorem haze_price {x : K} (hx : x ≲ₖ[haze] 1) : Price 0 x := by
  rw [price_iff_kbound, mon_zero]
  exact hx.mono haze_le_thin

theorem haze_log : K.logSize.log ≲ₖ[haze] 1 := by
  have hp : 0 < K.logSize.log := by simpa using log_large K.real_lt_logSize 0
  rw [haze_bound_iff, abs_of_pos hp, abs_one]
  simpa only [one_pow, mul_one] using fun n => (log_small K.real_lt_logSize n).le

theorem haze_halo : halo ≲ₖ[haze] 1 :=
  KBound.trans (.of_le halo_pos.le <| by simpa using (halo_small 1).le) haze_log

theorem haze_slip_inv : slip⁻¹ ≲ₖ[haze] 1 :=
  KBound.trans (.of_le (inv_pos.mpr slip_pos).le <| by simpa using (slip_small 1).le)
    haze_halo

variable {A B R S : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]

/-- Schwartz bounds in a budget. -/
structure SchwartzCap (b : Budget) (M : K) (f : A → B) : Prop where
  band : PhaseBand 0 0 f
  bound (m n : ℕ) (x : A) (v : Fin n → A) :
    (∀ i, Cart.size (v i) ≤ 1) →
    (1 + Cart.size x)^m * Cart.size (iterZ n f x v) ≲ₖ[b] M

/-- Subpower-of-log Schwartz bounds. -/
abbrev LowTame (f : A → B) := SchwartzCap haze 1 f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
