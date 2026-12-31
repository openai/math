module

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.CreditLine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp

/-!
# Amplitude rebate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F}

open Lab

variable {ι : Type} {L : Lab ι} {V : Venue L} {z : ι → ℂ} {M n : ℝ}
    {x : V.C.Obj → ℂ} {δ : g.d.Leg → ℝ}

private lemma refund :
    g.amp δ * (M / n * g.clock.vol δ) = M / g.amp δ / n := by
  have e : g.amp δ * g.clock.vol δ = (g.amp δ)⁻¹ := by
    have h := g.clock.vol_pos δ
    rw [Config.amp, inv_inv]
    apply (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 h).ne').mpr
    exact (Real.mul_self_sqrt h.le).symm
  rw [mul_left_comm, e]
  ring

lemma energy (h : V.Funds z (M / n * g.clock.vol δ) x) :
    V.Funds z (M / g.amp δ / n) (g.amp δ • x) := by
  have k := h.smul (g.amp δ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (g.amp_pos _), refund] at k
  exact_mod_cast k

end OAI.NumberTheory.Langlands.ArithmeticShtukas
