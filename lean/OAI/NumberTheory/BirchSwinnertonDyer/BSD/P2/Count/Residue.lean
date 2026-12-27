module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountBounds

/-!
# The local tape at a finite place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter Topology

namespace Count

variable (F : Level) (v : FPlace F)

/-- Precision subgroup in the local integers. -/
def tail (m : ℕ) : AddSubgroup (LocalInt v.Completion) where
  carrier := {x | ‖(x : v.Completion)‖ ≤ ((v.p : ℕ) : ℝ)⁻¹ ^ m}
  zero_mem' := by
    simp only [_root_.Set.mem_ofPred]
    change ‖(0 : v.Completion)‖ ≤ _
    rw [norm_zero]; positivity
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' hx := (norm_neg _).trans_le hx

abbrev residue (m : ℕ) := LocalInt v.Completion ⧸ tail F v m

def tailLog (k : ℕ) (d : ℝ) := ⌈k * d / Real.log (v.p : ℕ)⌉₊

/-- Scale a slot with ceiling h to the unit ball by dividing by rho. -/
def rho (k : ℕ) (h : ℝ) : v.Completion :=
  ((v.p : ℕ) : v.Completion) ^ (-⌊k * h / Real.log (v.p : ℕ)⌋)

theorem rho_ne_zero (k : ℕ) (h : ℝ) : rho F v k h ≠ 0 := by
  unfold rho
  exact zpow_ne_zero _ (by exact_mod_cast v.p.property.ne_zero)

theorem tailLog_posPart (k : ℕ) (d : ℝ) :
    tailLog F v k d⁺ = tailLog F v k d := by
  rcases le_total 0 d with h | h
  · rw [posPart_of_nonneg h]
  have hp : 0 < Real.log (v.p : ℕ) := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  simp [tailLog, posPart_of_nonpos h, Nat.ceil_eq_zero.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h) hp.le)]

theorem tailLog_bounds (k : ℕ) (d : ℝ) :
    k * d⁺ ≤ tailLog F v k d * Real.log (v.p : ℕ) ∧
    tailLog F v k d * Real.log (v.p : ℕ) < k * d⁺ + Real.log (v.p : ℕ) := by
  rw [← tailLog_posPart]
  have h : 0 < Real.log (v.p : ℕ) := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _), (lt_div_iff₀ h).mp ?_⟩
  rw [add_div, div_self h.ne']
  exact Nat.ceil_lt_add_one (by positivity)

theorem limit_tailLog (σ : Scale) (d : ℝ) :
    Tendsto (fun n => Real.log (↑((v.p : ℕ) ^ tailLog F v (σ.k n) d) : ℝ) / σ.k n)
      σ.f (𝓝 d⁺) := by
  simp only [Nat.cast_pow, Real.log_pow]
  have h := ((tendsto_const_nhds (x := Real.log (v.p : ℕ))).div_atTop σ.k_real).const_add d⁺
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h <;>
    intro n <;>
    have hk : 0 < (σ.k n : ℝ) := by exact_mod_cast σ.k_pos n
  · rw [le_div_iff₀ hk, mul_comm]; exact (tailLog_bounds ..).1
  · rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne', mul_comm d⁺]
    exact (tailLog_bounds ..).2.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
