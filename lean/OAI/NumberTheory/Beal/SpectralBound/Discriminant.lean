module

public import OAI.NumberTheory.Beal.SpectralBound.Comparison
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Beal.WeightedSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {s : Input K}

theorem exists_covers (s : Input K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv (discr K) = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr s.finite_δ).and
      (Place.eventually_iff_fin.mp (Place.eventually_one hd)))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2⟩

theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.band.width_pos.trans z.width_lt

theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos h.q_pos

variable (s)

/-- Local contribution to target spectral inequality. -/
def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v

/-- Charged contribution. -/
def charge (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * summand s v -
    2 * s.band.width * log (v.abv (discr K))

def targetL : ℝ :=
  Module.finrank ℚ K * wsum (summand s) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

def targetR : ℝ :=
  Module.finrank ℚ K * (s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  rw [targetL, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  rfl

variable {s}

private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)

theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have hc : Total (charge s) (targetL s) := by
    simpa only [targetL, mul_neg, sub_neg_eq_add] using!
      (ht.mul (Module.finrank ℚ K)).sub ((total_disc K).mul (2 * s.band.width))
  exact (hc.eq_sum z.small (fun v hv => by simp [charge, hs v hv, z.covers.disc v hv])).symm

end OAI.NumberTheory.Beal.SpectralBound
