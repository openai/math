module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Standard parts for prices

For a limited internal exponent, take its standard part. This file
connects ordinary convergence to prices, especially for the varying
durations and normalizations in the circuit.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter

/-- Real standard part, used on limited inputs. -/
def stdPart (x : ℋ ℝ) : ℝ := Classical.epsilon (Cv x)

variable {x y : ℋ ℝ} {a b : ℝ}

theorem stdPart_congr (h : Ev (x = y)) : stdPart x = stdPart y :=
  congrArg (fun f => Classical.epsilon (α := ℝ) f) <|
    funext fun _ => propext ⟨fun hx => hx.congr_ev h, fun hy => hy.congr_ev (h.mono Eq.symm)⟩

theorem Gauge.Dom.cv_stdPart (h : ordinary.Dom x 1) : Cv x (stdPart x) :=
  Classical.epsilon_spec h.exists_cv

theorem Cv.stdPart_eq (h : Cv x a) : stdPart x = a :=
  tendsto_nhds_unique h.dom.cv_stdPart h

theorem cv_stdPart (h : Ev (a ≤ x ∧ x ≤ b)) : Cv x (stdPart x) := by
  obtain ⟨_, -, hx⟩ := exists_cv_mem (isCompact_Icc (a := a) (b := b)) h
  exact hx.dom.cv_stdPart

theorem stdPart_mem (h : Ev (a ≤ x ∧ x ≤ b)) : a ≤ stdPart x ∧ stdPart x ≤ b :=
  (cv_stdPart h).mem_closed (s := Set.Icc a b) isClosed_Icc h

theorem stdPart_const (r : ℝ) : stdPart r = r :=
  cv_const.stdPart_eq

variable (K : Scale)

/-- A power has magnitude exponent `a` precisely for exponent with standard part `a`
(in the sense of `Cv`). -/
theorem Scale.mag_rpow_cv_iff : K.Mag a (K.val ^ x) ↔ Cv x a := by
  have norm [Cur] (z : ℝ) : ‖K.val ^ z‖ = K.val ^ z :=
    Real.norm_of_nonneg (Real.rpow_pos_of_pos K.pos _).le
  have cmp [Cur] (z w : ℝ) : K.val ^ z ≤ K.val ^ w ↔ z ≤ w :=
    Real.rpow_le_rpow_left_iff K.one_lt
  simp only [Mag, Bd, Lo, norm, cmp]
  constructor
  · rintro ⟨h, g⟩
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨d, hcd, hd⟩ := exists_between hc
      exact (g _ hd).mono fun hx => hcd.trans_le hx
    · obtain ⟨d, hd, hdc⟩ := exists_between hc
      exact (h _ hd).mono fun hx => hx.trans_lt hdc
  · intro h
    exact ⟨fun _ hc => h.eventually (ge_mem_nhds hc), fun _ hc => h.eventually (le_mem_nhds hc)⟩

theorem Cv.mag_rpow (h : Cv x a) : K.Mag a (K.val ^ x) :=
  (K.mag_rpow_cv_iff).mpr h

theorem Scale.mag_exp_cv_iff :
    K.Mag a (Real.exp x) ↔ Cv (x / Real.log K.val) a := by
  have e : (fun [Cur] => K.val ^ (x / Real.log K.val)) = (fun [Cur] => Real.exp x) := by
    funext _
    rw [Real.rpow_def_of_pos K.pos, mul_div_cancel₀ _ (Real.log_pos K.one_lt).ne']
  rw [← K.mag_rpow_cv_iff, e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
