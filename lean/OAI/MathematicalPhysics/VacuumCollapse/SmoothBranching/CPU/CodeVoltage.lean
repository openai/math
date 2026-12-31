module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Voltage bounds

Cc3.2, Vb. Requested rate for the bridge of node `n` in the layout.
With duration `t`, this pays the assigned voltage drop
(`layout.gain`) with reserve `2ι`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith Ultra.UPar
open Ultra Param Code

def bridgeRate [Built] : Hy (Node → ℝ) :=
  fun n => (1 + t - layout.gain volts n - 2 * ι) / t

theorem volts_valid : Ev volts.Valid := by
  have h : Ev (a ≤ aG ∧ aW ≤ aG) := by upar
  filter_upwards [h] with _ h
  exact ⟨h.1, h.2⟩

theorem t_bounds : Ev (0.7 ≤ t * Λ ∧ t * Λ ≤ 0.8) := by upar

variable [Built] [BuiltOK]

theorem gain_bounds : Ev (∀ n, 0 ≤ layout.gain volts n ∧ layout.gain volts n ≤ t/2) := by
  have h : Ev (0 ≤ t/2 ∧
      (aG - a) / ampLen ≤ t/2 ∧
      (aG - aW) / ampLen ≤ t/2) := by upar
  filter_upwards [volts_valid, BuiltOK.ampLen, h] with _ hv hl h n
  refine ⟨layout.gain_nonneg hv n, ?_⟩
  rcases layout.gain_cases volts n with hn | hn | hn <;> rw [hn]
  · exact h.1
  · rw [hl]
    exact h.2.1
  rw [hl]
  exact h.2.2

theorem bridgeRate_bounds : Ev (∀ n,
    Λ ≤ bridgeRate n ∧ bridgeRate n ≤ 2 * Λ ∧
    1 + 0.1 / Λ ≤ t * bridgeRate n ∧ t * bridgeRate n ≤ 1 + 2 / Λ ∧
    1 + t - t * bridgeRate n = layout.gain volts n + 2 * ι) := by
  refine ev_forall.mpr ?_
  intro n
  have h := Ev.all gain_bounds n
  unfold bridgeRate
  have ht := t_bounds
  generalize @t = τ at *
  have tp : Ev (0 < τ) := by upar [ht]
  let u : Hy ℝ := 1 + τ - layout.gain volts n - 2 * ι
  have hu : Ev (Λ * τ ≤ u ∧ u ≤ 2 * Λ * τ ∧ 1 + 0.1 / Λ ≤ u ∧ u ≤ 1 + 2 / Λ) := by
    unfold u
    upar [h, ht]
  filter_upwards [tp, hu] with _ p hu
  rw [mul_div_cancel₀ _ p.ne']
  exact ⟨(le_div_iff₀ p).mpr hu.1, (div_le_iff₀ p).mpr hu.2.1, hu.2.2.1,
    hu.2.2.2, by rarith⟩

lemma std_bridgeRate : Std YY bridgeRate := by
  have hs : Std YY (t, ι, volts) := by upar
  exact BuiltOK.std_layout.map₂ hs
    (fun l (t, ι, v) n => (1 + t - l.gain v n - 2 * ι) / t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
