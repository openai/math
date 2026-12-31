module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Rim.Widths
import Mathlib.Tactic.LinearCombination

/-! # Slot lengths specialized to a sector family -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

variable {L : Type*} [CompleteLattice L] {Δ : Type}
variable {len : L → ℝ} {W k : L} {wall : Δ → ℝ → L} {r : Rim} {ρ : Rate}
variable {ι : Type} [Fintype ι]

namespace Marked

variable {v : ℝ} {ok : ℝ → Prop} (h : Marked len W k wall r v ok)
include h

theorem single (η : Δ) {s : ℝ} (hs : 0 ≤ s) (hok : ok s) :
    len W - len (k ⊔ wall η s) = r.basic v s := by
  simpa using h.joint (ι := Unit) (fun _ => η) (fun _ => s)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => hs) (by simpa)

variable (η : ι → Δ) (hz : Fintype.card ι * r.hz = 1)
include hz

theorem paid {s : ℝ} (hs : 0 ≤ s) (hok : ok s) :
    ∑ i, (len W - len (k ⊔ wall (η i) s)) =
      len W - len k - r.f * v * (r.z - s) := by
  simp_rw [h.single _ hs hok]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Rim.basic, h.full, Rim.full]
  linear_combination (r.f * v * s) * hz

theorem left [Nonempty ι] (he : Function.Injective η)
    {s : ℝ} (hs : 0 ≤ s) (hok : ok (Fintype.card ι * s)) :
    len (⨅ i, (k ⊔ wall (η i) s)) - len k = r.f * v * (r.z - s) := by
  have g := h.joint η (fun _ => s) he (fun _ => hs)
    (by simpa [nsmul_eq_mul])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Rim.basic] at g
  have a := h.full
  rw [Rim.full] at a
  linear_combination a - g - (r.f * v * s) * hz

end Marked

theorem Global.paid (h : Global len W k wall r ρ) (η : ι → Δ)
    (hz : Fintype.card ι * r.hz = 1) (hw : r.z = 1) (ha : r.Admits ρ.τ 1) :
    ∑ i, (len W - len (k ⊔ wall (η i) 1)) =
      len W - len k + r.f * Fintype.card ι * ρ.q false := by
  simp_rw [h.individual _ 1 zero_le_one ha]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Rate.loss, Rim.loss, h.full,
    Rate.full, Rim.full, hw]
  linear_combination (r.f * ρ.area r.x r.y) * hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
