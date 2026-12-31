module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.LineItems
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.QuoteRoll

/-!
Masked price allowing a penalty on special requests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

/-- Price with penalties. -/
def premium (φ : I → ℕ → ℝ) : Probe c.D.data L :=
  ⨆ g, bill c x.base (x.hats φ g)

variable [Process] [Helpers]

lemma premium_zero : x.premium 0 = bill c x.kit .one := by
  have h := Invoice.exact_iff.mp (Invoice.bound x.base_good x.special_item)
  rw [Set.iUnion_singleton_eq_range,x.base_special,Finset.sum_const_zero,EReal.coe_zero,
    Probe.shift_zero] at h
  exact h.symm

variable (φ : I → ℕ → ℝ)

private lemma line_hats (g) :
    bill c x.base (x.hats φ g) =
      ⨆ v, bill c x.bare (x.chips φ (Sum.elim g v)) := by
  have h := Invoice.exact_iff.mp (Invoice.with_context x.bare_good (x.line_item φ)
    (x.legal_hats φ g))
  rw [x.lines,Finset.sum_const_zero,EReal.coe_zero,Probe.shift_zero] at h
  refine h.trans (iSup_congr fun v => ?_)
  exact (bill_same x.bare_good (x.legal_chips φ (Sum.elim g v))
    ((batch_sum _).trans (.comm ..))).symm

lemma premium_panel :
    x.premium φ = ⨆ d, bill c x.bare (x.chips φ d) := by
  rw [premium]
  simp only [x.line_hats]
  refine le_antisymm (iSup₂_le fun _ _ => le_iSup (fun d => bill c x.bare (x.chips φ d)) _)
    (iSup_le fun d => le_iSup₂_of_le (d ∘ .inl) (d ∘ .inr) ?_)
  rw [show Sum.elim _ _ = d by funext j; cases j <;> rfl]

lemma premium_pack (u : L → ℝ) :
    x.premium φ * c.D.score (0,0) id u =
      ⨆ d, c.frame.quote c.reader x.air (x.pack φ d u) := by
  rw [mul_comm, premium_panel, Probe.mul_iSup]
  refine iSup_congr fun d => ?_
  rw [bill_records (fun w => a.site (r.w w)) (fun _ => id) x.bare_good (x.legal_chips φ d) rfl]
  have legal : (batch (s := c.s) fun w => Stamp.record (a.site (r.w w)) id).Legal x.air :=
    legal_batch _ (fun _ => Stamp.legal_record _ _)
  have h := Frame.damp_ticket c.readerLaw noPenalty x.air_valid
    (legal.pair (x.legal_chips φ d)) (0,0) id u
  rw [LocalScene.reader_ticket] at h
  exact h.symm

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
