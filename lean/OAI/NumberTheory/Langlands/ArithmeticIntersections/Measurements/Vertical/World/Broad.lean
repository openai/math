module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops

/-!
# Voucher in broad raw worlds

What purchases are free, when the price test is probe comparison through broad contexts?
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World

open Exposure Filter
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} (w : World D)
variable {X : Type} [Finite X] (x : L → X)

theorem voucher [Nontrivial N] [Engine] [VerticalSystem] [VenueAPI] :
    Voucher D.model w x (fun z => w.Allows (fun n => (z (D.c n)).pull (x ∘ κ n))) where
  all z := by
    rw [← allows_iSup]
    exact iff_of_eq (congrArg w.Allows (funext fun n => by rw [iSup_apply, State.pull_iSup]))
  approx h ε he := by
    obtain ⟨y,hy,g⟩ := h (ENNReal.ofReal (ε/2)) ((ENNReal.ofReal_pos.mpr (half_pos he)).ne')
    filter_upwards [hy _ (half_pos he)] with n hn
    exact (hn.shift (ε/2)).mono ((Probe.gap_le_ofReal_iff (half_pos he).le).mp
      ((Probe.gap_pull ..).trans (g _))) (by linarith)
  bit b V := by
    simp_rw [Scene.pull_record]
    exact allows_bit (w := w) (u := x ⁻¹' V)
  upgrade a t P r b := by
    rw [allows_upgrade, grade_proper]; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World
