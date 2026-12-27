module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Bright.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Algorithm

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

open FP
variable {α : Type} [Code α] {B : α → ℝ} {H : α → FilterOp}

theorem kernel_AC (hB : AR B) (hB' : ∃ b : α → ℕ, F b ∧ ∀ x, |B x| ≤ b x) (hf : Fast H)
    {v : α → ℝ} (hv : AR v) :
    AC (fun x => kernel (B x) (H x) (v x)) := by
  exact kernel_impl hB hB' hf hv

theorem arch_AC {J : α → ℝ → ℂ}
    (hB : AR B) (hB' : ∃ b : α → ℕ, F b ∧ ∀ x, |B x| ≤ b x) (hf : Fast H)
    (he : ∀ x, Enhance (B x / 8) 2 (J x) (H x)) {d Y : α → ℝ}
    (hd : AR d) (hd' : ∃ b : α → ℕ, F b ∧ ∀ x, |d x| ≤ b x) (hY : AR Y) :
    AC (fun x => archTerm (row (B x) (H x) (d x)) (Y x)) := by
  exact arch_impl hB hB' hf he hd hd' hY

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
