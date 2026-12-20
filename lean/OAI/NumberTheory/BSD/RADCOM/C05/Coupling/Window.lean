module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Cells

/-! Finite window for averaging. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

structure Window (a : PairData) where
  F : Finset (HMat ℕ)
  ne : F.Nonempty
  valid : ∀ i ∈ F, a.grade i

namespace Window

variable {a : PairData} (w : a.Window)

def scale : ℝ := (w.F.card : ℝ)⁻¹

theorem pos : 0 < w.scale := inv_pos.mpr (by exact_mod_cast w.ne.card_pos)

open scoped Classical in
def loss (H : HMat ℕ) : ℝ :=
  (w.F.filter fun i => i + H ∉ w.F).card * w.scale

end Window
end OAI.NumberTheory.BSD.RADCOM.C05.PairData
