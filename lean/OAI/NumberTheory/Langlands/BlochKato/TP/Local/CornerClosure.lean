module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stalk
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Separate
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Scalar

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

theorem exists_stalks (p : ℕ) [Fact p.Prime] : Nonempty (Stalks.{0} p) := by
  exact ⟨{
    patch := fun d => Corner.patch d.val
    σ := fun d => Corner.scalar d.val
    separates := fun d => Corner.separates d.val
    localize := fun _ _ _ _ h _ hx => Corner.localize _ _ _ _ (h _ hx)
    bit := fun d => Corner.bit d.val
    persist := fun le _ _ _ => Corner.persists le
    detects := fun _ _ => Corner.detects
    jump := fun _ _ => Corner.jump
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
