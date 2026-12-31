module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawGrid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel.CodingPanel

/-!
# Canonical panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}

namespace Raw.Sound

variable [Lattice P] [Nonempty P]
  {v : P → ℝ} {a : ∀ i, Raw (C i) P}
  (ha : Sound U v a) (γ : ∀ i, Pigment V (a i).Y)

@[instance_reducible] def panel : Panel (U.ranked C).cat P V where
  grid := ha.grid
  ink p l := ha.coding.cols p (fun i => γ i l)

theorem panel_coded : (ha.panel γ).Coded a γ :=
  ⟨ha.coding, fun _ _ => rfl⟩

end Raw.Sound

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
