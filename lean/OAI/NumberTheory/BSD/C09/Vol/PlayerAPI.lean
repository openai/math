module

public import OAI.NumberTheory.BSD.C09.Vol.Full

public section
namespace OAI.NumberTheory.BSD.C09

/-- Construction of all numerical data and laws, from a good normalized kernel
compatible with a given deck, having masks, pressure and clear-slot upgrades,
and obeying the energy budget. -/
class PlayerAPI : Prop where
  exists_full {G : PhaseGroup} (hG : G.Standard) (D : Deck G)
      (T : Kernel D.A G) [T.Sound] (M : Tickets T) (s : Silks T)
      (hcode : ∀ w p, T.cost.Regular p → D.Code (T.tape w) (T.K w p))
      (htr : ∀ w p, T.cost.Regular p → ∀ z, D.tr (T.tape w) (T.K w p) z = T.K w (p.tr z))
      (hM : M.Pressure)
      (a : ℕ) (ha : 0 < a) (C : ℝ) (hC : 0 ≤ C)
      (hreg : ∀ p : WaveSum, T.cost.Regular (p.profile G))
      (hb : T.cost.WaveBound a C) :
      ∃ N : Numerics, N.a = a ∧ (⟨T, M, N⟩ : Player D).Full

end OAI.NumberTheory.BSD.C09
