module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Kernel degree proportionality. -/
class KD (W : Coh) [W.Here] (P : GoodSet) : Prop where
  prop {F G : W.C.RF} : F.WeakRF P → G.WeakRF P → ∀ (B : Box) (w : ℝ),
    W.deg (F.T w) (F.evalKer B w) * G.ρ = W.deg (G.T w) (G.evalKer B w) * F.ρ

theorem deg_evalKer_prop {W : Coh} [W.Here] {P : GoodSet} [W.KD P]
    {F G : W.C.RF} (hf : F.WeakRF P) (hg : G.WeakRF P) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) * G.ρ = W.deg (G.T w) (G.evalKer B w) * F.ρ :=
  KD.prop hf hg B w

end OAI.NumberTheory.BSD.RADCOM.Coh
