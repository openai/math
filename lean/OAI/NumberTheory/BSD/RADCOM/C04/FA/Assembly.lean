module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Incoming
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper

public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift

class Assembly : Prop where
  assemble [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {ι : Type} (E : ι → Curve)
    (T : ∀ i, Tariff (E i)) (valid : ∀ i, (T i).Valid)
    (P : GoodSet) (hp : ∀ i p, p ∈ P → (E i).PGood p)
    (D₀ : ℕ → ℕ)
    (h : ∀ t : Triple, ∃ W : Coh, ∃ _ : W.Coords, LitReady D₀ W ∧
      ∀ i, ∃ B : Bay, B.Incoming t (T i) ∧ B.Receives W) :
    ∃ W : Coh, ∃ _ : W.Coords, LitReady D₀ W ∧
      ∃ _ : W.RRegular P, ∀ i, ∃ H : Recovery.Hamper W P (E i), H.Family (T i).C

end OAI.NumberTheory.BSD.RADCOM.C04.FA
