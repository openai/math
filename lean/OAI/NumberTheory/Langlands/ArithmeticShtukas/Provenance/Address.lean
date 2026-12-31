module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault

/-!
Column address and year order in movement tests
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Dust Filter

public theorem collect_deg {K : Ac.{0}} [Tensor K] (E : Costumer K)
    (t : Tray) (a : Tokens) (h : a ⊆ t.kit.tokens) :
    E.collect t (deg a) = (E.mill t).safeCol (t.cell a) := by
  rw [Costumer.collect,Tray.voucher_eq h]

public theorem schedule_eventually (i : MainIdx) (P : Run → Prop) :
    (∀ᶠ j in (schedule.over i).f, P j) ↔
      ∀ᶠ lag in UFrame.omega.f, ∀ᶠ u in UFrame.omega.f, ∀ᶠ k in Rush.frame.f,
        P ⟨⟨⟨i,lag⟩,u⟩,k⟩ := Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
