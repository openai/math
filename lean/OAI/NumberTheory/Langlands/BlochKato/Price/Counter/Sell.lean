module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Exchange
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Offer

/-!
# Kiosk theorem via the exchange solver
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter


theorem kiosk_of_exchange (ex : ExchangeAPI) : KioskAPI := by
  intro O K I _ _ _ s C p w G Kp hs
  have : Finite s := hs.full ▸ inferInstanceAs (Finite (p : Set I))
  let D : Display C p w G := ⟨hs.full, hs.width, hs.nn⟩
  let B := D.book hs.times
  let Sell := Sale w (listAt C G)
  have M : Market w Sell (listAt C Kp) := by
    refine ⟨hs.width, B.cm, Sale.nn D.stock, B.times, B.plus, Sale.drop, Sale.zero, ?_,
      ⟨_, hs.unit, C.bill_u⟩, ?_, ?_, ?_⟩
    · intro d
      obtain ⟨x, rfl⟩ := C.bill_surjective d
      obtain ⟨a, h⟩ := hs.cover x
      exact ⟨a, D.offer.mp h⟩
    · rintro _ _ a b ⟨x, h, rfl⟩ ⟨y, k, rfl⟩
      obtain ⟨z, o, l⟩ := hs.join h k
      rw [← C.bill_t]
      exact ⟨_, listed C o, l.bill_le⟩
    · rintro _ a ⟨x, h, rfl⟩
      exact D.offer.mp (hs.upper h)
    · rintro _ a b ⟨x, h, rfl⟩ o
      exact hs.lower h (D.offer.mpr o)
  obtain ⟨h, u, e, _⟩ := ex C M 1 zero_le_one (by
    intro n _ x a k b
    simpa using (M.lower (b := b) k))
  refine ⟨h, ?_, ?_⟩
  · intro x a g
    rw [← h.ofBill_bill]
    exact u _ _ (Sale.single (listed C g))
  · intro x a k
    rw [← h.ofBill_bill]
    exact e _ _ (listed C k)

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
