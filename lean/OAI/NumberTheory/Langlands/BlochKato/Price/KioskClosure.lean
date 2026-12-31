module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Exchange
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sell
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Market
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Criterion

/-!
# Gauge theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Counter

theorem exchangeAPI : ExchangeAPI := by
  intro O K I _ _ _ s _ C w sell keep m z d hd hyp
  obtain ⟨g, r, h₁, h₂, h₃, trade⟩ := m.clear z hd hyp
  obtain ⟨B, hB⟩ := r.plus
  let P := Charge.ofPair C (fun x => g (C.bill x))
    (fun _ => r.nn _)
    (by simp [r.zero])
    (by simp [r.one])
    (by intro x y; simp [r.times])
    (fun i a x => r.mono (Pre.bill_le_iff.mpr
      (Pre.gives_act i.property a (fun _ : Unit => x))))
    (Pre.patch s) B
    (by intro x y; simpa using hB (C.bill x) (C.bill y))
  have e x : P.ofBill x = g x := by
    obtain ⟨x, rfl⟩ := C.bill_surjective x
    exact P.ofBill_bill x
  exact ⟨P, fun x _ h => (e x).trans_le (h₁ _ _ h),
    fun x _ h => (e x).trans (h₂ _ _ h), h₃.trans_eq (e z).symm,
    fun x y h => by rw [e,e]; exact trade x y h⟩

end Counter

theorem kioskAPI : KioskAPI :=
  Counter.kiosk_of_exchange Counter.exchangeAPI

end OAI.NumberTheory.Langlands.BlochKato.Price
