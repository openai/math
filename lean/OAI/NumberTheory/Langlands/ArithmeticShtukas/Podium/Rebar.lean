module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel

/-!
# Increasing the overhead parameter

For use when aligning a verified ticket with an offered rate.
Only C changes; the Straits etc. for actual tickets are
unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Mountain Clearance

abbrev rebar (c : TariffCard) (z : ℚ) : TariffCard :=
  ⟨c.g,(z-1)/2⟩

lemma rebar_bar (c : TariffCard) (z : ℚ) : (rebar c z).bar = z := by
  change 2*((z-1)/2)+1=z
  ring

lemma rebar_C {c : TariffCard} {z : ℚ} (h : c.bar ≤ z) : c.C ≤ (rebar c z).C := by
  change _ ≤ (z-1)/2
  unfold TariffCard.bar at h
  linarith

lemma panel_card_lt {x y : Panel} {d : ℕ} {c : TariffCard} {s : ℕ → ℕ}
    (h : (x.thermo y d c).Ready s) : c.g < c.C :=
  have h' : c.g < c.C * 1 := h.cash
  (mul_one c.C) ▸ h'

lemma rebar_ready {x y : Panel} {d : ℕ} {c : TariffCard} {s : ℕ → ℕ}
    (h : (x.thermo y d c).Ready s) {z : ℚ} (hz : c.bar ≤ z) :
    (x.thermo y d (rebar c z)).Ready s := by
  refine ⟨h.twin, h.x, h.y, h.dx, h.dy, h.g,
    h.C.trans_le (rebar_C hz), ?_⟩
  change c.g < (rebar c z).C * 1
  rw [mul_one]
  exact (panel_card_lt h).trans_le (rebar_C hz)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
