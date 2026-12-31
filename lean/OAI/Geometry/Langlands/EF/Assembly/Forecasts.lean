module
public import OAI.Geometry.Langlands.EF.Assembly.Assemble
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-! Numerical estimates for assembly. -/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Filter Page Slot Outer

variable {s : Scale} {k L m : ℕ}

/-- Upper bound on number of source bins. -/
private def binLimit (s : Scale) (k : ℕ) := ((k*2+2)*s.e) / (src s * s.Q)

private lemma packet_count {α : Type} [Bits α] (p : Layout s (Rail s k × α)) :
    p.count * (s.P * s.f) = (k * 2 * (s.e / s.H) + width α) * s.H := by
  have hrow : Nat.card (Row s) = s.P := by
    simp [Nat.card_eq_fintype_card, Row, Face, Scale.P_eq, ZMod.card]
  have hl := Nat.card_congr p.lane
  rw [Scale.card_lane, Nat.card_prod, Nat.card_prod, hrow, Nat.card_fin, Nat.card_fin] at hl
  have hp := Nat.card_congr p.packet
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, ← width, width_prod, width_fun, width_bitVec,
      Nat.card_prod, Nat.card_fin] at hp
  rw [hp, mul_assoc, hl]
  simp

/-- Counting all slots in one worker by the count at the minimum class. -/
private lemma ids : Nat.card (Slot.Id s) ≤ classes s * count s 0 := by
  have b (j : Fin (classes s)) : count s j.val ≤ count s 0 := by
    have pc : 0 < cap s 0 := by
      simp only [cap, Scale.P_eq, Scale.b_eq, Scale.t_eq]; positivity
    apply Nat.div_le_div_left _ pc
    unfold cap
    gcongr; simp
  simpa using Nat.card_le_card_of_injective
    (fun i : Slot.Id s => (i.1, Fin.castLE (b i.1) i.2)) (by
      rintro ⟨j,x⟩ ⟨i,y⟩ h
      obtain ⟨h,h'⟩ := Prod.mk.inj h
      cases h
      cases (show x = y from Fin.ext (congrArg (@Fin.val (count s 0)) h'))
      rfl)

private def recordWidth (s : Scale) : ℕ :=
  1 + ((ports s + ports s * (1 + (s.n^5 + s.n^4))) + maxSize s * s.h)

private lemma record_width : width (FullAsk s) = recordWidth s := by
  simp [FullAsk, Ask, Meta, Key, Port, Row, Face, recordWidth, maxSize]

local macro "vg" h:term : tactic => `(tactic|
  evprove =>
    grows unfold [recordWidth, maxSize, high, size, classes, cap, count, src, slots, G,
      binLimit, budget, bus, pages, ports, edges, overhead, portBound, need, packLen] [$h])

private lemma weather (hL : 100 ≤ L) (k : ℕ) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L, n⟩
      ∀ (B : ℕ), B ≤ binLimit s k →
      ∀ (g : TCGrid), g.w = s.h^5 → g.N = s.tiny 11 → Weather s B g := by
  evas 30 n =>
    intro s B hB g hw hN
    have hwk : Nat.card (Workers s) = s.T := by
      rw [Nat.card_prod, Scale.card_lane, Nat.card_fin]; vg hL
    have hShelf : Nat.card (Shelf s) ≤ s.T * (classes s * count s 0) := by
      rw [Nat.card_prod, hwk]; exact Nat.mul_le_mul_left _ ids
    have hTickets : Nat.card (Ticket s) = pages s * maxSize s := by simp [Ticket, Node]
    constructor <;> try simp only [hw, hN, record_width, hTickets]
    case workers => exact hwk
    case room =>
      apply le_trans (b := 2 * (binLimit s k * slots s) * s.Q) (by gcongr)
      vg hL
    case bin_fit =>
      apply lt_of_le_of_lt hB; vg hL
    case rows =>
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
      apply le_trans (Nat.mul_le_mul_right _ hB)
      vg hL
    case drops =>
      rw [Nat.card_prod, hwk, Nat.card_prod, Nat.card_fin, Nat.card_fin]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB))
      vg hL
    case shelves =>
      apply le_trans hShelf
      vg hL
    case shelf_bits =>
      apply le_trans (Nat.mul_le_mul_right _ hShelf)
      vg hL
    all_goals vg hL

private lemma horizon (hL : 100 ≤ L) (k m : ℕ) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L, n⟩
      ∀ (p B : ℕ), p ≤ pages s → B ≤ binLimit s k →
      ∀ (g : TCGrid), g.w = s.h^5 → g.N = s.tiny 11 → Horizon s m p B g := by
  evas 20 n =>
    intro s p B hp hB g hw hN
    constructor <;> try simp only [hw, hN]
    case packet_fit =>
      apply lt_of_le_of_lt hp; vg hL
    case wide =>
      simp only [Ticket, Port, Node, Nat.card_prod, Nat.card_fin]
      vg hL
    case cells =>
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
      apply le_trans (Nat.mul_le_mul_right _ hB)
      vg hL
    all_goals vg hL

public theorem forecasts : Forecasts := by
  intro k L m _ hL
  evas n =>
    let s : Scale := ⟨L,n⟩
    change Favorable s k m
    intro α _ ha p B hB
    have hparcel : p.count ≤ pages s := by
      apply le_of_mul_le_mul_right _ (show 0 < s.P * s.f by vg hL)
      rw [packet_count]
      apply le_trans (b := (k * 2 * (s.e / s.H) + s.tiny 3 / s.H) * s.H) (by gcongr)
      vg hL
    have hb : B ≤ binLimit s k :=
      (Nat.le_div_iff_mul_le (show 0 < src s * s.Q by vg hL)).mpr hB
    have w : ∀ B, B ≤ binLimit s k →
        ∀ (g : TCGrid), g.w = s.h^5 → g.N = s.tiny 11 → Weather s B g := by evuse weather hL k
    have h : ∀ p B, p ≤ pages s → B ≤ binLimit s k →
        ∀ (g : TCGrid), g.w = s.h^5 → g.N = s.tiny 11 → Horizon s m p B g := by
      evuse horizon hL k m
    let g : TCGrid := ⟨s.tiny 11, s.h^5, by vg hL, by vg hL⟩
    refine ⟨g, w _ hb _ rfl rfl, h _ _ hparcel hb _ rfl rfl, ?_, hparcel.trans ?_, hparcel, ?_⟩
    · simp only [TCGrid.cost, g, limit]
      vg hL
    · vg hL
    · vg hL

end OAI.Geometry.Langlands.EF.Assembly
