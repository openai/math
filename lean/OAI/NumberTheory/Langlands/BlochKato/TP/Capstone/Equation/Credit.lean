module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Warranty
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Stake
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet

/-! Finite yard layout. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation

open Gait Studio

namespace Credit

open Wing Echo Finsupp
open scoped High

section Geometry

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {d : Desk K} (h : d.Valid)
variable {x y k : ℕ} {s : ℝ} {l : Label K}

private def bill (d : Desk K) (k : ℕ) (s : ℝ) : Pole K :=
  banner d.S (days k + s)

private lemma days_pos (k : ℕ) : 0 < days k := by unfold days dy; positivity

private lemma run0 : 0 ≤ d.run k := (d.nice_run k).1

private lemma out0 : 0 ≤ d.outlay (d.run k) := d.outlay_nonneg run0

private lemma disjoint_run : d.run k ⊓ d.outlay (d.run k) = 0 :=
  (inf_comm ..).trans (d.outlay_inf run0 (d.nice_run k))

include h in
private lemma S_one : 1 ≤ (d.S.card : ℝ) := by
  classical
  have H : d.S.Nonempty := h.openWindow.mono (Finset.erase_subset ..)
  exact_mod_cast Finset.card_pos.mpr H

include h in
theorem page_pos : 0 < boxWidth d.b (d.page x k) y := by
  unfold boxWidth Desk.page
  obtain rfl | hne := eq_or_ne x y
  · rw [d.pad_width, d.run_width]
    exact mul_pos (lt_of_lt_of_le zero_lt_one (S_one h)) (days_pos _)
  · simpa [Desk.pad, Desk.zero, hne, Desk.width] using h.warm y

private lemma port0 : 0 ≤ port d x k := single_nonneg.mpr out0

private lemma port_a : port d x k ≤ lag d x y l k := by
  unfold lag
  dsimp only
  exact (le_add_of_nonneg_right port0).trans
    (le_add_of_nonneg_right (add_nonneg port0 port0))

private lemma port_b : port d y (l.next k) ≤ lag d x y l k := by
  unfold lag
  dsimp only
  exact (le_add_of_nonneg_right port0).trans
    (le_add_of_nonneg_left (add_nonneg port0 port0))

include h in
private lemma zero_le : d.zero x ≤ d.v := sub_le_self _ (single_nonneg.mpr (h.header_nonneg x))

private lemma fits_g : bank d x y k s ≤ yard d x y l k s :=
  le_add_of_nonneg_right (port0.trans port_a)

variable (hs : 0 ≤ s)
include hs

private lemma sticker_le : Pole.pin K (sticker d.S (dy k)) ≤ bill d k s :=
  Desk.banner_mono d.S (le_add_of_nonneg_right hs)

private lemma bill0 : 0 ≤ bill d k s :=
  Desk.banner_nonneg _ (add_nonneg (days_pos _).le hs)

private lemma bank_x : d.v + single x (bill d k s) ≤ bank d x y k s :=
  le_add_of_nonneg_right (single_nonneg.mpr (bill0 hs))

private lemma bank_y : d.v + single y (bill d k s) ≤ bank d x y k s :=
  add_le_add_left (le_add_of_nonneg_right (single_nonneg.mpr (bill0 hs))) _

private lemma bank_base : d.v ≤ bank d x y k s :=
  (le_add_of_nonneg_right (single_nonneg.mpr (bill0 hs))).trans (bank_x hs)

include h
private lemma wide : s ≤ Pole.width (bill d k s) := by
  rw [bill, Desk.banner_width]
  exact (le_add_of_nonneg_left (days_pos _).le).trans
    (le_mul_of_one_le_left (add_nonneg (days_pos _).le hs) (S_one h))

private lemma disjoint_total :
    let A := d.outlay (d.run k)
    (A + A) ⊓ (d.header x + bill d k s) = 0 := by
  dsimp only
  have add : d.outlay (d.run k + d.run k) = d.outlay (d.run k) + d.outlay (d.run k) := by
    simp [Desk.outlay, add_smul]
  rw [← add]
  refine d.outlay_inf (add_nonneg run0 run0) ⟨add_nonneg (h.header_nonneg x)
    (bill0 hs), d.width x + (days k + s), ?_⟩
  rw [Desk.banner_add]
  have header : d.header x ≤ banner d.S (d.width x) :=
    sub_nonneg.mp (h.nice_tub (x := x) le_rfl).1
  exact add_le_add header le_rfl

private lemma fits_a : d.page x k ≤ yard d x y l k s :=
  add_le_add ((zero_le h).trans (bank_base hs)) port_a

private lemma fits_w : wharf d x y l k ≤ yard d x y l k s :=
  add_le_add_left ((sub_le_self _ (single_nonneg.mpr run0)).trans
    ((zero_le h).trans (bank_base hs))) _

private lemma fits_fee : d.page y (l.next k) + single x (Pole.pin K (sticker d.S (dy k)))
    ≤ yard d x y l k s := by
  unfold Desk.page Desk.pad
  rw [add_right_comm]
  exact add_le_add ((add_le_add (zero_le h) (single_le_single.mpr (sticker_le hs))).trans
    (bank_x hs)) port_b

private lemma room {i} {v : ℕ →₀ Pole K} (hi : d.v + single i (bill d k s) ≤ v) :
    s < d.b i + Pole.width (v i) :=
  calc
    s < d.width i + Pole.width (bill d k s) :=
      (wide h hs).trans_lt (lt_add_of_pos_left _ (h.warm i))
    _ = d.b i + Pole.width ((d.v + single i (bill d k s)) i) := by
      rw [Desk.width, Finsupp.add_apply, single_eq_same, map_add, add_assoc]
    _ ≤ _ := add_le_add_right (Pole.width_mono (hi i)) _

theorem bank_room_x : s < d.b x + Pole.width (bank d x y k s x) :=
  room h hs (bank_x hs)

theorem bank_room_y : s < d.b y + Pole.width (bank d x y k s y) :=
  room h hs (bank_y hs)

end Geometry

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {d : Desk K} (h : d.Valid)
variable {x y k : ℕ} {s : ℝ} {l : Label K}
variable (hs : 0 ≤ s)
include h hs

variable {D : Cadre K} (hb : d.b = D.b) (hne : x ≠ y)
include hb hne

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma stake (U : Coef) (hU : (D.rect U).Rect) :
    D.X U (d.page x k) ⊓
      (D.X U (bank d x y k s) ⊔ D.X U (wharf d x y l k)) = ⊥ := by
  apply stake_stamp hU x (z := d.zero x x) _ _ _ _ (d.outlay_width _) out0
    run0 disjoint_run (disjoint_total (x := x) (k := k) h hs)
  · simp [Desk.page, Desk.pad]
  · simp [bank, bill, days, Desk.zero, hne, ← add_assoc]
  · simp [wharf, lag, port, hne]
  · simpa [hb] using! (d.zero_width x)

omit hs

theorem layout {J : Type} (hR : ∀ U, (D.rect U).Rect)
    (r : Radar K J) (hS : d.S = r.S) (l : Label K) (k : ℕ) :
    let s := r.span (dy k) l.e
    YardLayout D r x y (dy k) l.e
      (d.page x k) (d.page y (l.next k))
      (bank d x y k s) (wharf d x y l k) (yard d x y l k s) := by
  intro s
  have hs : 0 ≤ s := abs_nonneg _
  exact {
    fits_a := fits_a h hs
    fits_fee := by rw [← hS]; exact fits_fee h hs
    fits_g := fits_g
    fits_w := fits_w h hs
    room_x := by rw [← hb]; exact room h hs ((bank_x hs).trans fits_g)
    room_y := by rw [← hb]; exact room h hs ((bank_y hs).trans fits_g)
    stake U := stake h hs hb hne U (hR U) }

end Credit
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation
