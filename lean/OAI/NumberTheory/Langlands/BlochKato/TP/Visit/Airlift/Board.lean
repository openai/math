module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Seat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit

/-!
# Passenger splits

Sun prefix (`sun_split`); unit spectator prefix (`seat_split`);
tail (`tail_split`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio

variable {d : Desk K} {b : ℕ → ℝ} {x y : ℕ} {l h : ℝ}

lemma trim_width : Pole.width (trim d h) = h := by simp [trim]
lemma crown_width : Pole.width (crown K h) = h := by simp [crown]

lemma trim_inf (hd : d.Valid) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    trim d l ⊓ crown K h = 0 := by
  classical
  have ne : firstPlace d.S ≠ .infinite default := by
    rw [firstPlace, dite_eq_left hd.openWindow]
    exact (Finset.mem_erase.mp hd.openWindow.choose_spec).1
  rw [trim, crown, ← Pole.pin_inf]
  convert (Pole.pin K).map_zero using 2
  ext z
  simp [Pin.H, Pin.base_apply]
  split_ifs with e f
  · exact (ne (e.symm.trans f)).elim
  · exact min_eq_right hl
  · exact min_eq_left hh
  · exact min_self _

lemma sun_width (eb : d.b = b) : boxWidth b (d.sun x h) x = h := by
  subst b
  simp [boxWidth, Desk.sun, Desk.zero, Desk.header, Desk.width]

lemma sun_off (eb : d.b = b) (ne : x ≠ y) :
    boxWidth b (d.sun x h) y = d.width y := by
  subst b; simp [boxWidth, Desk.sun, Desk.zero, Desk.width, ne]

lemma sun_high (eb : d.b = b) (hd : d.Valid) (hh : 0 ≤ h) :
    BoxHigh b (d.sun x h) := by
  intro i
  by_cases e : x = i
  · rw [e, sun_width eb]; exact hh
  rw [sun_off eb e]; exact (hd.warm i).le

lemma sun_split (eb : d.b = b) (hd : d.Valid) (hh : 0 ≤ h) (hl : h ≤ l) :
    BoxSplit b x (trim d (l-h)) (crown K h)
      (d.sun x l) (d.sun x h) (spur (d.sun x l) x h) where
  high := sun_high eb hd hh
  v_eq := by simp [Desk.sun, trim, sub_smul, add_assoc]
  w_eq := rfl
  inf := trim_inf hd (sub_nonneg.mpr hl) hh
  width := by rw [crown_width, sun_width eb]

/-- Prefix after spectator trimming. -/
private lemma trim_split (hd : d.Valid) {v} (hv : BoxHigh b v)
    {t : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (eq : boxWidth b v x = t + h) :
    BoxSplit b x (trim d t) (crown K h)
      v (v - Finsupp.single x (trim d t)) (spur v x h) := by
  have e : boxWidth b (v - Finsupp.single x (trim d t)) x = h := by
    unfold boxWidth at *
    simp [trim_width, ←add_sub_assoc, eq]
  refine ⟨?_, (sub_add_cancel ..).symm, rfl, trim_inf hd ht hh, by rw [crown_width, e]⟩
  intro i
  by_cases a : x = i
  · rwa [←a, e]
  simpa [boxWidth, a] using hv i

lemma seat_split (eb : d.b = b) (hd : d.Valid) (ne : x ≠ y) (hh : 0 ≤ h)
    (hw : 1 ≤ d.width y) :
    BoxSplit b y (trim d (d.width y - 1)) (crown K 1)
      (d.sun x h) (seat d x y h) (spur (d.sun x h) y 1) :=
  trim_split hd (sun_high eb hd hh) (sub_nonneg.mpr hw) zero_le_one
    (by rw [sun_off eb ne, sub_add_cancel])

lemma tail_split (eb : d.b = b) (hd : d.Valid) (ne : x ≠ y) (hh : 0 ≤ h)
    (hw : 1 ≤ d.width y) {μ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 1) :
    BoxSplit b y (crown K μ) (trim d (1-μ))
      (seat d x y h) (spur (seat d x y h) y μ)
      (seat d x y h - Finsupp.single y (trim d (1-μ))) := by
  have s := seat_split eb hd ne hh hw
  exact (trim_split hd s.high (sub_nonneg.mpr m1) m0
    (by rw [←s.width, crown_width, sub_add_cancel])).symm

lemma seat_eq (hw : d.width y = 1) : seat d x y h = d.sun x h := by
  simp [seat, trim, hw]

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
