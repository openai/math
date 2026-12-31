module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Etch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
public import OAI.NumberTheory.Langlands.Digit.RowAPI

/-!
# Etching the sharp band lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real Set Digit Measurements MeasureTheory Filter
open scoped Topology

structure Sweep (p : ℕ) where
  a : ℝ
  b : ℝ
  h : ℝ
  pos : 0 < a
  lt : a < b
  fits : b ≤ p * a
  nonneg : 0 ≤ h

namespace Sweep

variable {p : ℕ} (w : Sweep p)

def lo := -log w.b
def hi := -log w.a

def sharp (u : ℝ) :=
  if u ∈ Ioc w.lo w.hi then w.h * exp (-u) else 0

def shape (s : ℕ) (u : ℝ) :=
  w.h * tent (rise s) w.a w.b (exp (-u))

lemma b_pos : 0 < w.b := w.pos.trans w.lt

lemma sharp_nonneg (u) : 0 ≤ w.sharp u := by
  unfold sharp; split
  · exact mul_nonneg w.nonneg (exp_pos _).le
  · exact le_rfl

lemma shape_nonneg (s u) : 0 ≤ w.shape s u :=
  mul_nonneg w.nonneg (tent_nonneg ..)

lemma sharp_le (u) : w.sharp u ≤ w.h * exp (-u) := by
  unfold sharp; split
  · exact le_rfl
  · exact mul_nonneg w.nonneg (exp_pos _).le

lemma inside (u) : exp (-u) ∈ Ioo w.a w.b ↔ u ∈ Ioo w.lo w.hi := by
  rw [mem_Ioo, mem_Ioo, ← log_lt_iff_lt_exp w.pos, ← lt_log_iff_exp_lt w.b_pos]
  unfold lo hi; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

lemma shape_le (s u) : w.shape s u ≤ w.sharp u := by
  rw [sharp]
  split
  · exact mul_le_mul_of_nonneg_left (tent_le _ _ _ (exp_pos _).le) w.nonneg
  next h =>
    rw [shape,tent_of_out _ (fun hu => h (Ioo_subset_Ioc_self ((w.inside u).1 hu))),
      mul_zero]

lemma bound (u) : w.sharp u ≤ w.b*w.h := by
  rw [sharp]
  split
  next h =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((lt_log_iff_exp_lt w.b_pos).mp (by have hy := h.1; unfold lo at hy; linarith)).le w.nonneg
  · exact mul_nonneg w.b_pos.le w.nonneg

lemma focused : ∀ᵐ u : ℝ, ∀ᶠ s in atTop, w.shape s u = w.sharp u := by
  filter_upwards [show ∀ᵐ u : ℝ, u ≠ w.hi from by simp [ae_iff]] with u hu
  by_cases h : u ∈ Ioc w.lo w.hi
  · have hz := (w.inside u).2 ⟨h.1,h.2.lt_of_ne hu⟩
    filter_upwards [tent_full hz (exp_pos _).le] with s hs
    rw [sharp, ite_eq_left h,shape,hs]
  · have hz : w.sharp u = 0 := ite_eq_right h
    exact Eventually.of_forall fun s => (w.shape_le s u).antisymm (hz.le.trans (w.shape_nonneg s u))

lemma meas : Measurable w.sharp :=
  Measurable.ite measurableSet_Ioc
    (measurable_const.mul measurable_id'.neg.exp) measurable_const

lemma cont (s) : Continuous (w.shape s) := by unfold shape; fun_prop

variable [Fact p.Prime]

lemma upper : w.hi ≤ w.lo + logP p := by
  have h := Real.log_le_log w.b_pos w.fits
  rw [← exp_logP p, Real.log_mul (exp_pos _).ne' w.pos.ne', log_exp] at h
  unfold lo hi; linarith

variable {D : Type} [AddCommGroup D]

def focus (r : Row p D) (d : ℝ → ℝ) : Row p D := { r with depth := d }

def line (rs : List (Row p D)) (d : ℝ → ℝ) := rs.map fun r => focus r d

def field (rs : List (Row p D)) (d : ℝ → ℝ) : DShell p D :=
  rows (line rs d)

def target (rs : List (Row p D)) : DShell p D :=
  periodize w.lo (field rs w.sharp)

def take (m : ℝ) (rs : List (Row p D)) (s : ℕ) : DigitPacket p D :=
  ⟨w.lo, m, line rs (w.shape s)⟩

variable (rs : List (Row p D))

lemma field_eq (d : ℝ → ℝ) (u) :
    field rs d u = std p _ ⊓ ⨅ r ∈ rs, (focus r d).lat u := by
  simp only [field, rows, Pi.inf_apply, iInf_apply]
  congr 1
  apply le_antisymm
  · exact le_iInf₂ fun r hr => iInf₂_le _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · refine le_iInf₂ fun r' h => ?_
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact iInf₂_le r hr

lemma field_congr {d d' : ℝ → ℝ} {u} (h : d u = d' u) :
    field rs d u = field rs d' u := by
  simp only [field_eq, focus, Digit.Row.lat,h]
  rfl

lemma lined {d : ℝ → ℝ} {r : Row p D} (h : r ∈ line rs d) : r.depth = d := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

lemma depth {m s r} (h : r ∈ (w.take m rs s).rows) :
    (w.take m rs s).depth r = peak (rise s) w.a w.b m w.h := by
  have hr : r.depth = w.shape s := lined rs h
  funext q
  rw [DigitPacket.depth, hr, peak]
  split_ifs with hq
  · rw [shape, neg_neg, exp_log hq]; rfl
  · rw [tent_of_nonpos _ _ _ (not_lt.mp hq), mul_zero]; rfl

lemma valid {m} (hm : 0 ≤ m) (s) : (w.take m rs s).Valid where
  base_nonneg := hm
  nonneg r h u := by rw [lined rs h]; exact w.shape_nonneg s u
  bounded r h := by
    rw [lined rs h]
    exact ⟨_, fun u => (w.shape_le s u).trans (w.bound u)⟩
  support r h u hu := by
    rw [lined rs h]
    have hz : w.sharp u = 0 := ite_eq_right fun h => hu (Ioc_subset_Ioc_right w.upper h)
    exact ((w.shape_le s u).trans hz.le).antisymm (w.shape_nonneg s u)
  isDepth r h := by rw [w.depth rs h]; exact isDepth_peak _ _ _ _ _

end Sweep

lemma peak_le {m h : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h)
    {s : Rise} {L r : ℝ} (hL : 1 ≤ L) (hs : s.val ≤ L)
    (hr : m + h*L ≤ r) (a b : ℝ) (q q') :
    peak s a b m h q ≤ peak s a b m h q' + r * |q.re-q'.re| := by
  have ht := le_of_abs_le (tent_lip_of s a b q.re q'.re hL hs)
  have hp : q.re⁺ - q'.re⁺ ≤ |q.re-q'.re| := by
    rw [sub_le_iff_le_add]
    exact max_le (sub_le_iff_le_add.mp
      ((sub_le_sub_left (le_max_left _ _) _).trans (le_abs_self (q.re-q'.re))))
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  rw [peak,peak]
  linarith only [mul_le_mul_of_nonneg_left ht hh, mul_le_mul_of_nonneg_left hp hm,
    mul_le_mul_of_nonneg_right hr (abs_nonneg (q.re-q'.re))]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
