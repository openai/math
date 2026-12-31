module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSignal

/-!
# Meaning of a raw signal

Working above the spectral assembly API. The predicate `Means` links raw
and model calculations: compare a valuation certificate by evaluating
a cheaper signal representing the same model element.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

variable [RawLaw] [Assembly.Theorem]
variable [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {t b : ℝ} {Y Z : Raw p Ls} {a : Apt N}

open Assembly Assembly.Model

variable {x y : D.model.A w t}

/-- Raw representative. -/
structure Means (w : World D) (t : ℝ) (Z : Raw p Ls) (x : D.model.A w t) : Prop where
  live : w.Live t Z
  eq : D.model.val w t Z = x

lemma Live.means (h : w.Live t Z) : w.Means t Z (D.model.val w t Z) := ⟨h,rfl⟩

namespace Means
 
lemma data_live (h : w.Means t Z x) : D.rawData.Live w t Z := h.live

lemma extend (h : w.Means t Z x) (hs : w ≤ v) :
    v.Means t Z (D.model.map hs x) :=
  ⟨h.live.extend hs, by rw [← h.eq,Good.map_val hs h.live]⟩

lemma add (h : w.Means t Y x) (k : w.Means t Z y) : w.Means t (Y+Z) (x+y) :=
  ⟨BaseLaw.live_add h.data_live k.data_live, by rw [← h.eq, ← k.eq, Good.val_add h.data_live k.data_live]⟩

lemma mul (h : w.Means t Y x) (k : w.Means t Z y) : w.Means t (Y*Z) (x*y) :=
  ⟨h.data_live.mul k.data_live, by rw [← h.eq, ← k.eq, Good.val_mul h.data_live k.data_live]⟩

lemma unique (h : w.Means t Z x) (k : w.Means t Z y) : x = y := h.eq.symm.trans k.eq

lemma bit {e} (he : w.Holds (0,t) e) (h : w.Live t (Raw.bit κ e)) :
    w.Means t (Raw.bit κ e) (D.model.bit w t e) := ⟨h,Good.val_bit he h⟩

lemma sc (c : Cp p) : w.Means t (Raw.sc D.rank c) (algebraMap _ _ c) :=
  ⟨BaseLaw.live_sc (d := D.rawData), Good.val_sc ..⟩

lemma zero : w.Means t 0 0 := by simpa using sc (w := w) (t := t) 0

lemma one : w.Means t 1 1 := by simpa using sc (w := w) (t := t) 1

lemma neg (h : w.Means t Z x) : w.Means t (-Z) (-x) := by
  have hl : w.Live t (-Z) := h.data_live.neg
  let y := D.model.val w t (-Z)
  have k : w.Means t (-Z) y := hl.means
  have e := k.add h
  rw [neg_add_cancel] at e
  rwa [← eq_neg_of_add_eq_zero_left (e.unique zero)]

lemma sub (h : w.Means t Y x) (k : w.Means t Z y) : w.Means t (Y-Z) (x-y) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma pow (h : w.Means t Z x) (n : ℕ) : w.Means t (Z^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ _ ih => simpa only [pow_succ] using ih.mul h

lemma sum {I : Type*} {Y : I → Raw p Ls} {x : I → D.model.A w t} (s : Finset I)
    (h : ∀ i ∈ s, w.Means t (Y i) (x i)) :
    w.Means t (∑ i ∈ s, Y i) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons i s _ ih => simpa using (h i (by simp)).add (ih fun _ hi => h _ (by simp [hi]))

lemma grade_iff (h : w.Means t Z x) (b) : Grade x b ↔ w.Val t Z b := by
  rw [← h.eq,Good.grade_val h.data_live]
  exact (and_iff_right h.data_live).symm

lemma null_iff (h : w.Means t Z x) : w.Null t Z ↔ x = 0 :=
  ⟨fun hz => eq_zero_of_grade (fun _ => (h.grade_iff _).mpr (hz _)),
    fun hx _ => (h.grade_iff _).mp (by simp [hx])⟩

end Means

lemma Val.mean (h : w.Val t Z b) :
    w.Means t Z (D.model.val w t Z) ∧ Grade (D.model.val w t Z) b :=
  ⟨⟨h.1,rfl⟩,(Good.grade_val h.1 b).mpr h.2⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
