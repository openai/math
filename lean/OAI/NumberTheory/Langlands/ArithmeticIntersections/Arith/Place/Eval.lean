module

public import OAI.NumberTheory.Langlands.Arc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-!
# Evaluated comparisons in an aperture
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open OrderDual _root_.MeasureTheory
open scoped Ac

/-- Helper to infer locality of windows. -/
class Resident {R : Arith} (v : Place R) (X : R.C) : Prop where
  local_obj : v.IsLocal X

variable {R : Arith} {v : Place R} {X Y : R.C}

instance (a b) : v.Resident (v.reduce a b X) := ⟨v.isLocal_reduce ..⟩

namespace Eval

variable (e : v.Eval) {x y z t : (Sb X)ᵒᵈ}

theorem ele_of_le (h : x ≤ y) : e.ele x y := by
  rw [ele, inf_eq_left.mpr h]

theorem ele_refl (x : (Sb X)ᵒᵈ) : e.ele x x := e.ele_of_le le_rfl

theorem eeq_refl (x : (Sb X)ᵒᵈ) : e.eeq x x := ⟨e.ele_refl _, e.ele_refl _⟩

theorem eeq.symm {e : v.Eval} (h : e.eeq x y) : e.eeq y x := ⟨h.2, h.1⟩

variable [v.Resident X]

private lemma here : v.IsLocal X := Resident.local_obj

theorem elength_mono : Monotone (e.elength (X := X)) :=
  fun _ _ h => sub_le_sub_left ((e.subrank here).mono h) _

theorem elength_bot : e.elength (⊥ : (Sb X)ᵒᵈ) = 0 :=
  sub_eq_zero.mpr (e.subrank_top here).symm

theorem elength_top : e.elength (⊤ : (Sb X)ᵒᵈ) = e.len X := by
  change _ - e.subrank here ⊥ = _
  rw [subrank_bot, sub_zero]

theorem elength_nonneg (x : (Sb X)ᵒᵈ) : 0 ≤ e.elength x :=
  e.elength_bot.symm.trans_le (e.elength_mono bot_le)

theorem elength_mod (x y : (Sb X)ᵒᵈ) :
    e.elength (x ⊔ y) + e.elength (x ⊓ y) = e.elength x + e.elength y := by
  have h := (e.subrank here).mod x.ofDual y.ofDual
  simp only [subrank_apply] at h
  rw [elength, elength, elength, elength, ofDual_sup, ofDual_inf]
  linarith only [h]

theorem elength_eq_gap (x : (Sb X)ᵒᵈ) :
    e.elength x = e.gap ⊤ x.ofDual := by
  rw [elength, gap, top_inf_eq]
  exact congrArg (· - _) (e.subrank_top here).symm

theorem elength_sub (x y : (Sb X)ᵒᵈ) :
    e.elength x - e.elength (x ⊓ y) = e.gap y.ofDual x.ofDual := by
  rw [elength, elength, ofDual_inf, e.gap_eq here, sup_comm y.ofDual]
  abel

theorem ele_iff : e.ele x y ↔ e.gap y.ofDual x.ofDual = 0 := by
  rw [ele, ← sub_nonpos, elength_sub]
  exact ⟨fun h => le_antisymm h (e.gap_nonneg here ..), le_of_eq⟩

variable {e}

theorem ele.length (h : e.ele x y) : e.elength x ≤ e.elength y :=
  le_trans h (e.elength_mono inf_le_right)

theorem eeq.length (h : e.eeq x y) : e.elength x = e.elength y :=
  le_antisymm h.1.length h.2.length

omit [v.Resident X] in
theorem ele.reverse (h : e.ele x y) (k : e.elength y ≤ e.elength x) :
    e.ele y x := by
  rw [ele, inf_comm]
  exact k.trans h

omit [v.Resident X] in
theorem ele.antisymm (h : e.ele x y) (k : e.elength y ≤ e.elength x) :
    e.eeq x y :=
  ⟨h, h.reverse k⟩

theorem ele.trans (h : e.ele x y) (k : e.ele y z) : e.ele x z := by
  rw [e.ele_iff] at *
  apply le_antisymm _ (e.gap_nonneg here ..)
  exact (e.gap_triangle here _ y.ofDual _).trans_eq (by rw [k, h, add_zero])

theorem eeq.trans (h : e.eeq x y) (k : e.eeq y z) : e.eeq x z :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

private theorem ele.both (h : e.ele x y) (k : e.ele z t) :
    e.ele (x ⊓ z) (y ⊓ t) ∧ e.ele (x ⊔ z) (y ⊔ t) := by
  have a := (e.subrank here).gap_sup_inf y.ofDual x.ofDual t.ofDual z.ofDual
  simp only [subrank_gap, (e.ele_iff.mp h), (e.ele_iff.mp k), add_zero] at a
  rw [e.ele_iff, e.ele_iff]
  exact (add_eq_zero_iff_of_nonneg (e.gap_nonneg here ..) (e.gap_nonneg here ..)).mp
    (le_antisymm a (add_nonneg (e.gap_nonneg here ..) (e.gap_nonneg here ..)))

theorem ele.inf (h : e.ele x y) (k : e.ele z t) : e.ele (x ⊓ z) (y ⊓ t) := (h.both k).1
theorem ele.sup (h : e.ele x y) (k : e.ele z t) : e.ele (x ⊔ z) (y ⊔ t) := (h.both k).2

theorem eeq.inf (h : e.eeq x y) (k : e.eeq z t) : e.eeq (x ⊓ z) (y ⊓ t) :=
  ⟨h.1.inf k.1, h.2.inf k.2⟩

theorem eeq.sup (h : e.eeq x y) (k : e.eeq z t) : e.eeq (x ⊔ z) (y ⊔ t) :=
  ⟨h.1.sup k.1, h.2.sup k.2⟩

theorem ele.le_inf (h : e.ele x y) (k : e.ele x z) : e.ele x (y ⊓ z) := by
  simpa only [inf_idem] using h.inf k

theorem ele.sup_le (h : e.ele x z) (k : e.ele y z) : e.ele (x ⊔ y) z := by
  simpa only [sup_idem] using h.sup k

variable [v.Resident Y]

theorem ele.pull (h : e.ele x y) (f : Mor Y X) :
    e.ele (toDual (f.pull x.ofDual)) (toDual (f.pull y.ofDual)) :=
  e.ele_iff.mpr (le_antisymm
    ((e.gap_pull here here f _ _).trans_eq (e.ele_iff.mp h)) (e.gap_nonneg here ..))

theorem eeq.pull (h : e.eeq x y) (f : Mor Y X) :
    e.eeq (toDual (f.pull x.ofDual)) (toDual (f.pull y.ofDual)) :=
  ⟨h.1.pull f, h.2.pull f⟩

theorem elength_pull_le (e : v.Eval) (f : Mor Y X) (x : (Sb X)ᵒᵈ) :
    e.elength (toDual (f.pull x.ofDual)) ≤ e.elength x := by
  rw [elength_eq_gap, elength_eq_gap, ← f.pull_top]
  exact e.gap_pull here here ..

end Eval

theorem integrable_elength (v : Place R) (x : (Sb X)ᵒᵈ) :
    Integrable (fun e : v.Eval => e.elength x) v.law :=
  (v.integrable_len _).sub (v.integrable_len _)

open Ranked

variable (v) [v.Resident X] [IsTorsion X]

theorem integral_elength (x : (Sb X)ᵒᵈ) :
    (∫ e : v.Eval, e.elength x ∂v.law) = Ranked.rk x / v.weight := by
  unfold Eval.elength
  have h : v.IsLocal X := Resident.local_obj
  rw [integral_sub (v.integrable_len _) (v.integrable_len _), v.integral_len h,
    v.integral_len (h.of_monic x.ofDual.incl_monic)]
  conv_rhs => rw [← toDual_ofDual x, rk_toDual, Ranked.dualOffset_eq,
    rk_sb_bot, zero_add, rk_sb_top, sub_div]
  rfl

theorem rk_le_of_elength {x y : (Sb X)ᵒᵈ} (h : ∀ e : v.Eval, e.elength x ≤ e.elength y) :
    Ranked.rk x ≤ Ranked.rk y := by
  have k := integral_mono (v.integrable_elength x) (v.integrable_elength y) h
  rw [integral_elength, integral_elength, div_le_div_iff_of_pos_right v.weight_pos] at k
  exact k

theorem le_of_ele {x y : (Sb X)ᵒᵈ} (h : ∀ e : v.Eval, e.ele x y) : x ≤ y :=
  inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left (v.rk_le_of_elength h))

theorem eq_of_eeq {x y : (Sb X)ᵒᵈ} (h : ∀ e : v.Eval, e.eeq x y) : x = y :=
  le_antisymm (v.le_of_ele fun e => (h e).1) (v.le_of_ele fun e => (h e).2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
