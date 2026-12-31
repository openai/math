module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Depth
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# A colength stamp
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open ArithmeticGeometry.Langlands

open Classical Reading
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {I : Type} [Finite I]
local notation "R" => AinfC p

def column (p : ℕ) [Fact p.Prime] (k : ℕ) (i : I) : Reading p I :=
  digit k (Pi.single i 1)

lemma valid_column (k) (i : I) : (column p k i).Valid :=
  valid_digit ..

/-- A rebate on buying columns to a common depth. The stamp `read`
gets a credit of `n` per unit depth in the copying bound, by contact
at shallow depth. `r` is the remaining digit rate. -/
structure Stamp (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] where
  m : ℕ
  read : Reading p I
  valid : read.Valid
  n : ℕ
  r : ℕ
  split : r + n = Nat.card I * m
  size (d : ℝ) : boxOut p ⊤ (read.ball d) = n * ENNReal.ofReal d
  contact (d : ℝ) : d ≤ Real.log p →
    balls (column p m) (fun _ => d) ≤ read.ball d

lemma mem_column {k} {i : I} {z : I → R} {d} :
    z ∈ (column p k i).ball d ↔ z i ∈ slice p ((p : R)^k) d := by
  let _ := Fintype.ofFinite I
  simp [column,mem_digit,combine_apply,finsum_eq_sum_of_fintype,Pi.single_apply]

namespace Stamp

variable (A : Stamp p I)

def grid (d : ℝ) := balls (column p A.m : I → _) (fun _ => d)

lemma grid_size (d) :
    boxOut p ⊤ (A.grid d) ≤ (A.r + (A.n : ℝ≥0∞)) * ENNReal.ofReal d := by
  let _ := Fintype.ofFinite I
  have e : (⨅ i : I, (column p A.m i).ball 0) = ⊤ := by
    simp [(valid_column _ _).ball_top le_rfl]
  rw [← e]
  refine (boxOut_iInf_le ..).trans ?_
  rw [finsum_eq_sum_of_fintype,← Nat.cast_add,A.split,Nat.cast_mul,mul_assoc,
    Nat.card_eq_fintype_card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [column,digit] using (valid_column (p:=p) A.m i).bound 0 d

lemma rebate {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hs : a ≤ Real.log p ∨ b = 0) :
    boxOut p (A.read.ball b) (A.grid a) ≤
      A.r * ENNReal.ofReal a + A.n * ENNReal.ofReal (a-b) := by
  have h : A.grid a ≤ A.read.ball b := by
    rcases hs with h|rfl
    · exact (A.contact a h).trans (A.valid.anti ha)
    rw [A.valid.ball_top le_rfl]; exact le_top
  have g := A.grid_size a
  rw [← boxOut_add le_top h, A.size,add_mul] at g
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top :
      (A.n : ℝ≥0∞) * ENNReal.ofReal b ≠ ∞)).mp
  rw [add_assoc, ← mul_add, ← ENNReal.ofReal_add (sub_nonneg.mpr ha) hb,sub_add_cancel,add_comm]
  exact g

/-- Nonnegative baseline x and stamp credit y, truncated at actual purchase d. -/
lemma rebate_base (C : Capacity p (I → R)) {x y d : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ y) (hd : y ≤ d)
    (hc : C.Baseline x) (hr : ENNReal.ofReal y ≤ C.depth A.read)
    (hs : d - x ≤ Real.log p ∨ y = x) :
    C (A.grid d) ≤ A.r * ENNReal.ofReal (d-x) + A.n * ENNReal.ofReal (d-y) := by
  have h := C.baseline hx hc (fun _ : Unit => A.valid) (valid_column A.m)
    (fun _ => y-x) (fun _ => d-x) (by simpa)
  simp only [sub_add_cancel,balls,iInf_const] at h
  have k := A.rebate (sub_nonneg.mpr hy) (sub_le_sub_right hd x)
    (hs.imp_right fun h => sub_eq_zero.mpr h)
  rw [sub_sub_sub_cancel_right] at k
  exact h.trans k

def clip (d : ℝ) (a : ℝ≥0∞) : ℝ := (min (ENNReal.ofReal d) a).toReal

lemma clip_eq (d a) : ENNReal.ofReal (clip d a) = min (ENNReal.ofReal d) a :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left ..))

lemma clip_nonneg (d a) : 0 ≤ clip d a := ENNReal.toReal_nonneg

lemma clip_sub (d a) : ENNReal.ofReal (d - clip d a) = ENNReal.ofReal d - a := by
  rw [ENNReal.ofReal_sub _ (clip_nonneg ..),clip_eq]
  rcases le_total (ENNReal.ofReal d) a with h|h
  · rw [min_eq_left h,tsub_self,tsub_eq_zero_of_le h]
  rw [min_eq_right h]

lemma grid_cost (C : Capacity p (I → R)) (d : ℝ) {g j : ℝ≥0∞}
    (hg : ∀ k i, g ≤ C.depth (column p k i)) (hj : j ≤ C.depth A.read) (h : g ≤ j)
    (hs : ENNReal.ofReal d - g ≤ ENNReal.ofReal (Real.log p) ∨ j = g) :
    C (A.grid d) ≤
      A.r * (ENNReal.ofReal d - g) + A.n * (ENNReal.ofReal d - j) := by
  rcases le_total d 0 with hd|hd
  · simp [grid,balls,(valid_column _ _).ball_top hd]
  rw [← clip_sub, ← clip_sub]
  apply A.rebate_base C (clip_nonneg ..)
  · rw [← ENNReal.ofReal_le_ofReal_iff (clip_nonneg ..), clip_eq, clip_eq]; gcongr
  · rw [← ENNReal.ofReal_le_ofReal_iff hd, clip_eq]
    exact min_le_left ..
  · intro k i
    rw [clip_eq]
    exact (min_le_right ..).trans (hg k i)
  · rw [clip_eq]; exact (min_le_right ..).trans hj
  · rw [← ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by
      exact_mod_cast (Fact.out : p.Prime).one_lt.le)), clip_sub]
    exact hs.imp_right (congrArg _)

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
