module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.StackBook

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo

/-!
# Physical and ordinary belts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements.Entropy Filter Real

/-- None for the physical drawer. -/
abbrev Drawer (J : ℕ) := Option (Fin J)

namespace Drawer

variable {J : ℕ}

def width : Drawer J → ℝ
  | none => max (J:ℝ) 1
  | some i => alpha J i

lemma width_some (i : Fin J) : width (some i) = alpha J i := rfl
lemma positive (d : Drawer J) : 0 < width d := by
  cases d with
  | none => exact lt_max_of_lt_right one_pos
  | some _ => exact Real.exp_pos _

/-- At base temperature `t`, set to `t * red d` in drawer `d`. -/
def red (d : Drawer J) : ℝ := max (J:ℝ) 1 / width d

lemma red_pos (d : Drawer J) : 0 < red d := div_pos (lt_max_of_lt_right one_pos) (positive d)
@[simp] lemma red_none : red (J := J) none = 1 := div_self (positive (J := J) none).ne'
lemma red_eq (h : 0 < J) (d : Drawer J) : red d = J / width d := by
  rw [red,max_eq_left]; exact_mod_cast (show 1 ≤ J from h)

/-- Physical belt from any spool. -/
@[instance_reducible] def phys (J : ℕ) (P : Spool) : Belt (Drawer J) where
  spool
    | none => P
    | some _ => .empty

@[no_expose] def spool (w : ℝ) : Spool where
  c.index s := Fin (repetitions (max w 0) s)
  c.finite _ := inferInstance
  rate := max w 0
  tends := by
    change Tendsto (fun s => (Nat.card (Fin (stockN _ s)) : ℝ) / _) _ _
    simp only [Nat.card_fin]
    exact StackBook.rate _ (le_max_right ..)

lemma spool_rate {w : ℝ} (h : 0 ≤ w) : (spool w).rate = w := max_eq_left h

@[no_expose] def spoolIndex {w : ℝ} (h : 0 ≤ w) (s : ℕ) :
    (spool w).index s ≃ Fin (repetitions w s) := finCongr (by rw [max_eq_left h])

/-- Ordinary belt, rate after red shift `w`. -/
@[instance_reducible] def ordinary (J : ℕ) (w : ℝ) : Belt (Drawer J) where
  spool
    | none => .empty
    | some i => spool ((w / J^2) * width (some i) ^ 2 / J)

lemma ordinary_rate {w : ℝ} (h : 0 ≤ w) (i : Fin J) :
    ((ordinary J w).spool (some i)).rate = (w / J^2) * width (some i) ^ 2 / J :=
  spool_rate (by positivity)

def Calibrated (B : Belt (Drawer J)) (w : ℝ) : Prop :=
  ∑ᶠ d, (B.spool d).rate * red d ^ 2 = w

lemma phys_sum (P : Spool) (f : Drawer J → ℝ) :
    ∑ᶠ d, ((phys J P).spool d).rate * f d = P.rate * f none := by
  simp [finsum_eq_sum_of_fintype,Fintype.sum_option,phys,Spool.empty]

lemma calibrated_phys (P : Spool) : Calibrated (phys J P) P.rate := by
  unfold Calibrated
  rw [phys_sum, red_none, one_pow, mul_one]

lemma calibrated_ord {w : ℝ} (h : 0 ≤ w) (hJ : 0 < J) :
    Calibrated (ordinary J w) w := by
  have hn : ((ordinary J w).spool none).rate = 0 := rfl
  have hp : (0:ℝ) < J := by positivity
  unfold Calibrated
  rw [finsum_eq_sum_of_fintype, Fintype.sum_option, hn, zero_mul, zero_add]
  convert (show ∑ _i : Fin J, w / J = w by simp [mul_div_cancel₀ _ hp.ne']) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ordinary_rate h, red_eq hJ]
  field_simp [(positive (some i)).ne']

lemma Calibrated.red_sum {B : Belt (Drawer J)} {w} (h : Calibrated B w) (a : ℝ) :
    ∑ᶠ d, (B.spool d).rate * (red d ^ 2 * a) = w * a := by
  unfold Calibrated at h
  simp only [← mul_assoc, finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← h]

def inertia (S : Shelf (Drawer J)) : ℝ := ∑ᶠ d, S.dec.size d * red d ^ 2

lemma Calibrated.inertia {B : Belt (Drawer J)} {w} (h : Calibrated B w)
    (A : Lab finiteKit) :
    inertia (B.register A) = w * Real.log (Nat.card A) := by
  unfold Drawer.inertia
  convert h.red_sum (Real.log (Nat.card A)) using 1
  simp only [B.size]
  apply finsum_congr
  intro d
  ring


def reds (t : ℝ) (d : Drawer J) := t * red d

lemma reds_nonneg {t} (h : 0 ≤ t) : 0 ≤ reds (J := J) t :=
  fun d => mul_nonneg h (red_pos d).le

end Drawer

namespace Epoch

open Drawer

variable {p : ℕ} [Fact p.Prime] {N : Type} (r : Epoch p N) {J : ℕ}

def base (t : ℝ) (S : Shelf (Drawer J)) : r.Clip S.flat :=
  r.oven S (reds t)

lemma base_curve (S : Shelf (Drawer J)) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    r.Curve norming (r.base t S) (r.base u S) (inertia S * (t-u)^2) := by
  unfold base
  convert r.oven_curve S (reds_nonneg ht) (reds_nonneg hu) using 1
  simp only [inertia, finsum_eq_sum_of_fintype, Finset.sum_mul, reds]
  apply Finset.sum_congr rfl
  intros; ring

lemma phys_base (P : Spool) (A : Lab finiteKit) (t : ℝ) :
    belt (phys J P) A (fun _ => r.heat t) =
      r.base t ((phys J P).register A) := by
  rw [base, ← belt_heat]
  funext s
  rw [belt_eq,belt_eq]
  apply iSup_congr
  rintro (_|i)
  · rw [reds, red_none,mul_one]
  · exact iSup_congr fun j => j.elim

end Epoch

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
