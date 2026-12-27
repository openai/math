module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Elementary arithmetic of costs in natural logarithmic units.
A scoped instance for addition continuity on `WithBot ℝ` is active
when `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat` is open. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open scoped NNReal

open Filter Topology

attribute [local simp ←] WithBot.coe_mul WithBot.coe_add

/-- Scaling (preserves bottom). -/
def wbScale (r : ℝ) : WithBot ℝ → WithBot ℝ := WithBot.map (r * ·)

@[simp] theorem wbScale_bot (r) : wbScale r ⊥ = ⊥ := rfl

@[simp] theorem wbScale_coe (r x : ℝ) : wbScale r x = (↑(r*x)) := rfl

@[simp] theorem wbScale_zero (r) : wbScale r 0 = 0 :=
  (wbScale_coe r 0).trans (by simp)

@[simp] theorem wbScale_eq_bot (r x) : wbScale r x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp

theorem wbScale_add (r x y) : wbScale r (x+y) = wbScale r x + wbScale r y := by
  induction x <;> induction y <;> simp [mul_add]

theorem wbScale_mul (r s x) : wbScale (r*s) x = wbScale r (wbScale s x) := by
  induction x <;> simp [mul_assoc]

@[simp] theorem wbScale_one (x) : wbScale 1 x = x := by induction x <;> simp

theorem wbScale_mono {r} (hr : 0 ≤ r) : Monotone (wbScale r) := by
  intro x y
  induction x <;> induction y <;> simp
  exact fun h => mul_le_mul_of_nonneg_left h hr

theorem wbScale_le {r} (hr : 0 < r) (x y) : wbScale r x ≤ wbScale r y ↔ x ≤ y := by
  induction x <;> induction y <;> simp [hr]

def wbScaleIso (r : ℝ) (hr : 0 < r) : WithBot ℝ ≃o WithBot ℝ where
  toFun := wbScale r
  invFun := wbScale r⁻¹
  left_inv x := by simp [← wbScale_mul, hr.ne']
  right_inv x := by simp [← wbScale_mul, hr.ne']
  map_rel_iff' := wbScale_le hr ..

theorem continuous_wbScale {r} (hr : 0 < r) : Continuous (wbScale r) :=
  (wbScaleIso r hr).continuous

/-- Natural exponential -/
def wbExp : WithBot ℝ ≃o ℝ≥0 where
  toFun x := x.recBotCoe 0 (fun a => ⟨Real.exp a, (Real.exp_pos a).le⟩)
  invFun y := if y = 0 then ⊥ else (Real.log y : WithBot ℝ)
  left_inv x := by
    induction x with
    | bot => simp
    | coe x =>
      simp
      split
      · rename_i h; exact ((Real.exp_pos x).ne' (congrArg NNReal.toReal h)).elim
      · exact congrArg _ (Real.log_exp x)
  right_inv y := by
    by_cases hy : y = 0
    · subst y; simp
    · simp [hy, Real.exp_log (show 0 < (y:ℝ) by positivity)]
      rfl
  map_rel_iff' := by
    intro x y
    induction x <;> induction y <;> simp
    · exact fun h => (Real.exp_pos _).ne' (congrArg NNReal.toReal h)
    · exact Real.exp_le_exp

@[simp] theorem wbExp_bot : wbExp ⊥ = 0 := rfl

@[simp] theorem wbExp_coe (x : ℝ) : (wbExp x : ℝ) = Real.exp x := rfl

@[simp] theorem wbExp_zero : wbExp 0 = 1 := NNReal.eq Real.exp_zero

@[simp] theorem wbExp_add (x y) : wbExp (x+y) = wbExp x * wbExp y := by
  induction x <;> induction y <;> simp
  exact NNReal.eq (Real.exp_add ..)

@[simp] theorem wbExp_eq_zero (x) : wbExp x = 0 ↔ x = ⊥ := by rw [← wbExp_bot, wbExp.injective.eq_iff]

theorem wbExp_log {y : ℝ} (hy : 0 < y) :
    (wbExp (Real.log y) : ℝ) = y := Real.exp_log hy

scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => wbExp.symm (wbExp p.1 * wbExp p.2)) :=
      wbExp.symm.continuous.comp ((wbExp.continuous.comp continuous_fst).mul
        (wbExp.continuous.comp continuous_snd))
    simpa only [← wbExp_add,OrderIso.symm_apply_apply] using h

/-- Log-sum-exp at width `w`. Uses max if `w ≤ 0`. -/
def lse {L : Type*} [Finite L] (w : ℝ) (f : L → WithBot ℝ) : WithBot ℝ :=
  letI := Fintype.ofFinite L
  if 0 < w then wbScale w (wbExp.symm (∑ᶠ l, wbExp (wbScale w⁻¹ (f l))))
  else Finset.univ.sup f

variable {L : Type*} [Finite L] {w : ℝ}

theorem wbScale_le_iff {r} (hr : 0 < r) (x y) :
    wbScale r x ≤ y ↔ x ≤ wbScale r⁻¹ y := by
  rw [← wbScale_le hr x, ← wbScale_mul, mul_inv_cancel₀ hr.ne',wbScale_one]

def wbExpScaled (w : ℝ) (hw : 0 < w) : WithBot ℝ ≃o ℝ≥0 :=
  (wbScaleIso w hw).symm.trans wbExp

@[simp] theorem wbExpScaled_bot (hw : 0 < w) : wbExpScaled w hw ⊥ = 0 := rfl

@[simp] theorem wbExpScaled_zero (hw : 0 < w) : wbExpScaled w hw 0 = 1 := by
  change wbExp (wbScale w⁻¹ 0) = _
  simp

theorem wbExpScaled_add (hw : 0 < w) (x y) : wbExpScaled w hw (x+y) =
    wbExpScaled w hw x * wbExpScaled w hw y := by
  change wbExp (wbScale _ _) = _
  rw [wbScale_add,wbExp_add]
  rfl

theorem wbExpScaled_lse (hw : 0 < w) (f : L → WithBot ℝ) :
    wbExpScaled w hw (lse w f) = ∑ᶠ l, wbExpScaled w hw (f l) := by
  rw [lse,_root_.ite_eq_left hw]
  exact (wbExpScaled w hw).apply_symm_apply _

theorem lse_nonpos_le (hw : w ≤ 0) (f : L → WithBot ℝ) (x) :
    lse w f ≤ x ↔ ∀ l, f l ≤ x := by simp [lse,hw.not_gt]

@[simp] theorem lse_zero_le (f : L → WithBot ℝ) (x) :
    lse 0 f ≤ x ↔ ∀ l, f l ≤ x := lse_nonpos_le le_rfl f x

theorem le_lse (w) (f : L → WithBot ℝ) (l) : f l ≤ lse w f := by
  by_cases hw : 0 < w
  · let := Fintype.ofFinite L
    rw [← (wbExpScaled w hw).le_iff_le, wbExpScaled_lse, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun i => wbExpScaled w hw (f i)) (by simp)
      (Finset.mem_univ l)
  · exact (lse_nonpos_le (not_lt.mp hw) _ _).mp le_rfl l

theorem lse_mono (w) {f g : L → WithBot ℝ} (h : ∀ l, f l ≤ g l) :
    lse w f ≤ lse w g := by
  by_cases hw : 0 < w
  · let := Fintype.ofFinite L
    rw [← (wbExpScaled w hw).le_iff_le, wbExpScaled_lse, wbExpScaled_lse,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun l _ => (wbExpScaled w hw).monotone (h l)
  · exact (lse_nonpos_le (not_lt.mp hw) _ _).mpr fun l => (h l).trans (le_lse _ _ l)

theorem wbExpScaled_log_nat (hw : 0 < w) {n : ℕ} (hn : n ≠ 0) :
    wbExpScaled w hw (↑(w * Real.log n)) = n := by
  change wbExp (wbScale w⁻¹ (↑(w * Real.log n))) = _
  rw [wbScale_coe, inv_mul_cancel_left₀ hw.ne']
  exact NNReal.eq ((wbExp_log (by positivity)).trans (NNReal.coe_natCast n).symm)

theorem lse_const (L : Type*) [Finite L] [Nonempty L] (hw : 0 ≤ w) (x) :
    lse w (fun _ : L => x) = x + ↑(w * Real.log (Nat.card L)) := by
  rcases hw.eq_or_lt with h | h
  · subst w
    simp only [zero_mul,WithBot.coe_zero,add_zero]
    exact le_antisymm ((lse_zero_le ..).mpr fun _ => le_rfl) (le_lse _ (fun _ : L => x) Classical.ofNonempty)
  let := Fintype.ofFinite L
  apply (wbExpScaled w h).injective
  rw [wbExpScaled_lse,wbExpScaled_add,wbExpScaled_log_nat h Nat.card_pos.ne',
    finsum_eq_sum_of_fintype]
  simp [Nat.card_eq_fintype_card,mul_comm]

theorem lse_le (hw : 0 ≤ w) {f : L → WithBot ℝ} {x} (h : ∀ l, f l ≤ x) :
    lse w f ≤ x + ↑(w * Real.log (Nat.card L)) := by
  cases isEmpty_or_nonempty L
  · by_cases hw : 0 < w
    · let := Fintype.ofFinite L
      rw [← (wbExpScaled w hw).le_iff_le, wbExpScaled_lse,finsum_eq_sum_of_fintype]
      simp
    · exact (lse_nonpos_le (not_lt.mp hw) _ _).mpr isEmptyElim
  · rw [← lse_const _ hw]
    exact lse_mono _ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
