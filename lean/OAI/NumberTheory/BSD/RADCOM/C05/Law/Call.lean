module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy

variable {K : Blocks} {v : Dims K} (O : Orchard v)

/-- Interval of terms at a stage. -/
structure Interval (i : O.Stage) (A B : O.Term) : Prop where
  le : A ≤ B
  lower : O.Fresh i A
  upper : O.Fresh i B

/-- Payoff: increment along a (sub)interval at this stage. -/
def pay (i : O.Stage) (A B : O.Term) (z : Probe v) (t : ℝ) : ℝ :=
  z.sq.dot (O.d i B - O.d i A) + t * (O.r i B - O.r i A)

def profits (i : O.Stage) (A B : O.Term) (z : Probe v) (t : ℝ) : Set ℝ :=
  {x | ∃ j, i ≤ j ∧ ∃ U, O.Fresh j U ∧ A ≤ U ∧ U ≤ B ∧ x = O.pay j A U z t}

/-- Call of the interval, taking the supremum over all further stabilizations. -/
def call (i : O.Stage) (A B : O.Term) (z : Probe v) (t : ℝ) : ℝ :=
  sSup (O.profits i A B z t)

structure Calls : Prop where
  lub {i A B} (h : O.Interval i A B) (z : Probe v) (t : ℝ) :
    IsLUB (O.profits i A B z t) (O.call i A B z t)
  stable {i j A B} (hij : i ≤ j) (h : O.Interval i A B) (z : Probe v) (t : ℝ) :
    O.call j A B z t = O.call i A B z t

/-- Slope of an interval, used when mass positive. -/
def slope (i : O.Stage) (A B : O.Term) : Form v :=
  (O.r i B - O.r i A)⁻¹ • (O.d i B - O.d i A)

/-- Spread: call at the zero-step-payoff strike. -/
def spread (i : O.Stage) (A B : O.Term) (z : Probe v) : ℝ :=
  O.call i A B z (-(z.sq.dot (O.slope i A B)))

section
variable {O} {i j : O.Stage} {A B : O.Term} {z : Probe v} {t : ℝ}

@[simp] theorem pay_self : O.pay i A A z t = 0 := by simp [pay]

theorem Interval.further (h : O.Interval i A B) (s : O.Setup) (hij : i ≤ j) :
    O.Interval j A B :=
  ⟨h.le, s.fresh_mono hij h.lower, s.fresh_mono hij h.upper⟩

theorem pay_stable (basic : O.Basic) (h : O.Interval i A B) (hij : i ≤ j) :
    O.pay j A B z t = O.pay i A B z t := by
  simp only [pay, basic.r_stable hij h.upper, basic.r_stable hij h.lower,
    basic.d_stable hij h.upper, basic.d_stable hij h.lower]

theorem Interval.zero_mem (h : O.Interval i A B) :
    0 ∈ O.profits i A B z t :=
  ⟨i, le_rfl, A, h.lower, le_rfl, h.le, pay_self.symm⟩

theorem Interval.isLUB (h : O.Interval i A B) (hb : BddAbove (O.profits i A B z t)) :
    IsLUB (O.profits i A B z t) (O.call i A B z t) :=
  isLUB_csSup ⟨_, h.zero_mem⟩ hb

theorem pay_eq_slope (m : 0 < O.r i B - O.r i A) :
    O.pay i A B z t = (O.r i B - O.r i A) * (t + z.sq.dot (O.slope i A B)) := by
  rw [pay, slope, map_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ m.ne']
  ring

namespace Calls
variable (c : O.Calls)
include c

theorem call_nonneg (h : O.Interval i A B) : 0 ≤ O.call i A B z t :=
  (c.lub h z t).1 h.zero_mem

theorem spread_nonneg (h : O.Interval i A B) : 0 ≤ O.spread i A B z := c.call_nonneg h

theorem pay_le (h : O.Interval i A B) {U} (hij : i ≤ j) (hu : O.Fresh j U)
    (hA : A ≤ U) (hB : U ≤ B) :
    O.pay j A U z t ≤ O.call i A B z t :=
  (c.lub h z t).1 ⟨j, hij, U, hu, hA, hB, rfl⟩

/-- Uniform in strike. -/
theorem call_error (basic : O.Basic) (h : O.Interval i A B)
    (m : 0 < O.r i B - O.r i A) :
    |O.call i A B z t - (O.r i B - O.r i A) *
        max (t + z.sq.dot (O.slope i A B)) 0| ≤ O.spread i A B z := by
  have low : (O.r i B - O.r i A) * max (t + z.sq.dot (O.slope i A B)) 0 ≤
      O.call i A B z t := by
    rcases max_choice (t + z.sq.dot (O.slope i A B)) 0 with hmax | hmax
    · rw [hmax, ← pay_eq_slope m]
      exact c.pay_le h le_rfl h.upper h.le le_rfl
    rw [hmax, mul_zero]
    exact c.call_nonneg h
  rw [abs_of_nonneg (sub_nonneg.mpr low), sub_le_iff_le_add]
  apply (c.lub h z t).2
  rintro x ⟨j, hij, U, hu, hA, hB, rfl⟩
  set g := z.sq.dot (O.slope i A B)
  calc
    _ = O.pay j A U z (-g) + (O.r j U - O.r j A) * (t + g) := by unfold pay; ring
    _ ≤ _ := by
      refine add_le_add (c.pay_le h hij hu hA hB) ?_
      apply mul_le_mul_of_nonneg_left (le_max_left ..)
          (sub_nonneg.mpr (basic.r_mono j hA)) |>.trans
      apply mul_le_mul_of_nonneg_right _ (le_max_right ..)
      rw [← basic.r_stable hij h.lower, ← basic.r_stable hij h.upper]
      exact sub_le_sub (basic.r_mono j hB) le_rfl

end Calls
end

end OAI.NumberTheory.BSD.RADCOM.Orchard
