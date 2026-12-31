module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSlopeParam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

/-!
# Secants of quasilinear waves

A two-point variation on `QSym.coeff`. Keeps exact principal symbol at
the first field, and uses its jet only through first order. Thus e.g.
an m-energy estimate for difference to a smoother reference solution
(the second field) only needs m Sobolev derivatives at the first field,
even in lower-order coefficients.
-/

variable {ι P : Type}

namespace Slot

abbrev LowJet (ι : Type) := Option (Fin 4) → ι → ℝ

/-- Displacement in the lower slots, higher slots zero. -/
@[expose] def gap (u : LowJet ι) (v : Slot ι → ℝ) : Slot ι → ℝ :=
  make (u - lower v) 0

end Slot

namespace QSym

open Slot

variable [Fintype ι]

/-- Coefficients expressing the difference across two fields.
`u` lower slots of the first field, `v` all slots of the second. -/
def line (Q : QSym ι P) (p : P) (u : LowJet ι) (v : Slot ι → ℝ) : Coeff ι := by
  classical
  exact (Q.wp (p, u none),
    fun k i j => slopeMap (Q.rhs p) (v, gap u v)
      (axis (Slot ι → ℝ) (.inl k, j)) i)

theorem line_p (Q : QSym ι P) (p : P) (u : LowJet ι) (v : Slot ι → ℝ) :
    (Q.line p u v).p = Q.wp (p, u none) := by rfl

theorem line_rebase {R : Type} (Q : QSym ι P) (f : R → P) (r : R) :
    (Q.rebase f).line r = Q.line (f r) := by rfl

theorem line_self (Q : QSym ι P) (p : P) (v : Slot ι → ℝ) :
    Q.line p (lower v) v = Q.coeff p v := by
  have z : gap (lower v) v = 0 := by
    rw [gap, sub_self]
    funext k; rcases k with ⟨_ | _, _⟩ <;> rfl
  unfold line
  rw [z, slopeMap_zero]
  rfl

variable {Q : QSym ι P} {p : P} {k : ℕ∞} {u : LowJet ι} {v w : Slot ι → ℝ}

omit [Fintype ι] in
private theorem on_gap (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) (u : LowJet ι)
    (v : Slot ι → ℝ) :
    lower (v + t • gap u v) none ∈ segment ℝ (lower v none) (u none) := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

theorem line_reg [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : ∀ y ∈ segment ℝ (lower v none) (u none), Q.Reg (k+1) p y) :
    CAt k (fun z : P × LowJet ι × (Slot ι → ℝ) => Q.line z.1 z.2.1 z.2.2) (p, u, v) := by
  let m : P × LowJet ι × (Slot ι → ℝ) := (p, u, v)
  have hI : CAt k id m := contDiffAt_id
  have hw := ((h _ (right_mem_segment ..)).of_le (l := k) le_self_add).wp
  have hwp := hw.comp (f := fun z => (z.1, z.2.1 none)) m
    (hI.fst.prodMk (contDiffAt_pi.mp hI.snd.fst _))
  have gapk : CAt k (fun z => gap z.2.1 z.2.2) m := by
    refine contDiffAt_pi.mpr ?_
    rintro ⟨i | i, j⟩
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hI.snd.fst i) j).sub (contDiffAt_pi.mp hI.snd.snd _)
    · exact contDiffAt_const

  have hg := contDiffAt_slopeMap_param (f := Q.rhs) (x := v) (u := gap u v)
    (fun t ht => (h _ (on_gap t ht u v)).rhs)
  have hc := hg.comp (f := fun z => (z.1, z.2.2, gap z.2.1 z.2.2)) m
    (hI.fst.prodMk (hI.snd.snd.prodMk gapk))
  unfold line
  refine ContDiffAt.prodMk hwp (contDiffAt_pi.mpr fun _ =>
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun _ => ?_)
  exact contDiffAt_pi.mp (hc.clm_apply contDiffAt_const) i

private theorem line_gap {Q : QSym ι P} (p : P) (u : LowJet ι) (v : Slot ι → ℝ) :
    (Q.line p u v).lower (u - lower v) =
      slopeMap (Q.rhs p) (v, gap u v) (gap u v) := by
  classical
  have e : gap u v = ∑ i, ∑ j, (u - lower v) i j • axis (Slot ι → ℝ) (.inl i, j) := by
    have ax (i j) : axis (Slot ι → ℝ) (.inl i, j) = Pi.single (.inl i, j) 1 := rfl
    funext k
    rcases k with ⟨i | i, j⟩ <;> simp [ax, gap, make, Finset.sum_apply,
      -Fintype.sum_option, Pi.single_apply, ite_and]
  -- Expand just the vector fed into the slope, not the displacement parameter.
  nth_rw 2 [e]
  simp only [map_sum, map_smul]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Coeff.lower, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem line_rhs_vertical
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, CAt 1 (Q.rhs p) (v + t • gap (lower w) v)) :
    (Q.line p (lower w) v).rhs (w - v) = Q.rhs p w - Q.rhs p v := by
  have elo : lower (v + gap (lower w) v) = lower w :=
    show lower v + (lower w - lower v) = _ from add_sub_cancel _ _
  have ehi : hess (v + gap (lower w) v) = hess v :=
    show hess v + 0 = _ from add_zero _
  generalize e : Q.wp (p, lower w none) = W
  have ew : W.rhs (v + gap (lower w) v) = W.rhs v := by simp only [WP.rhs, ehi]
  have ewSub : W.rhs (w-v) = W.rhs w - W.rhs v :=
    eq_sub_of_add_eq (by rw [← WP.rhs_add, sub_add_cancel])
  rw [Coeff.rhs, line_p, show lower (w - v) = lower w - lower v from rfl,
    line_gap, slopeMap_apply h]
  have ewEnd : Q.rhs p w = W.rhs w + Q.low (p, lower w) := by rw [rhs, e]
  have est : Q.rhs p (v + gap (lower w) v) = W.rhs v + Q.low (p, lower w) := by
    rw [rhs, elo, e, ew]
  rw [est, e, ewSub, ewEnd]
  abel

theorem line_rhs [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : ∀ y ∈ segment ℝ (lower v none) (lower w none), Q.Reg 1 p y) :
    (Q.line p (lower w) v).rhs (w - v) = Q.rhs p w - Q.rhs p v :=
  line_rhs_vertical fun t ht => (h _ (on_gap t ht _ _)).rhs_right

end QSym

/-! ## Secant equation -/

variable [Fintype ι]

namespace Slot

/-- PD word of a slot. -/
@[expose] def word (k : Slot ι) : List (Fin 4) :=
  match k.1 with
  | .inl none => []
  | .inl (some i) => [i]
  | .inr (i, j) => [i.succ, j]

omit [Fintype ι] in
theorem word_length (k : Slot ι) : (word k).length ≤ 2 := by
  unfold word
  split <;> simp

theorem slots_pds (u : X 4 → ι → ℝ) (x : X 4) (k : Slot ι) :
    slots u (pd 0 u) x k = pds (word k) u x k.2 := by
  rcases k with ⟨(_ | j) | ⟨i, j⟩, a⟩
  · rfl
  all_goals cases j using Fin.cases <;> rfl

theorem slots_pds_sub {u v : X 4 → ι → ℝ} {x : X 4}
    (hu : CAt 2 u x) (hv : CAt 2 v x) :
    slots (u-v) (pd 0 (u-v)) x = slots u (pd 0 u) x - slots v (pd 0 v) x := by
  ext k
  simp only [Pi.sub_apply, slots_pds]
  have hk : (word k).length ≤ (2 : ℕ∞) := by exact_mod_cast word_length k
  exact congrFun (pds_sub _ (hu.lower hk) (hv.lower hk)) k.2

end Slot

namespace QSym

/-- Linear equation giving exactly the difference on subtraction. -/
@[expose] def secant (Q : QEq ι) (u v : X 4 → ι → ℝ) : LinearEq ι :=
  fun x => Q.line x (jet u (pd 0 u) x) (slots v (pd 0 v) x)

variable {Q : QEq ι} {u v : X 4 → ι → ℝ} {x : X 4}

theorem secant_self (Q : QEq ι) (u : X 4 → ι → ℝ) :
    Q.secant u u = Q.linear u :=
  funext fun x => Q.line_self x (slots u _ x)

theorem secant_acc (h : ∀ y ∈ segment ℝ (v x) (u x), Q.Reg 1 x y)
    (hu : CAt 2 u x) (hv : CAt 2 v x) :
    (Q.secant u v x).acc (u-v) x = Q.acc u x - Q.acc v x := by
  rw [Coeff.acc, ← Coeff.rhs_slots, Slot.slots_pds_sub hu hv,
    acc, acc, ← rhs_slots, ← rhs_slots]
  exact line_rhs (w := slots u (pd 0 u) x) (v := slots v (pd 0 v) x) h

end QSym

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
