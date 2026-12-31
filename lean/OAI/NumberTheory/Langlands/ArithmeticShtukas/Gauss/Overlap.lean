module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Snip
public import OAI.NumberTheory.Langlands.BTSubspaces
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coupon specialization

Replaces the clipping estimate in P5 (wedge). We exploit calibration at
both ends and one-sided comparison: intersect the specialized coupon
with the end coupon using endpoint representatives, imposing the floor
on *output*. There is an exact cancellation of the calls at threshold,
so no derivatives of calls are needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology MeasureTheory BT

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]

/-- Specialization on an available region of a BT space. -/
structure Drift (A : BT.Subspace X) (f : X → Y) : Prop where
  mono {x y} : A.has x → A.has y → x ≤ y → f x ≤ f y
  mass {x y} : A.has x → A.has y → rk (f x) - rk (f y) = rk x - rk y
  move {x} : A.has x → ∀ t, f (shift x t) = shift (f x) t

variable {A : BT.Subspace X} {f : X → Y} {o : X} {q : ℝ → X} {k h : ℝ}

lemma Drift.tight (d : Drift A f) {x y : X} (hx : A.has x) (hy : A.has y) :
    gap (f x) (f y) ≤ gap x y := by
  have h := A.inf hx hy
  rw [gap, gap, ← d.mass hx h]
  exact sub_le_sub_left (rk_mono (le_inf (d.mono h hx inf_le_left)
    (d.mono h hy inf_le_right))) _

lemma Drift.tight_shift (d : Drift A f) {x y : X} (hx : A.has x) (hy : A.has y) (t : ℝ) :
    gap (f x) (shift (f y) t) ≤ gap x (shift y t) := by
  rw [← d.move hy]
  exact d.tight hx (A.shifted hy t)

lemma Drift.see_overlap (d : Drift A f) {x c : X} {y b : Y}
    (hx : A.has x) (ho : A.has o) (hc : A.has c)
    (hl : see o h x ≤ c) (hr : see (f o) h y ≤ b) :
    gap b (f c) ≤ rk b - rk (f o) -
      (gap y (f o) - gap x (shift o h)) + gap y (f x) := by
  let v := x ⊓ shift o h
  let z := y ⊓ f v
  have hv : A.has v := A.inf hx (A.shifted ho h)
  have hvx : v ≤ x := inf_le_left
  have hf : f v ≤ shift (f o) h := by
    rw [← d.move ho]
    exact d.mono hv (A.shifted ho h) inf_le_right
  have hz : z ⊔ f o ≤ b ⊓ f c := by
    refine le_inf ((sup_le_sup (inf_le_inf le_rfl hf) le_rfl).trans hr) ?_
    exact sup_le (inf_le_right.trans (d.mono hv hc (le_sup_left.trans hl)))
      (d.mono ho hc (le_sup_right.trans hl))
  have q : gap y z = gap y (f v) := by simp [gap,z]
  have r : gap (f x) (f v) = gap x (shift o h) := by
    rw [gap, inf_eq_right.mpr (d.mono hv hx hvx), d.mass hx hv]
    rfl
  rw [gap]
  linarith only [rk_mono hz, gap_eq z (f o), gap_triangle y z (f o),
    gap_triangle y (f x) (f v), q, r]

lemma rk_see (hh : 0 ≤ h) (o x : X) :
    rk (see o h x) - rk o = gap x o - gap x (shift o h) := by
  have hh' : o ≤ shift o h := by simpa using shift_mono (le_refl o) hh
  rw [see, ← gap_eq, gap, gap, gap, inf_assoc, inf_eq_right.mpr hh']
  ring

private lemma call_form [Flat X] (o x : X) (a : ℝ) :
    gap (shift x a) o = ∫ t, max (t+a) 0 ∂(displacement o x) := by
  have H := rk_apt o x (Ramp.id.add a ⊔ 0)
  simp only [apt_sup, apt_add, apt_id, apt_zero, Ramp.sup_apply, Ramp.zero_apply,
    Ramp.add_apply, Ramp.id_apply] at H
  rw [gap_eq, H]
  ring

variable [MetricSpace X] [BTMetric X] [Flat X]
variable {P : Measure ℝ} [IsFiniteMeasure P]

lemma Spear.has [CompleteSpace X] (S : Spear o q P) (hk : P {k} = 0) (hh : 0 ≤ h)
    (closed : IsClosed {x | A.has x}) (has : ∀ s, 0 ≤ s → A.has (q s)) :
    A.has (snip o q k h) := by
  apply closed.mem_of_tendsto (S.tendsto_snip hk hh le_rfl)
  filter_upwards [eventually_ge_atTop 0] with s hs
  have qo : A.has o := S.zero ▸ has 0 le_rfl
  exact A.sup (A.inf (A.shifted (has s hs) _) (A.shifted qo _)) qo

lemma Spear.call_lb (S : Spear o q P) (k : ℝ) {s b : ℝ} (hs : 0 < s) (hb : b ≤ h) :
    (h-b)*P.real (Set.Ioi (k+h/s)) ≤
    gap (shift (q s) (-b-k*s)) o - gap (shift (q s) (0-k*s)) (shift o h) := by
  rw [show gap (shift (q s) (0-k*s)) (shift o h) =
    gap (shift (q s) (-b-k*s)) (shift o (h-b)) by
      rw [← gap_shift_shift (shift (q s) (0-k*s)) _ (-b), shift_shift, shift_shift]
      ring_nf,
    ← rk_see (sub_nonneg.mpr hb)]
  change _ ≤ rk (peep o q k _ _ _) - rk o
  rw [S.rk_peep _ _ _ hs, add_sub_cancel_left, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ioi]
  apply integral_mono ((integrable_const _).indicator measurableSet_Ioi)
  · apply Integrable.of_bound (by fun_prop) (h-b)
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    exact max_le (min_le_right ..) (sub_nonneg.mpr hb)
  · intro x
    by_cases hx : k + h/s < x
    · rw [Set.indicator_of_mem (by simpa using hx)]
      have : h/s < x-k := by linarith
      exact le_max_of_le_left (le_min (by linarith [(div_lt_iff₀ hs).mp this]) le_rfl)
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      exact le_max_right ..

variable [Flat Y]

/-- Compare a specialized coupon to the coupon at an endpoint.
Both coupons need only dominate the peep at duration s.
Take b tiny compared with h and s huge compared with h. -/
theorem Drift.overlap (d : Drift A f) (S : Spear o q P)
    {s b : ℝ} (hs : 0 < s) (hb0 : 0 ≤ b) (hb : b ≤ h) {x : X} {y c : Y}
    (hy : displacement (f o) y = P.map (fun r => s*r))
    (ho : A.has o) (hq : A.has (q s)) (hx : A.has x)
    (hl : peep o q k h 0 s ≤ x) (hr : see (f o) h (shift y (0-k*s)) ≤ c) :
    gap c (f x) ≤ rk c - rk (f o) -
      (h-b)*P.real (Set.Ioi (k+h/s)) + gap y (shift (f (q s)) b) := by
  have hr' : see (f o) h (shift y (-b-k*s)) ≤ c :=
    (see_mono _ _ (shift_mono le_rfl (by linarith))).trans hr
  refine (d.see_overlap (A.shifted hq _) ho hx hl hr').trans ?_
  apply add_le_add
  · refine sub_le_sub_left ?_ _
    rw [call_form (f o), hy, ← S.law hs, ← call_form]
    exact S.call_lb k hs hb
  · rw [d.move hq, gap_shift_left, shift_shift, show 0-k*s + -(-b-k*s) = b by ring]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
