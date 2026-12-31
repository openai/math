module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Scalar windows on the time grid

Elementary geometry and calculus proving `PaneAPI`; for the window
construction in ADS Y setup. Then we construct the bandlimited partition
(on the same grid), using Fourier series for the narrow band, and
finite differences in frequency for rapid decay in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open Period Filter
open scoped Real ContDiff Finset Topology

namespace Grid

/-! ## Geometry

Use the normalized coordinate `x` (`t = paneStep * x`).
Marks have integer preimages there; choose for each mark the lift
in a period interval about `x`.
-/

section
variable [Period]
open scoped Fin.CommRing

lemma norm_surj : Function.Surjective (paneStep * ·) :=
  fun t => ⟨t / paneStep, mul_div_cancel₀ t paneStep_pos.ne'⟩

lemma fold_sub_mark (t : ℝ) (i : Pane) :
    fold (t - mark i) = fold (t - paneStep * i.val) := by
  change fold (t - fold _) = _
  apply periodic_fold (f := fun s => fold (t - s)) _ (paneStep * i.val)
  intro s
  dsimp only
  rw [← sub_sub, fold_periodic.sub_eq]

lemma lifts (x : ℝ) :
    ∃ z : Pane → ℤ, (∀ i, (z i : Pane) = i) ∧
      ∀ i, fold (paneStep * x - mark i) = paneStep * (x - z i) := by
  choose n hn using fun i : Pane => exists_fold (paneStep * x - paneStep * i.val)
  refine ⟨fun i => i.val - paneCount * n i, fun i => ?_, fun i => ?_⟩
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Fin.cast_val_eq_self, Fin.natCast_self, zero_mul, sub_zero]
  · rw [fold_sub_mark, hn, zsmul_eq_mul, ← paneStep_mul]
    push_cast
    ring

lemma short {x : ℝ} {z : ℤ} (h : |x - z| ≤ 1) :
    fold (paneStep * x - mark z) = paneStep * (x - z) := by
  let n : ℤ := z / paneCount
  have e : (((z : Pane).val : ℕ) : ℤ) + paneCount * n = z := by
    rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne paneCount))]
    exact Int.emod_add_mul_ediv ..
  have ee : ((z : Pane).val : ℝ) + paneCount * n = z := by exact_mod_cast e
  have u : paneStep * x - paneStep * (z : Pane).val = paneStep * (x - z) + n • len := by
    rw [← ee, zsmul_eq_mul, ← paneStep_mul]
    ring
  rw [fold_sub_mark, u, fold_add_zsmul]
  apply fold_self
  rw [abs_mul, abs_of_pos paneStep_pos]
  exact lt_of_le_of_lt (mul_le_of_le_one_right paneStep_pos.le h)
    (by linarith only [paneStep_le, four_le_len])

lemma sep {i j : Pane} (h : i ≠ j) : paneStep ≤ arc (mark i) (mark j) := by
  obtain ⟨z, hz, e⟩ := lifts i.val
  have ne : (i.val : ℤ) ≠ z j := by
    intro he
    apply h
    simpa only [Int.cast_natCast, Fin.cast_val_eq_self, hz] using
      congrArg (fun k : ℤ => (k : Pane)) he
  change _ ≤ arc (fold _) _
  rw [arc_fold_left, arc, e, abs_mul, abs_of_pos paneStep_pos]
  exact le_mul_of_one_le_right paneStep_pos.le
    (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne))

lemma near (t : ℝ) : ∃ i : Pane, arc t (mark i) ≤ paneStep / 2 := by
  obtain ⟨x, rfl⟩ := norm_surj t
  refine ⟨round x, ?_⟩
  rw [arc, short ((abs_sub_round x).trans (by norm_num)),
    abs_mul, abs_of_pos paneStep_pos, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_sub_round x) paneStep_pos.le

lemma scale {x : ℝ} {z : ℤ} {i : Pane}
    (e : fold (paneStep * x - mark i) = paneStep * (x - z)) :
    |x - z| ≤ 2 * arc (paneStep * x) (mark i) := by
  rw [arc, e, abs_mul, abs_of_pos paneStep_pos, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [paneStep_ge])

lemma count (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (#{i | arc t (mark i) ≤ r} : ℝ) ≤ 4 * r + 1 := by
  obtain ⟨x, rfl⟩ := norm_surj t
  obtain ⟨z, hz, e⟩ := lifts x
  apply le_trans (b := (#(Finset.Icc ⌈x - 2*r⌉ ⌊x + 2*r⌋) : ℝ))
  · rw [Nat.cast_le]
    refine Finset.card_le_card_of_injOn z ?_
      (Function.LeftInverse.injective hz).injOn
    intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    obtain ⟨l, h⟩ := abs_le.mp (scale (e i))
    exact Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr (by linarith only [ha, h]),
       Int.le_floor.mpr (by linarith only [ha, l])⟩
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg]
  · push_cast
    linarith only [Int.floor_le (x + 2*r), Int.le_ceil (x - 2*r)]
  apply sub_nonneg.mpr
  rw [Int.ceil_le]
  push_cast
  linarith only [hr, Int.lt_floor_add_one (x + 2*r)]

end

lemma summable : Summable fun n : ℤ => 4 / (|(n : ℝ)| + 1)^2 := by
  have h := ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr
    (by decide : 1 < (2:ℕ)))).mul_left (4 : ℝ)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast,
    div_eq_mul_inv, and_self, Nat.cast_add, Nat.cast_one] using h

lemma decay : ∃ C : ℝ, ∀ [Period] (t : ℝ),
    ∑ i, ((1 + arc t (mark i)) ^ 2)⁻¹ ≤ C := by
  refine ⟨∑' n : ℤ, 4 / (|(n : ℝ)| + 1)^2, ?_⟩
  intro _ t
  obtain ⟨x, rfl⟩ := norm_surj t
  obtain ⟨z, hz, e⟩ := lifts x
  let d (i : Pane) := round x - z i
  have hd : Function.Injective d :=
    fun _ _ h => Function.LeftInverse.injective hz (sub_right_injective h)
  refine le_trans ?_ (summable.sum_le_tsum (Finset.univ.image d) (fun _ _ => by positivity))
  rw [Finset.sum_image hd.injOn]
  apply Finset.sum_le_sum
  intro i _
  have h : |(d i : ℝ)| ≤ 1/2 + 2 * arc (paneStep * x) (mark i) := by
    rw [show ((d i) : ℝ) = (round x : ℝ) - z i by simp only [d, Int.cast_sub]]
    apply (abs_sub_le _ x _).trans
    rw [abs_sub_comm _ x]
    exact add_le_add (abs_sub_round _) (scale (e i))
  have ha := arc_nonneg (paneStep*x) (mark i)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4:ℝ) = 2^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

/-! ## Compact partition -/

lemma bump_pair {y : ℝ} (l : 0 ≤ y) (h : y ≤ 1) :
    gridBump y ^ 2 + gridBump (y - 1) ^ 2 = 1 := by
  have e : gridRamp (y+1) = π/2 := by
    rw [gridRamp, Real.smoothTransition.one_of_one_le (by linarith only [l]), one_mul]
  have f : gridRamp (y-1) = 0 := by
    rw [gridRamp, Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]
  rw [gridBump, gridBump, sub_add_cancel, e, f, Real.sin_pi_div_two, Real.cos_zero,
    one_mul, mul_one, Real.cos_sq_add_sin_sq]

lemma bump_nonneg (y : ℝ) : 0 ≤ gridBump y := by
  have l (x) : 0 ≤ gridRamp x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  have h (x) : gridRamp x ≤ π/2 :=
    mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)
  rw [gridBump, ← Real.sin_pi_div_two_sub]
  exact mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (l _) ((h _).trans (half_le_self Real.pi_pos.le)))
    (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (h _))
      ((sub_le_self _ (l _)).trans (half_le_self Real.pi_pos.le)))

open scoped Fin.CommRing in
lemma partition [Period] (t : ℝ) : ∑ i : Pane, tileFn i t = 1 := by
  obtain ⟨x, rfl⟩ := norm_surj t
  let a : ℤ := ⌊x⌋
  let b : ℤ := a + 1
  have l : (a : ℝ) ≤ x := Int.floor_le x
  have h : x < (a : ℝ) + 1 := Int.lt_floor_add_one x
  have be : (b : ℝ) = a + 1 := by exact_mod_cast (rfl : b = a + 1)
  have ea := short (show |x - a| ≤ 1 by rw [abs_le]; constructor <;> linarith only [l,h])
  have eb := short (show |x - b| ≤ 1 by rw [be, abs_le]; constructor <;> linarith only [l,h])
  have ne : (a : Pane) ≠ b := by
    intro e
    rw [e, eb] at ea
    linarith only [mul_left_cancel₀ paneStep_pos.ne' ea, be]
  rw [← Finset.sum_subset (Finset.subset_univ ({(a : Pane), (b : Pane)} : Finset Pane)) _, Finset.sum_pair ne]
  · rw [tileFn, tileFn, window, window, ea, eb, mul_div_cancel_left₀ _ paneStep_pos.ne',
      mul_div_cancel_left₀ _ paneStep_pos.ne', be, ← sub_sub]
    exact bump_pair (sub_nonneg.mpr l) (by linarith only [h])
  intro i _ hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  obtain ⟨z, hz, e⟩ := lifts x
  have na : z i ≠ a := fun eq => hi.1 (by rw [← eq, hz])
  have nb : z i ≠ b := fun eq => hi.2 (by rw [← eq, hz])
  rw [tileFn, window, e, mul_div_cancel_left₀ _ paneStep_pos.ne']
  rw [gridBump_zero, zero_pow (by decide)]
  rcases show z i + 1 ≤ a ∨ a + 2 ≤ z i by omega with p|p
  · have : (z i : ℝ) + 1 ≤ a := by exact_mod_cast p
    exact le_abs.mpr (.inl (by linarith only [l, this]))
  · have : (a : ℝ) + 2 ≤ z i := by exact_mod_cast p
    exact le_abs.mpr (.inr (by linarith only [h, this]))

/-! ## Uniform smoothness -/

lemma bump_smooth : ContDiff ℝ ∞ gridBump := by
  have h : ContDiff ℝ ∞ gridRamp :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul contDiff_const
  exact ((h.comp (contDiff_id.add contDiff_const)).sin).mul h.cos

/-- Local bump representation. Even far from the center (including the
antipodal cut), choose a *fake* center: both sides vanish locally. -/
lemma local_bump [Period] (i : Pane) (t : ℝ) :
    ∃ u, |t - u| ≤ 1 ∧
      window i =ᶠ[𝓝 t] fun s => gridBump (paneStep⁻¹ * (s - u)) := by
  rcases le_total (arc t (mark i)) 1 with h | h
  · obtain ⟨n, hn⟩ := exists_fold (t - mark i)
    let u := mark i - n • len
    have e (s) : s - u = s - mark i + n • len := by dsimp [u]; ring
    have b : |t - u| ≤ 1 := by rw [e, ← hn]; exact h
    refine ⟨u, b, Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun {s} hs => ?_⟩⟩
    rw [Real.dist_eq] at hs
    have f : fold (s - mark i) = s - u := by
      rw [← fold_add_zsmul _ n, ← e]
      exact fold_self (lt_of_le_of_lt (abs_sub_le _ t _) (by
        linarith only [four_le_len, hs, b]))
    rw [window, f, div_eq_inv_mul]
  · refine ⟨t - 1, by simp only [sub_sub_cancel, abs_one, le_refl],
      Metric.eventually_nhds_iff.mpr ⟨1/4, by norm_num, fun {s} hs => ?_⟩⟩
    rw [Real.dist_eq] at hs
    have ha : 3 / 4 ≤ arc s (mark i) := by
      linarith only [arc_triangle t s (mark i), arc_comm t s, arc_le s t, h, hs]
    have hb : 3 / 4 ≤ paneStep⁻¹ * (s - (t - 1)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ paneStep_pos]
      linarith only [(abs_lt.mp hs).1, paneStep_le]
    dsimp only
    rw [window_zero ha, gridBump_zero (hb.trans (le_abs_self _))]

lemma smooth [Period] (i : Pane) : ContDiff ℝ ∞ (window i) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨u, -, e⟩ := local_bump i t
  exact (bump_smooth.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq e

lemma est (k : ℕ) : ∃ C : ℝ, ∀ [Period] (i : Pane) (t : ℝ),
    |iteratedDeriv k (window i) t| ≤ C := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  have cp : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
  obtain ⟨C, hC⟩ := cp.exists_bound_of_continuousOn
    (bump_smooth.continuous_iteratedDeriv _ hk).continuousOn
  refine ⟨2 ^ k * C, ?_⟩
  intro _ i t
  obtain ⟨u, hu, e⟩ := local_bump i t
  have b : |paneStep⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr paneStep_pos), ← one_div, div_le_iff₀ paneStep_pos]
    linarith only [paneStep_ge]
  have c : |paneStep⁻¹ * (t - u)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans b
  have d := hC _ (abs_le.mp c)
  rw [Real.norm_eq_abs] at d
  rw [e.iteratedDeriv_eq,
    iteratedDeriv_comp_sub_const _ (fun x => gridBump (paneStep⁻¹ * x)) u,
    iteratedDeriv_comp_const_mul (bump_smooth.of_le hk), abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b k) d (abs_nonneg _) (by positivity)

end Grid

public theorem makePaneAPI : PaneAPI where
  mark_sep := Grid.sep
  mark_near := Grid.near
  mark_count := Grid.count
  sum_mark_decay := Grid.decay
  sum_tileFn := Grid.partition
  window_nonneg _ _ := Grid.bump_nonneg _
  window_smooth := Grid.smooth
  window_est := Grid.est

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makePaneAPI

namespace WindowScalar

/-! ## Finite differences

Iterating the unit-frequency shift corresponds to iterating forward
differences on a spectral multiplier, with step `1 / rad`. -/

lemma inf (k : ℕ) : (k : WithTop ℕ∞) < ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)

@[expose] public def diff (h : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun x => diff h f n (x + h) - diff h f n x

variable {f : ℝ → ℂ}

lemma diff_smooth (hc : ContDiff ℝ ∞ f) (h : ℝ) (n : ℕ) : ContDiff ℝ ∞ (diff h f n) := by
  induction n with
  | zero => exact hc
  | succ n ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

lemma diff_bound_aux (hc : ContDiff ℝ ∞ f) (h : ℝ) (n p : ℕ) {B : ℝ}
    (hb : ∀ x, ‖iteratedDeriv (n+p) f x‖ ≤ B) (x : ℝ) :
    ‖iteratedDeriv p (diff h f n) x‖ ≤ B * |h| ^ n := by
  induction n generalizing p x with
  | zero =>
    simpa only [diff, pow_zero, mul_one, zero_add] using hb x
  | succ n ih =>
    let g := diff h f n
    have c : ContDiff ℝ ∞ g := diff_smooth hc h n
    change ‖iteratedDeriv p ((fun y => g (y + h)) - g) x‖ ≤ _
    have cp := c.of_le (inf p).le
    have t : ContDiff ℝ p (fun y => g (y + h)) := cp.comp (contDiff_id.add contDiff_const)
    rw [iteratedDeriv_sub t.contDiffAt cp.contDiffAt, iteratedDeriv_comp_add_const]
    have hd (y : ℝ) : ‖deriv (iteratedDeriv p g) y‖ ≤ B * |h| ^ n := by
      rw [← iteratedDeriv_succ]
      exact ih (p+1) (by rwa [← add_assoc, add_right_comm n p]) y
    apply le_trans (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => c.differentiable_iteratedDeriv p (inf _) y)
      (fun y _ => hd y) (Set.mem_univ _) (Set.mem_univ _))
    rw [add_sub_cancel_left, Real.norm_eq_abs, pow_succ, mul_assoc]

public lemma diff_bound (hc : ContDiff ℝ ∞ f) (h : ℝ) (n : ℕ) {B : ℝ}
    (hb : ∀ x, ‖iteratedDeriv n f x‖ ≤ B) (x : ℝ) :
    ‖diff h f n x‖ ≤ B * |h| ^ n := by
  simpa only [iteratedDeriv_zero] using diff_bound_aux hc h n 0 hb x

/-! ## Arc and chord -/

local notation "Rad" => Period.rad
public lemma chord [Period] (t : ℝ) :
    arc t 0 ≤ 2 * (‖tchar 1 t - 1‖ * Rad) ∧ ‖tchar 1 t - 1‖ * Rad ≤ arc t 0 := by
  let x := fold t / Rad
  have e : tchar 1 t = Complex.exp (Complex.I * x) := by
    rw [← periodic_fold (periodic_tchar _) t, tchar]
    unfold tau x
    push_cast
    congr 1
    ring
  have ax : |x| ≤ π := by
    unfold x
    rw [abs_div, abs_of_pos rad_pos, div_le_iff₀ rad_pos]
    exact (fold_bound t).trans_eq (by unfold len; ring)
  have a : arc t 0 = 2 * |x/2| * Rad := by
    rw [arc, sub_zero, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2), mul_div_cancel₀ _ two_ne_zero]
    unfold x
    rw [abs_div, abs_of_pos rad_pos, div_mul_cancel₀ _ rad_pos.ne']
  have h : |x/2| ≤ 2 * |Real.sin (x/2)| := by
    rw [← div_le_iff₀' zero_lt_two, div_eq_inv_mul]
    apply le_trans _ (Real.mul_abs_le_abs_sin (by
      rw [abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]; linarith only [ax]))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  rw [a, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0:ℝ) < 2), ← mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) rad_pos.le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two) rad_pos.le

/-! ## Kernel estimates

`clipKernel f r` is an inverse transform of the samples
`f (tau k / r)`. Multiplying by `(tchar 1 t - 1)^n` corresponds
to taking finite differences of the sample sequence.
-/

def Narrow (f : ℝ → ℂ) (R : ℝ) := ∀ x, f x ≠ 0 → |x| ≤ R

variable {R r : ℝ}

lemma narrow (hf : HasCompactSupport f) : ∃ R, 0 ≤ R ∧ Narrow f R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hf.isCompact.isBounded
  refine ⟨max R 0, le_max_right .., fun x h => le_trans ?_ (le_max_left ..)⟩
  have hx : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from h)
  simpa only [dist_zero_right, Real.norm_eq_abs] using (Metric.mem_ball.mp (hR hx)).le

lemma Narrow.diff (hf : Narrow f R) {h : ℝ} (hh : |h| ≤ 1) (n : ℕ) :
    Narrow (diff h f n) (R+n) := by
  induction n with
  | zero => rwa [WindowScalar.diff, Nat.cast_zero, add_zero]
  | succ n ih =>
    intro x hx
    rw [Nat.cast_succ]
    by_cases e : WindowScalar.diff h f n x = 0
    · simp only [WindowScalar.diff, e, sub_zero] at hx
      have : |x| ≤ |x+h| + |h| := by simpa only [add_sub_cancel_right] using abs_sub (x+h) h
      linarith only [this, ih _ hx, hh]
    · linarith only [ih _ e]

section
variable [Period]

def band (R : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊R*Rad⌋) ⌊R*Rad⌋

lemma mem {k : ℤ} : k ∈ band R ↔ |tau k| ≤ R := by
  rw [band, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs, tau, abs_div,
    abs_neg, abs_of_pos rad_pos, div_le_iff₀ rad_pos]

lemma card (h : 0 ≤ R) :
    (#(band R) : ℝ) = 2 * ⌊R*Rad⌋ + 1 := by
  have : 0 ≤ ⌊R*Rad⌋ := Int.floor_nonneg.mpr (mul_nonneg h rad_pos.le)
  rw [band, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

lemma Narrow.off (hf : Narrow f R) (hr : 0 < r) {k : ℤ}
    (hk : k ∉ band (R*r)) : f (tau k / r) = 0 := by
  by_contra ne
  have b := hf _ ne
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr] at b
  exact hk (mem.mpr b)

lemma Narrow.wave_off (hf : Narrow f R) (hr : 0 < r) (t : ℝ) :
    ∀ k ∉ band (R*r), f (tau k / r) * tchar k t = 0 := by
  intro k hk
  rw [hf.off hr hk, zero_mul]

public lemma samples (hf : HasCompactSupport f) (hr : 0 < r) :
    ∃ s : Finset ℤ, ∀ k ∉ s, f (tau k / r) = 0 := by
  obtain ⟨_, _, h⟩ := narrow hf
  exact ⟨_, fun _ => h.off hr⟩

public lemma kernel_finite {s : Finset ℤ} (h : ∀ k ∉ s, f (tau k / r) = 0) (t : ℝ) :
    clipKernel f r t = (∑ k ∈ s, f (tau k / r) * tchar k t) / len := by
  rw [clipKernel, tsum_eq_sum]
  intro k hk
  rw [h k hk, zero_mul]

lemma kernel_step (hf : Narrow f R) (hr : 0 < r) (t : ℝ) :
    clipKernel (fun x => f (x + (r*Rad)⁻¹) - f x) r t =
    clipKernel f r t * (tchar 1 t - 1) := by
  let a (k : ℤ) := f (tau k / r) * tchar k t
  let e : ℤ ≃ ℤ := Equiv.subRight 1
  have ha : Summable a := summable_of_ne_finset_zero (hf.wave_off hr t)
  have he : Summable fun k => a (e k) * tchar 1 t := (ha.comp_injective e.injective).mul_right _
  have eqn (k : ℤ) :
      (f (tau k / r + (r*Rad)⁻¹) - f (tau k / r)) * tchar k t =
      a (e k) * tchar 1 t - a k := by
    have h : tau (e k) / r = tau k / r + (r*Rad)⁻¹ := by
      change tau (k-1) / _ = _
      rw [tau_sub, tau, tau, Int.cast_one, mul_inv_rev]
      ring
    have j : e k + 1 = k := sub_add_cancel ..
    rw [sub_mul]
    unfold a
    rw [h, mul_assoc, ← tchar_freq_add, j]
  rw [clipKernel, clipKernel, tsum_congr eqn, he.tsum_sub ha, tsum_mul_right, e.tsum_eq]
  change _ = (∑' k, a k) / _ * _
  ring

lemma small_step (hr : 1 ≤ r) : |(r*Rad)⁻¹| ≤ 1 := by
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ ((one_le_mul_of_one_le_of_one_le hr valid).trans (le_abs_self _))

lemma kernel_diff (hf : Narrow f R) (hr : 1 ≤ r) (n : ℕ) (t : ℝ) :
    clipKernel (diff (r*Rad)⁻¹ f n) r t =
    clipKernel f r t * (tchar 1 t - 1)^n := by
  induction n with
  | zero => rw [diff, pow_zero, mul_one]
  | succ n ih =>
    rw [diff, kernel_step (hf.diff (small_step hr) n) (one_pos.trans_le hr),
      ih, pow_succ, mul_assoc]

lemma kernel_norm (hf : Narrow f R) (hR : 0 ≤ R) (hr : 1 ≤ r) {M : ℝ}
    (hm : ∀ x, ‖f x‖ ≤ M) (t : ℝ) :
    ‖clipKernel f r t‖ ≤ ((2*R + 1)/(2*π)) * r * M := by
  have m := (norm_nonneg _).trans (hm 0)
  have p : 0 < r := one_pos.trans_le hr
  rw [kernel_finite (fun _ => hf.off p), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos len_pos, div_le_iff₀ len_pos]
  apply le_trans (norm_sum_le_of_le (n := fun _ => M) _ (fun k _ => by
    rw [norm_mul, norm_tchar, mul_one]; exact hm _))
  rw [Finset.sum_const, nsmul_eq_mul, card (mul_nonneg hR p.le)]
  have h : 2 * (⌊R*r*Rad⌋:ℤ) + (1:ℝ) ≤ (2*R+1) * r * Rad := by
    linarith only [Int.floor_le (R*r*Rad), one_le_mul_of_one_le_of_one_le hr valid]
  apply (mul_le_mul_of_nonneg_right h m).trans_eq
  unfold len
  field_simp
end

lemma der_bound (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ B, ∀ x, ‖iteratedDeriv n f x‖ ≤ B := by
  have h : HasCompactSupport (iteratedDeriv n f) := by
    induction n with
    | zero => rwa [iteratedDeriv_zero]
    | succ _ ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact h.exists_bound_of_continuous (hc.continuous_iteratedDeriv n (inf n).le)

lemma decay_moment (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r : ℝ}, 1 ≤ r → ∀ t,
      (r * arc t 0) ^ n * ‖clipKernel f r t‖ ≤ C * r := by
  obtain ⟨R, hR, h⟩ := narrow hf
  obtain ⟨B, hb⟩ := der_bound hc hf n
  let A := (2*(R+n)+1)/(2*π)
  refine ⟨2^n * A * B, ?_⟩
  intro _ r hr t
  have p : 0 < r := one_pos.trans_le hr
  have q := rad_pos
  have e := kernel_norm (h.diff (small_step hr) n) (by positivity) hr
    (diff_bound hc _ n hb) t
  rw [kernel_diff h hr, norm_mul, norm_pow, abs_of_pos (by positivity)] at e
  calc
    _ ≤ (2 * (r * Rad) * ‖tchar 1 t - 1‖)^n * ‖clipKernel f r t‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (mul_nonneg p.le (arc_nonneg ..))
      exact (mul_le_mul_of_nonneg_left (chord t).1 p.le).trans_eq (by ring)
    _ = (2 * (r * Rad))^n * (‖clipKernel f r t‖ * ‖tchar 1 t - 1‖^n) := by
      rw [mul_pow, mul_right_comm, mul_assoc]
    _ ≤ (2 * (r * Rad))^n * (A * r * (B * (r * Rad)⁻¹^n)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by rw [mul_pow, inv_pow]; field_simp

public lemma decay (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r : ℝ}, 1 ≤ r → ∀ t,
      (1 + r * arc t 0) ^ n * ‖clipKernel f r t‖ ≤ C * r := by
  obtain ⟨A, ha⟩ := decay_moment hc hf 0
  obtain ⟨B, hb⟩ := decay_moment hc hf n
  refine ⟨2^n * max A B, ?_⟩
  intro _ r hr t
  have p : 0 ≤ r := zero_le_one.trans hr
  have q := add_nonneg zero_le_one (mul_nonneg p (arc_nonneg t 0))
  rw [mul_assoc]
  rcases le_total (r * arc t 0) 1 with h | h
  · apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ q (show 1 + _ ≤ 2 by linarith only [h]) _) (norm_nonneg _))
    have g := ha hr t
    rw [pow_zero, one_mul] at g
    exact mul_le_mul_of_nonneg_left
      (g.trans (mul_le_mul_of_nonneg_right (le_max_left ..) p)) (by positivity)
  · have g : 1 + r * arc t 0 ≤ 2 * (r * arc t 0) := by linarith only [h]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q g _) (norm_nonneg _))
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hb hr t).trans (mul_le_mul_of_nonneg_right (le_max_right ..) p)) (by positivity)

/-! ## A narrow-band window

Start with a narrow-band Fourier sum (`Film.raw`). It has the
same rapid decay as the clip kernel, uniformly in the period.
-/

open Film

lemma pro_nonneg (s) : 0 ≤ profile s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma pro_zero {s} (h : 1e-8 < |s|) : profile s = 0 := by
  rcases lt_abs.mp h with h | h
  · rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]
  · have e : 2 + 2 * 10^8 * s ≤ 0 := by linarith only [h]
    rw [profile, Real.smoothTransition.zero_of_nonpos e, mul_zero]

lemma pro_one {s} (h : |s| ≤ 5e-9) : profile s = 1 := by
  obtain ⟨l, r⟩ := abs_le.mp h
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith only [r]),
      Real.smoothTransition.one_of_one_le (by linarith only [l]), one_mul]

lemma pro_even (s) : profile (-s) = profile s := by
  rw [profile, profile, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

def amp (m : ℕ) (s : ℝ) : ℂ := profile s * (-Complex.I * s)^m

lemma amp_zero (m : ℕ) {s} (h : 1e-8 < |s|) : amp m s = 0 := by
  rw [amp, pro_zero h, Complex.ofReal_zero, zero_mul]

lemma amp_smooth (m : ℕ) : ContDiff ℝ ∞ (amp m) := by
  have h : ContDiff ℝ ∞ profile :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  exact (Complex.ofRealCLM.contDiff.comp h).mul
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow m)

lemma amp_compact (m : ℕ) : HasCompactSupport (amp m) :=
  .intro (isCompact_Icc (a := -1e-8) (b := 1e-8))
    (fun _ h => amp_zero m (lt_of_not_ge (fun g => h (abs_le.mp g))))

section
variable [Period]

def wave (m : ℕ) (t : ℝ) :=
  (∑ k ∈ band 1e-8, amp m (tau k) * tchar k t) / Rad

lemma raw_finite (t) :
    raw t = (∑ k ∈ band 1e-8, profile (tau k) * Real.cos (tau k * t)) / Rad := by
  rw [raw, tsum_eq_sum]
  intro k hk
  rw [mem, not_le] at hk
  rw [pro_zero hk, zero_mul]

lemma raw_smooth : ContDiff ℝ ∞ raw := by
  rw [funext raw_finite]
  exact (ContDiff.sum (fun k _ =>
    contDiff_const.mul (contDiff_const.mul contDiff_id).cos)).div_const _

lemma raw_wave (t) : (raw t : ℂ) = wave 0 t := by
  let a (k : ℤ) := amp 0 (tau k) * tchar k t
  have e (k : ℤ) :
      ((profile (tau k) * Real.cos (tau k * t) : ℝ) : ℂ) = (a (-k) + a k) / 2 := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    unfold a amp tchar
    rw [tau_neg, pro_even, Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
  have h : (∑ k ∈ band 1e-8, a (-k)) = ∑ k ∈ band 1e-8, a k := by
    refine Finset.sum_equiv (Equiv.neg ℤ) (fun k => ?_) (fun _ _ => rfl)
    rw [Equiv.neg_apply, mem, mem, tau_neg, abs_neg]
  rw [raw_finite, Complex.ofReal_div, Complex.ofReal_sum,
    Finset.sum_congr rfl (fun k _ => e k), ← Finset.sum_div,
    Finset.sum_add_distrib, h, add_self_div_two]
  rfl

public lemma dtchar (k) (t) :
    HasDerivAt (tchar k) (tchar k t * (-Complex.I * tau k)) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
    have c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
    exact c.congr_deriv Complex.ofReal_one
  exact ((h.const_mul _).congr_deriv (mul_one (-Complex.I * tau k))).cexp

lemma wave_deriv (m t) : HasDerivAt (wave m) (wave (m+1) t) t := by
  unfold wave
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro k _
  refine ((dtchar k t).const_mul _).congr_deriv ?_
  rw [amp, amp, pow_succ]
  ring

lemma raw_deriv (m) : iteratedDeriv m raw = fun t => (wave m t).re := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; funext t; rw [← raw_wave, Complex.ofReal_re]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (wave_deriv m t)).deriv

lemma wave_clip (m t) : wave m t = clipKernel (amp m) 1 t * ((2*π : ℝ) : ℂ) := by
  have h : ∀ k ∉ band 1e-8, amp m (tau k/1) = 0 := by
    intro k hk
    rw [mem, not_le] at hk
    rw [div_one, amp_zero m hk]
  rw [kernel_finite h, wave]
  simp only [div_one, len, Complex.ofReal_mul]
  have : (↑π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp

lemma raw_periodic : Function.Periodic raw len := by
  intro t
  rw [← Complex.ofReal_inj, raw_wave, raw_wave, wave, wave]
  simp only [tchar_add, tchar_len, mul_one]

end

lemma raw_decay (n m : ℕ) :
    ∃ C : ℝ, ∀ [Period] (t : ℝ), (1 + arc t 0) ^ n * |iteratedDeriv m raw t| ≤ C := by
  obtain ⟨C, h⟩ := decay (amp_smooth m) (amp_compact m) n
  refine ⟨C * ‖((2*π : ℝ) : ℂ)‖, ?_⟩
  intro _ t
  simp only [raw_deriv, wave_clip]
  have a := arc_nonneg t 0
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
  rw [norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [one_mul, mul_one] using h le_rfl t

/-! ## Normalization

Squaring and summing over translates picks out only the zero mode.
Indeed doubling the band is still below the first alias.
-/

section
variable [Period]

lemma alias_zero (k : ℤ) (hk : k ≠ 0) (hb : |tau k| ≤ 1) :
    tchar k (-paneStep) ≠ 1 := by
  intro e
  let z := -Complex.I * tau k * (-paneStep : ℝ)
  have im : z.im = tau k * paneStep := by simp [z]
  have h : |z.im| ≤ 1 := by
    rw [im, abs_mul, abs_of_pos paneStep_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) paneStep_le).trans hb
  obtain ⟨l,r⟩ := abs_lt.mp (h.trans_lt (by linarith only [Real.two_le_pi] : 1 < π))
  have g : z = 0 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi l r.le
      (neg_neg_of_pos Real.pi_pos) Real.pi_pos.le (e.trans Complex.exp_zero.symm)
  rw [g, Complex.zero_im] at im
  have ne : tau k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk)) rad_pos.ne'
  exact mul_ne_zero ne paneStep_pos.ne' im.symm

lemma no_alias (k : ℤ) (hk : k ≠ 0) (hb : |tau k| ≤ 1) :
    ∑ i : Pane, tchar k (-mark i) = 0 := by
  let z := tchar k (-paneStep)
  have pow (n : ℕ) : tchar k (-(paneStep * n)) = z^n := by
    induction n with
    | zero => rw [Nat.cast_zero, mul_zero, neg_zero, tchar_zero, pow_zero]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, neg_add, tchar_add, ih, pow_succ]
  have p : z^paneCount = 1 := by rw [← pow, paneStep_mul, tchar_neg, tchar_len]
  have h (i : Pane) : tchar k (-mark i) = z ^ i.val := by
    rw [← pow, mark, tchar_neg, tchar_neg, periodic_fold (periodic_tchar _)]
  rw [Finset.sum_congr rfl (fun i _ => h i),
    Fin.sum_univ_eq_sum_range (z ^ ·), geom_sum_eq (alias_zero k hk hb), p, sub_self, zero_div]

lemma alias_const (k : ℤ) (hb : |tau k| ≤ 1) (t u : ℝ) :
    ∑ i, tchar k (t - mark i) = ∑ i, tchar k (u - mark i) := by
  by_cases h : k = 0
  · simp only [h, tchar_freq_zero]
  · simp only [sub_eq_add_neg, tchar_add, ← Finset.mul_sum, no_alias k h hb, mul_zero]

lemma sum_square (t u : ℝ) :
    ∑ i, raw (t - mark i) ^ 2 = ∑ i, raw (u - mark i) ^ 2 := by
  let s := band 1e-8
  let a (k) := amp 0 (tau k)
  let b (k l) := a k * a l / Rad^2
  have e (x) : ((raw x ^ 2 : ℝ) : ℂ) = ∑ k ∈ s, ∑ l ∈ s, b k l * tchar (k+l) x := by
    rw [Complex.ofReal_pow, raw_wave, wave, div_pow]
    rw [sq, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    rw [tchar_freq_add]
    unfold b a
    ring
  have j (x) :
      ((∑ i, raw (x - mark i) ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ s, ∑ l ∈ s, b k l * ∑ i, tchar (k+l) (x - mark i) := by
    simp only [Complex.ofReal_sum, e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  rw [← Complex.ofReal_inj, j, j]
  refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => ?_))
  have h : |tau (k+l)| ≤ 1 := by
    rw [tau_add]
    apply (abs_add_le ..).trans
    linarith only [mem.mp hk, mem.mp hl]
  rw [alias_const _ h t u]

lemma normal_sq (t) : normal^2 = ∑ i, raw (t - mark i) ^ 2 := by
  rw [normal, Real.sq_sqrt (by positivity), sum_square t 0]
  simp only [zero_sub]

/-- On short arcs, each cosine is large; counting just the plateau modes
gives a uniform lower bound. -/
lemma raw_lower {t} (h : |fold t| ≤ 1) : 1e-9 ≤ raw t := by
  rw [← periodic_fold raw_periodic t, raw_finite, le_div_iff₀ rad_pos]
  have c (k : ℤ) (hk : k ∈ band 1e-8) :
      (1:ℝ) / 2 ≤ Real.cos (tau k * fold t) := by
    have sq : (tau k * fold t)^2 ≤ 1^2 := by
      rw [sq_le_sq, abs_mul, abs_one]
      exact ((mul_le_of_le_one_right (abs_nonneg _) h).trans (mem.mp hk)).trans (by norm_num)
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    linarith only [sq]
  have sub : band 5e-9 ⊆ band 1e-8 :=
    fun _ hk => mem.mpr ((mem.mp hk).trans (by norm_num))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun k hk _ =>
    mul_nonneg (pro_nonneg _) (le_trans (by norm_num) (c k hk))))
  suffices h : 1e-9 * Rad ≤ ∑ _k ∈ band 5e-9, (1:ℝ) / 2 by
    apply h.trans (Finset.sum_le_sum _)
    intro k hk
    rw [pro_one (mem.mp hk), one_mul]
    exact c k (sub hk)
  rw [Finset.sum_const, nsmul_eq_mul, card (by norm_num)]
  have : (0 : ℝ) ≤ (⌊5e-9 * Rad⌋ : ℤ) := by
    have := rad_pos
    positivity
  linarith only [this, Int.lt_floor_add_one (5e-9 * Rad), rad_pos]

lemma normal_lower : 1e-9 ≤ normal := by
  have h : raw (0 - mark 0) ^ 2 ≤ normal^2 := by
    rw [normal_sq 0]
    exact Finset.single_le_sum (f := fun i => raw (0 - mark i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  rw [mark_zero, sub_zero, sq_le_sq,
    abs_of_nonneg (show 0 ≤ normal from Real.sqrt_nonneg _)] at h
  exact (raw_lower (t := 0) (by rw [fold_zero, abs_zero]; norm_num)).trans
    ((le_abs_self _).trans h)

lemma normal_pos : 0 < normal := lt_of_lt_of_le (by norm_num) normal_lower

public lemma film_smooth (i) : ContDiff ℝ ∞ (filmFn i) :=
  (raw_smooth.comp (contDiff_id.sub contDiff_const)).div_const _

public lemma film_periodic (i) : Function.Periodic (filmFn i) len := by
  intro t
  rw [filmFn, filmFn, add_sub_right_comm, raw_periodic (t - mark i)]

public lemma pane_partition (t) : ∑ i, paneFn i t = 1 := by
  simp only [paneFn, filmFn, div_pow]
  rw [← Finset.sum_div, ← normal_sq, div_self (pow_ne_zero _ normal_pos.ne')]

public lemma film_expansion (i) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), (∀ k ∈ s, |tau k| ≤ 1e-8) ∧
      ∀ t, (filmFn i t : ℂ) = ∑ k ∈ s, a k * tchar k t := by
  refine ⟨band 1e-8, fun k =>
    amp 0 (tau k) * tchar k (-mark i) / Rad / normal,
    fun _ h => mem.mp h, fun t => ?_⟩
  rw [filmFn, Complex.ofReal_div, raw_wave, wave, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_eq_add_neg, tchar_add]
  ring

public lemma pane_smooth (i) : ContDiff ℝ ∞ (paneFn i) := (film_smooth i).pow 2

public lemma pane_periodic (i) : Function.Periodic (paneFn i) len :=
  fun t => congrArg (· ^ 2) (film_periodic i t)

public lemma pane_shift (i j t) :
    paneFn i (t + (mark i - mark j)) = paneFn j t := by
  unfold paneFn filmFn
  rw [show t + (mark i - mark j) - mark i = t - mark j by ring]

open MeasureTheory

public lemma pane_integral (i s) :
    (∫ t in Set.Ioc s (s + len), paneFn i t) = paneStep := by
  have h (j) :
      (∫ t in s..s + len, paneFn j t) = ∫ t in s..s + len, paneFn i t := by
    rw [← funext (pane_shift i j), intervalIntegral.integral_comp_add_right,
      add_right_comm s len]
    exact (pane_periodic i).intervalIntegral_add_eq ..
  have g : (∫ t in s..s + len, ∑ j : Pane, paneFn j t) = len := by
    simp only [pane_partition, intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (pane_smooth j).continuous.intervalIntegrable ..),
    Finset.sum_congr rfl (fun j _ => h j), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right len_pos.le),
    paneStep, eq_div_iff paneCount_pos.ne', mul_comm]
  exact g

end

public lemma film_decay (n k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (i) (t),
      (1 + arc t (mark i)) ^ n * |iteratedDeriv k (filmFn i) t| ≤ C := by
  obtain ⟨C,h⟩ := raw_decay n k
  refine ⟨C / 1e-9, ?_⟩
  intro _ i t
  unfold filmFn
  rw [iteratedDeriv_div_const, iteratedDeriv_comp_sub_const]
  dsimp only
  rw [abs_div, abs_of_pos normal_pos, ← mul_div_assoc]
  apply le_trans (b := (1 + arc t (mark i))^n *
                        |iteratedDeriv k raw (t - mark i)| / 1e-9)
  · have := arc_nonneg t (mark i)
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) normal_lower
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [arc, sub_zero] using h (t - mark i)

lemma normal_upper [PaneAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period], normal ≤ C := by
  obtain ⟨A,ha⟩ := raw_decay 1 0
  obtain ⟨B,hb⟩ := sum_mark_decay
  refine ⟨Real.sqrt (A^2 * B) + 1, by positivity, ?_⟩
  intro _
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply Real.sqrt_le_sqrt
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb 0) (sq_nonneg A))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have a := arc_nonneg 0 (mark i)
  have p : (1 + arc 0 (mark i)) * |raw (-mark i)| ≤ A := by
    simpa only [pow_one, arc, sub_zero, zero_sub, iteratedDeriv_zero] using ha (-mark i)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm, ← sq_abs (raw _), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) p _

public lemma pane_lower [PaneAPI] :
    ∃ c > 0, ∀ [Period] {i} {t}, arc t (mark i) ≤ 1 → c ≤ paneFn i t := by
  obtain ⟨C,p,h⟩ := normal_upper
  refine ⟨(1e-9 / C)^2, by positivity, ?_⟩
  intro _ i t ht
  rw [paneFn, filmFn]
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1e-9) normal_pos h).trans
    (div_le_div_of_nonneg_right (raw_lower ht) normal_pos.le)

/-! ## Derivative estimates for panes and unions -/

def Rapid (F : [Period] → Pane → ℝ → ℝ) :=
  ∀ n k : ℕ, ∃ C : ℝ, ∀ [Period] (i : Pane) (t : ℝ),
    (1 + arc t (mark i)) ^ n * |iteratedDeriv k (F i) t| ≤ C

variable {F : [Period] → Pane → ℝ → ℝ}

lemma Rapid.square (h : Rapid F) (hc : ∀ [Period] i, ContDiff ℝ ∞ (F i)) :
    Rapid (fun i t => F i t ^ 2) := by
  choose C hb using h
  intro n k
  refine ⟨∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (C n j * C 0 (k-j)), ?_⟩
  intro _ i t
  have c := ((hc i).of_le (inf k).le).contDiffAt (x := t)
  let x j := iteratedDeriv j (F i) t
  let w := (1 + arc t (mark i)) ^ n
  have hw : 0 ≤ w := pow_nonneg (add_nonneg zero_le_one (arc_nonneg ..)) _
  simp only [sq]
  change w * |iteratedDeriv k (F i * F i) t| ≤ _
  rw [iteratedDeriv_mul c c]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hw)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h₁ : w * |x j| ≤ C n j := hb n j i t
  have h₂ : |x (k-j)| ≤ C 0 (k-j) := by simpa only [pow_zero, one_mul] using hb 0 (k-j) i t
  rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc, mul_left_comm, ← mul_assoc w]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (abs_nonneg _) ((mul_nonneg hw (abs_nonneg _)).trans h₁))
    (Nat.cast_nonneg _)

public lemma pane_decay (n k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (i) (t),
      (1 + arc t (mark i)) ^ n * |iteratedDeriv k (paneFn i) t| ≤ C :=
  Rapid.square film_decay film_smooth n k

public lemma continuous_arc [Period] (t) : Continuous (arc · t) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (arc_sub_arc_le ..).trans (arc_le ..)

variable [PaneAPI]

lemma window_rapid : Rapid window := by
  intro n k
  obtain ⟨C,h⟩ := window_est k
  refine ⟨2^n * |C|, ?_⟩
  intro _ i t
  rcases le_total (arc t (mark i)) 1 with a | a
  · exact mul_le_mul
      (pow_le_pow_left₀ (add_nonneg zero_le_one (arc_nonneg ..)) (by linarith only [a]) _)
      ((h i t).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  · have p : 3 / 4 < arc t (mark i) := by linarith only [a]
    have e : window i =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_arc _).continuousAt.eventually (lt_mem_nhds p)]
        with _ g using window_zero g.le
    rw [e.iteratedDeriv_eq, iteratedDeriv_const, ite_self, abs_zero, mul_zero]
    positivity

lemma tile_rapid : Rapid tileFn := window_rapid.square window_smooth

lemma Rapid.sum (h : Rapid F) (hc : ∀ [Period] i, ContDiff ℝ ∞ (F i)) (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (s : Finset Pane) (t : ℝ),
      |iteratedDeriv k (fun x => ∑ i ∈ s, F i x) t| ≤ C := by
  obtain ⟨B,b⟩ := h 2 k
  obtain ⟨A,a⟩ := sum_mark_decay
  refine ⟨A * |B|, ?_⟩
  intro _ s t
  rw [iteratedDeriv_fun_sum (fun i _ => ((hc i).of_le (inf k).le).contDiffAt)]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => abs_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (a t) (abs_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have := arc_nonneg t (mark i)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  exact (b i t).trans (le_abs_self _)

public lemma quilt_est (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (s) (t), |iteratedDeriv k (quiltFn s) t| ≤ C :=
  tile_rapid.sum (fun i => (window_smooth i).pow 2) k

public lemma tile_est (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (i) (t), |iteratedDeriv k (tileFn i) t| ≤ C := by
  simpa only [pow_zero, one_mul] using tile_rapid 0 k

public lemma mosaic_est (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] (s) (t), |iteratedDeriv k (mosaicFn s) t| ≤ C :=
  Rapid.sum pane_decay pane_smooth k

end WindowScalar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
