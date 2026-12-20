module
public import OAI.NumberTheory.BSD.C05.Wdot
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import OAI.NumberTheory.BSD.C05.Flags.More
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
For a flag on a product lattice whose score law is atomic, control moments
of conditional means. Compare score laws with those of central flags.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Reflections

open HeckeWeil.AR ShaFiniteness MeasureTheory

variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]
variable {M : ι → Type*} [∀ i, RankLat (M i)]

@[expose] public def cellMeans (x : F (LatPi M)) (i : ι) : ℝ :=
  len (WProd.get x i) / total (M i)

/-- A flag with a given atomic marginal score law. -/
public structure Atomic (w v : Λ → ℝ) (x : F (LatPi M)) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  tail (t : ℝ) : len (cut x t) = ∑ i, if t ≤ v i then w i else 0

namespace Atomic

variable {w v : Λ → ℝ} {x : F (LatPi M)}

private theorem marginal_eq (h : Atomic w v x) :
    displ 0 x = ∑ i, (w i).toNNReal • Measure.dirac (v i) := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal, tail_displ, h.tail, ENNReal.ofReal_sum_of_nonneg,
    Measure.finsetSum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : t ≤ v i <;> simp [e]
    rfl
  · intro i _
    split
    · exact h.nonneg _
    · exact le_rfl

private theorem split_eq (h : Atomic w v x) :
    ∑ i, displ 0 (WProd.get x i) = ∑ i, (w i).toNNReal • Measure.dirac (v i) := by
  simpa using (WProd.displ_get 0 x).symm.trans h.marginal_eq

private theorem integrable (h : Atomic w v x) (φ : ℝ → ℝ) (i : ι) :
    Integrable φ (displ 0 (WProd.get x i)) := by
  suffices Integrable φ (∑ i, displ 0 (WProd.get x i)) from
    integrable_finsetSum_measure.mp this _ (Finset.mem_univ _)
  rw [h.split_eq]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal

private theorem integral (h : Atomic w v x) (φ : ℝ → ℝ) :
    ∑ i, w i * φ (v i) = ∑ i, ∫ t, φ t ∂displ 0 (WProd.get x i) := by
  rw [← integral_finsetSum_measure (fun i _ => h.integrable φ i), h.split_eq,
    integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
      Real.coe_toNNReal _ (h.nonneg i), smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure_nnreal

public theorem moment (h : Atomic w v x) (hpos : ∀ i, 0 < total (M i)) (k : ℕ) :
    ∑ i, total (M i) * |cellMeans x i| ^ k ≤ ∑ i, w i * |v i| ^ k := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ k) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) k
  rw [h.integral (fun x => |x| ^ k)]
  refine Finset.sum_le_sum fun i _ => ?_
  have : NeZero (displ 0 (WProd.get x i)) := by
    refine ⟨fun e => (hpos i).ne ?_⟩
    have m : (displ 0 (WProd.get x i)).real Set.univ = rate (F (M i)) := displ_mass ..
    simpa [e, rate_F] using m
  have hj := hc.map_average_le (by fun_prop) isClosed_univ (by simp)
    (h.integrable (fun x => x) i) (h.integrable _ i)
  rw [average_eq, average_eq, displ_mean, displ_mass, rate_F, len_zero, sub_zero,
    smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul] at hj
  exact (le_inv_mul_iff₀ (hpos i)).mp hj

public theorem lip (h : Atomic w v x) (hone : total (LatPi M) = 1) (s : ι → ℝ)
    {φ : ℝ → ℝ} (hl : LipschitzWith 1 φ) :
    |∑ i, total (M i) * φ (s i) - ∑ i, w i * φ (v i)| ≤
      dist (LatPi.central s) x := by
  have hd := d1_le (LatPi.central s) x
  rw [rate_F, hone, Real.sqrt_one, one_mul, d1, WProd.gap_get, WProd.gap_get,
    ← Finset.sum_add_distrib] at hd
  rw [h.integral φ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans hd)
  rw [LatPi.get_central, show (⟨1,zero_lt_one⟩ : {r : ℝ // 0 < r}).val = 1 from rfl,
    one_mul, one_mul, ← d1]
  have e :
      (∫ _ : ℝ, φ (s i) ∂displ 0 (WProd.get x i)) = total (M i) * φ (s i) := by
    rw [integral_const, displ_mass, rate_F, smul_eq_mul]
  rw [← e, ← integral_sub (h.integrable _ _) (h.integrable _ _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← d1_shift _ _ (-s i), shift_anchor, add_neg_cancel, anchor_zero,
    ← displ_abs, displ_shift_right, integral_map (by fun_prop) (by fun_prop)]
  refine integral_mono (h.integrable _ _) (h.integrable _ _) fun t => ?_
  simpa [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm (s i), ← sub_eq_add_neg] using
    hl.dist_le_mul (s i) t

end Atomic

public theorem means_close (x : F (LatPi M)) (s : ι → ℝ) (hpos : ∀ i, 0 < total (M i)) :
    ∑ i, total (M i) * (cellMeans x i - s i)^2 ≤ dist (LatPi.central s) x ^ 2 := by
  rw [dist_comm, WProd.dist_sq_get]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [LatPi.get_central, show (⟨1,zero_lt_one⟩ : {r : ℝ // 0 < r}).val = 1 from rfl, one_mul]
  have h := (abs_sub_le_d1 (WProd.get x i) (anchor (s i))).trans (d1_le ..)
  rw [len_anchor, rate_F] at h
  apply le_of_mul_le_mul_left _ (hpos i)
  rw [← mul_assoc, ← sq, ← mul_pow, mul_sub, cellMeans,
    mul_div_cancel₀ _ (hpos i).ne']
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (hpos i).le] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

@[expose] public section

/-! ## Weighted moment arithmetic -/

def Moment (w : ι → ℝ) (k : ℕ) (C : ℝ) (f : ι → ℝ) : Prop :=
  ∑ i, w i * |f i| ^ k ≤ C ^ k

namespace Moment

variable {w : ι → ℝ} {k : ℕ} {C : ℝ} {f g : ι → ℝ}

theorem mono {D : ℝ} (hf : Moment w k C f) (hC : 0 ≤ C) (h : C ≤ D) :
    Moment w k D f := le_trans hf (pow_le_pow_left₀ hC h _)

theorem congr (hf : Moment w k C f) (h : ∀ i, f i = g i) : Moment w k C g :=
  (funext h) ▸ hf

theorem neg (hf : Moment w k C f) : Moment w k C (fun i => -f i) := by
  simpa only [Moment, abs_neg] using hf

theorem mid (hf : Moment w k C f) (hg : Moment w k C g) (hw : 0 ≤ w) :
    Moment w k C (fun i => (f i + g i)/2) := by
  unfold Moment at *
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ k) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) k
  calc
    _ ≤ ∑ i, w i * ((1/2) * |f i| ^ k + (1/2) * |g i| ^ k) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      dsimp only
      rw [show (f i + g i) / 2 = (1/2 : ℝ) • f i + (1/2 : ℝ) • g i by simp; ring]
      exact hc.2 trivial trivial (by norm_num) (by norm_num) (by norm_num)
    _ ≤ _ := by
      simp_rw [mul_add, mul_left_comm _ (1/2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith

theorem scale (hf : Moment w k C f) (t : ℝ) (ht : 0 ≤ t) :
    Moment w k (t*C) (fun i => t * f i) := by
  simp only [Moment, abs_mul, abs_of_nonneg ht, mul_pow, mul_left_comm _ (t^k),
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hf (pow_nonneg ht _)

theorem add (hf : Moment w k C f) (hg : Moment w k C g) (hw : 0 ≤ w) :
    Moment w k (2*C) (fun i => f i + g i) :=
  ((hf.mid hg hw).scale 2 (by norm_num)).congr fun _ => by ring

end Moment

/-! ## Tag matrix arithmetic -/

variable {J : Type*}

open Classical in
def axis (i : J) : J → ℝ := Pi.single i 1

def eval (A : ι → Herm J ℝ) [Finite J] (v : J → ℝ) (i : ι) : ℝ := (A i).quad v

def entry (A : ι → Herm J ℝ) (i j : J) (r : ι) : ℝ := A r i j

def polar (f : (J → ℝ) → ι → ℝ) (r : ι) : Herm J ℝ where
  mat := Matrix.of fun i j => (f (axis i + axis j) r - (f (axis i) r + f (axis j) r)) / 2
  herm := Matrix.ext fun i j => by simp [add_comm]

variable [Fintype J]
open scoped Matrix

omit [Fintype ι] in section

theorem norm_axis (i : J) : ‖axis i‖ = 1 := by classical simp [axis, Pi.norm_single]

theorem eval_axis (A : ι → Herm J ℝ) (i : J) :
    eval A (axis i) = entry A i i := by
  classical
  ext
  simp [eval, Herm.quad_eq, axis, entry]

theorem eval_pair (A : ι → Herm J ℝ) (i j : J) :
    eval A (axis i + axis j) =
      (entry A i i + entry A i j) + (entry A j i + entry A j j) := by
  classical
  ext
  simp [eval, Herm.quad_eq, axis, entry, add_dotProduct, dotProduct_add, Matrix.mulVec_add]
  ring

theorem entry_eq (A : ι → Herm J ℝ) (i j : J) (r : ι) :
    entry A i j r =
      (eval A (axis i + axis j) r - (eval A (axis i) r + eval A (axis j) r)) / 2 := by
  rw [eval_pair, eval_axis, eval_axis]
  simp only [Pi.add_apply, entry]
  rw [(A r).symm j i]; ring

theorem eval_eq (A : ι → Herm J ℝ) (v : J → ℝ) :
    eval A v = ∑ i, ∑ j, (v i * v j) • entry A i j := by
  funext r
  simp only [eval, Herm.quad_eq, star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end

/-- Matrix reconstructed from stepward score means. -/
def restore (x : (J → ℝ) → F (LatPi M)) : ι → Herm J ℝ :=
  polar fun v => cellMeans (x v)

/-- Entry moments stay controlled. -/
theorem moment_restore (hpos : ∀ i, 0 < total (M i))
    {w : Λ → ℝ} {C : Λ → Herm J ℝ} {x : (J → ℝ) → F (LatPi M)}
    (h : ∀ v, Atomic w (eval C v) (x v))
    {k : ℕ} {K : ℝ} (hK : 0 ≤ K) (hC : ∀ i j, Moment w k K (entry C i j)) (i j) :
    Moment (fun r => total (M r)) k (4*K) (entry (restore x) i j) := by
  let m := fun r => total (M r)
  have hm : 0 ≤ m := fun r => (hpos r).le
  have hw : 0 ≤ w := (h 0).nonneg
  have aux (v D) (hv : Moment w k D (eval C v)) :
      Moment m k D (cellMeans (x v)) :=
    ((h v).moment hpos k).trans hv
  have diag (i) := aux (axis i) K (by rw [eval_axis]; exact hC ..)
  have off := aux (axis i + axis j) (4*K) (by
    rw [eval_pair, show 4*K = 2*(2*K) by ring]
    exact ((hC ..).add (hC ..) hw).add ((hC ..).add (hC ..) hw) hw)
  exact off.mid (((diag i).add (diag j) hm).neg.mono (by positivity) (by linarith)) hm

/-- Small correction on bounded vectors when the flags already
approximate the central readings of an initial matrix tag. -/
theorem restore_close (hpos : ∀ i, 0 < total (M i))
    {x : (J → ℝ) → F (LatPi M)} {A : ι → Herm J ℝ}
    {δ : ℝ} (hd : ∀ v, ‖v‖ ≤ 2 → dist (LatPi.central (eval A v)) (x v) ≤ δ)
    {v : J → ℝ} {R : ℝ} (hv : ‖v‖ ≤ R) :
    wnorm (fun r => total (M r)) (eval (restore x) v - eval A v) ≤
      ((Fintype.card J : ℝ)^2 * R^2 * (3/2)) * δ := by
  let m := fun r => total (M r)
  have hm : 0 ≤ m := fun r => (hpos r).le
  let f v := cellMeans (x v) - eval A v
  have hf (v) (hv : ‖v‖ ≤ 2) : wnorm m (f v) ≤ δ := by
    refine le_trans ?_ (hd v hv)
    apply le_of_sq_le_sq _ dist_nonneg
    rw [wnorm_sq_eq_sum hm]
    exact means_close _ _ hpos
  have hf' (i) := hf (axis i) (by rw [norm_axis]; norm_num)
  have he (i j) : wnorm m (entry (restore x) i j - entry A i j) ≤ 3/2 * δ := by
    rw [show entry (restore x) i j - entry A i j =
      (1/2 : ℝ) • (f (axis i + axis j) - (f (axis i) + f (axis j))) by
        funext r
        rw [Pi.sub_apply, entry_eq A]
        simp only [entry, restore, polar, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply,
          Pi.add_apply, f, smul_eq_mul]
        ring]
    rw [wnorm_smul hm]
    calc
      _ ≤ |(1/2 : ℝ)| * (δ + (δ+δ)) := by
        refine mul_le_mul_of_nonneg_left ((wnorm_sub_le hm ..).trans ?_) (abs_nonneg _)
        exact add_le_add (hf _ ((norm_add_le ..).trans (by simp [norm_axis]; norm_num)))
          ((wnorm_add_le hm ..).trans (add_le_add (hf' i) (hf' j)))
      _ = _ := by norm_num; ring
  have vv (i) : |v i| ≤ R := (norm_le_pi_norm v i).trans hv
  simp_rw [eval_eq, ← Finset.sum_sub_distrib, ← smul_sub]
  calc
    _ ≤ ∑ _i : J, ∑ _j : J, (R^2 * (3/2 * δ)) := by
      refine (wnorm_sum_le hm ..).trans (Finset.sum_le_sum fun i _ =>
        (wnorm_sum_le hm ..).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [wnorm_smul hm, abs_mul]
      refine mul_le_mul ?_ (he i j) (wnorm_nonneg ..) (sq_nonneg _)
      rw [sq]
      exact mul_le_mul (vv i) (vv j) (abs_nonneg _) ((abs_nonneg _).trans (vv i))
    _ = _ := by simp; ring

/-! ## Tag and mass perturbations -/

section

variable {m m' : ι → ℝ}

theorem norm_plus (hm : 0 ≤ m) (f f' : ι → ℝ) :
    wnorm m f' ≤ wnorm m f + wnorm m (f' - f) := by
  simpa using wnorm_add_le hm f (f' - f)

theorem sum_abs_mul (hm : 0 ≤ m) (f g : ι → ℝ) :
    ∑ i, m i * |f i| * |g i| ≤ wnorm m f * wnorm m g := by
  simpa only [wnorm, wdot_self, sq_abs] using!
    wdot_le hm (fun i => |f i|) (fun i => |g i|)

theorem sum_abs_le (hm : 0 ≤ m) (hu : ∑ i, m i = 1) (f : ι → ℝ) :
    ∑ i, m i * |f i| ≤ wnorm m f := by
  simpa [wnorm, wdot, hu] using sum_abs_mul hm f (fun _ => 1)

structure Reweight (m m' : ι → ℝ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ m
  unit : ∑ i, m i = 1
  range : 0 ≤ ρ ∧ ρ ≤ 1
  rel (i) : |m' i - m i| ≤ ρ * m i

namespace Reweight
variable {ρ : ℝ}

theorem small (h : Reweight m m' ρ) (i) : |m' i| ≤ 2 * m i := by
  have := abs_sub_le (m' i) (m i) 0
  rw [sub_zero, sub_zero, abs_of_nonneg (h.nonneg i)] at this
  linarith [h.rel i, mul_le_mul_of_nonneg_right h.range.2 (h.nonneg i)]

theorem moment (h : Reweight m m' ρ) {k : ℕ} (hk : 1 ≤ k)
    {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Moment m k C f) :
    Moment m' k (2*C) f :=
  calc
    _ ≤ 2 * ∑ i, m i * |f i| ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h.small i)) (by positivity)
    _ ≤ 2 * C^k := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (pow_nonneg hC _)

theorem lip (h : Reweight m m' ρ)
    {φ : ℝ → ℝ} (hl : LipschitzWith 1 φ) (f f' : ι → ℝ) :
    ∑ i, |m' i * φ (f' i) - m i * φ (f i)| ≤
      2 * wnorm m (f' - f) + ρ * (wnorm m f + |φ 0|) := by
  calc
    _ ≤ ∑ i, (2 * (m i * |(f'-f) i|) + ρ * (m i * (|f i| + |φ 0|))) := by
      refine Finset.sum_le_sum fun i _ =>
        (abs_sub_le _ (m' i * φ (f i)) _).trans (add_le_add ?_ ?_)
      · rw [← mul_sub, abs_mul, ← mul_assoc]
        refine mul_le_mul (h.small i) ?_ (abs_nonneg _) (mul_nonneg (by norm_num) (h.nonneg i))
        simpa [Real.dist_eq] using hl.dist_le_mul (f' i) (f i)
      · rw [← sub_mul, abs_mul, ← mul_assoc]
        refine mul_le_mul (h.rel i) ?_ (abs_nonneg _) (mul_nonneg h.range.1 (h.nonneg i))
        have e : |φ (f i) - φ 0| ≤ |f i| := by simpa [Real.dist_eq] using hl.dist_le_mul (f i) 0
        simpa using (abs_sub_le (φ (f i)) (φ 0) 0).trans (add_le_add e le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [mul_add (m _), Finset.sum_add_distrib, ← Finset.sum_mul _ m, h.unit, one_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sum_abs_le h.nonneg h.unit _) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add (sum_abs_le h.nonneg h.unit _) le_rfl) h.range.1)

theorem dot_mass (h : Reweight m m' ρ) (f g : ι → ℝ) :
    |wdot m' f g - wdot m f g| ≤ ρ * (wnorm m f * wnorm m g) := by
  unfold wdot
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_mul h.nonneg f g) h.range.1)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.rel i) (abs_nonneg _))
    (abs_nonneg _)

theorem dot (h : Reweight m m' ρ) (f g f' g' : ι → ℝ) :
    |wdot m' f' g' - wdot m f g| ≤
      let B := wnorm m f + wnorm m (f'-f)
      let C := wnorm m g + wnorm m (g'-g)
      ρ * (B * C) + (wnorm m (f'-f) * C + wnorm m f * wnorm m (g'-g)) := by
  dsimp only
  refine (abs_sub_le _ (wdot m f' g') _).trans (add_le_add ?_ ?_)
  · exact (h.dot_mass ..).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_plus h.nonneg ..) (norm_plus h.nonneg ..)
       (wnorm_nonneg ..) (add_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..))) h.range.1)
  · refine (abs_sub_le _ (wdot m f g') _).trans ?_
    rw [← wdot_sub_left, ← wdot_sub_right]
    exact add_le_add ((abs_wdot_le h.nonneg ..).trans (mul_le_mul_of_nonneg_left
      (norm_plus h.nonneg ..) (wnorm_nonneg ..))) (abs_wdot_le h.nonneg ..)

end Reweight

end

end
end OAI.NumberTheory.BSD.C05.Reflections
