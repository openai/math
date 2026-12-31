module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsLamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The mixed norm estimates for rapidly decaying kernels

A kernel at frequency p is dominated, up to its budget cost, by a
product of sub-Markov kernels in space and time. They are bounded
respectively by p³ and p. The mixed norm estimates are versions of
the Schur test. Bound the pointwise square of the output by product
averages of the square of the input, then integrate or take suprema
in space and time. See `Readings` for two estimates using L² on input
spatial slices and one using sup norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Lighting

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open Ultra Micro RM MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

theorem lp_sq {f : X → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num)
    hf.aestronglyMeasurable
  norm_num [← one_div, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem int_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x => f x ^ 2) μ := by
  have h : MemLp f (↑(2 : ℕ)) μ := by simpa using hf
  simpa using h.integrable_norm_pow (by decide)

end

/-! ### Sub-Markov kernels -/

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure Pump (μ : Measure X) (u : ℝ) (k : X → X → ℝ) : Prop where
  cost : 0 ≤ u
  meas : Measurable (Function.uncurry k)
  nn (x y) : 0 ≤ k x y
  cap (x y) : k x y ≤ u
  symm (x y) : k x y = k y x
  one (x) : (∫ y, k x y ∂μ) ≤ 1

def av (μ : Measure X) (k : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, k x y * f y ∂μ

namespace Pump

variable {μ : Measure X} {ν : Measure Y}
  {u : ℝ} {k : X → X → ℝ} (p : Pump μ u k)
include p

theorem int {a b : Y → X} (ha : Measurable a) (hb : Measurable b) {f : Y → ℝ}
    (hf : Integrable f ν) :
    Integrable (fun y => k (a y) (b y) * f y) ν := by
  refine hf.bdd_mul (c := u) (p.meas.comp (ha.prodMk hb)).aestronglyMeasurable (.of_forall ?_)
  intro y
  rw [Real.norm_of_nonneg (p.nn ..)]
  exact p.cap ..

variable {f g : X → ℝ}

theorem nn_av (hf : ∀ y, 0 ≤ f y) (x : X) : 0 ≤ av μ k f x :=
  integral_nonneg fun _ => mul_nonneg (p.nn ..) (hf _)

theorem av_mono (hf : ∀ y, 0 ≤ f y) (hg : Integrable g μ)
    (h : ∀ y, f y ≤ g y) (x : X) : av μ k f x ≤ av μ k g x :=
  integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (p.nn ..) (hf _))
    (p.int measurable_const measurable_id' hg)
    (.of_forall fun y => mul_le_mul_of_nonneg_left (h y) (p.nn ..))

theorem point (hf : Integrable f μ) (hf0 : ∀ y, 0 ≤ f y) (x : X) :
    av μ k f x ≤ u * ∫ y, f y ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (p.nn ..) (hf0 _))
    (hf.const_mul _) (.of_forall fun y =>
      mul_le_mul_of_nonneg_right (p.cap ..) (hf0 _))

variable [IsFiniteMeasure μ]

theorem le (hf : ∀ y, 0 ≤ f y) {C} (h : ∀ y, f y ≤ C) (x : X) :
    av μ k f x ≤ C := by
  refine (p.av_mono hf (integrable_const C) h x).trans ?_
  rw [av, integral_mul_const]
  exact mul_le_of_le_one_left ((hf x).trans (h x)) (p.one x)

theorem joint (hf : Integrable f μ) :
    Integrable (fun x => k x.1 x.2 * f x.2) (μ.prod μ) :=
  p.int measurable_fst measurable_snd (hf.comp_snd μ)

theorem mass {B : ℝ} (hf : Integrable f μ) (hf0 : ∀ y, 0 ≤ f y)
    (hg : ∀ y, 0 ≤ g y) (hB : 0 ≤ B) (h : ∀ x, g x ≤ B * av μ k f x) :
    (∫ x, g x ∂μ) ≤ B * ∫ y, f y ∂μ := by
  refine (integral_mono_of_nonneg (.of_forall hg)
    ((p.joint hf).integral_prod_left.const_mul B) (.of_forall h)).trans ?_
  rw [integral_const_mul, ← integral_prod _ (p.joint hf),
    integral_prod_symm _ (p.joint hf)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (p.joint hf).integral_prod_right hf ?_) hB
  intro y
  simp only [p.symm _ y, integral_mul_const]
  exact mul_le_of_le_one_left (hf0 _) (p.one y)

theorem prod [IsFiniteMeasure ν] {v l} (q : Pump ν v l) :
    Pump (μ.prod ν) (u * v) (fun x y => k x.1 y.1 * l x.2 y.2) where
  cost := mul_nonneg p.cost q.cost
  meas := (p.meas.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (q.meas.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  nn _ _ := mul_nonneg (p.nn ..) (q.nn ..)
  cap _ _ := mul_le_mul (p.cap ..) (q.cap ..) (q.nn ..) p.cost
  symm x y := by rw [p.symm, q.symm]
  one x := by
    rw [integral_prod_mul]
    exact (mul_le_of_le_one_left (integral_nonneg (q.nn _)) (p.one _)).trans (q.one _)

/-- Jensen's inequality, quadratic case. -/
theorem sq (hf : MemLp f 2 μ) (x : X) :
    av μ k f x ^ 2 ≤ av μ k (fun y => f y ^ 2) x := by
  let a := av μ k f x
  have hi := p.int measurable_const measurable_id' (hf.integrable (by norm_num)) (a := fun _ => x)
  have h : 2 * a * a - a ^ 2 ≤ av μ k (fun y => f y ^ 2) x := calc
    _ ≤ 2 * a * a - (∫ y, k x y * a ^ 2 ∂μ) := by
      rw [integral_mul_const]
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg _) (p.one x)
    _ ≤ _ := by
      conv_lhs => lhs; rhs; unfold a av
      rw [← integral_const_mul, ← integral_sub (hi.const_mul _)
        (p.int measurable_const measurable_id' (integrable_const _))]
      refine integral_mono ((hi.const_mul _).sub
        (p.int measurable_const measurable_id' (integrable_const _)))
        (p.int measurable_const measurable_id' (int_sq hf)) ?_
      intro y
      dsimp
      linear_combination mul_nonneg (p.nn x y) (sq_nonneg (a - f y))
  rwa [show 2 * a * a - a ^ 2 = a ^ 2 by ring] at h

end Pump

end

/-! ### Energy densities -/

variable {I J : Type} [Fintype I] [Fintype J]

theorem mulVec_bound (M : Matrix J I ℂ) (v : Arr I) :
    ‖M *ᵥ v‖ ≤ Fintype.card I * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), mul_assoc]
  intro j
  have h (i : I) : ‖M j i * v i‖ ≤ ‖M‖ * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul M.norm_entry_le_entrywise_sup_norm
      (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
  simpa using! norm_sum_le_of_le Finset.univ (fun i _ => h i)

section RealFields

variable [Period] {x : CField I}

def energy (x : CField I) (z : ESU) : ℝ := ‖toFn x z‖ ^ 2
def layer (x : CField I) (t : ℝ) : ℝ := ∫ q, energy x (t, q) ∂area3
def peak (x : CField I) (t : ℝ) : ℝ := brink x t ^ 2

theorem energy_nn (x : CField I) (z) : 0 ≤ energy x z := sq_nonneg _
theorem layer_nn (x : CField I) (t) : 0 ≤ layer x t := integral_nonneg fun _ => energy_nn ..
theorem peak_nn (x : CField I) (t) : 0 ≤ peak x t := sq_nonneg _

theorem energy_le (hx : Lit x) (t q) : energy x (t, q) ≤ peak x t :=
  pow_le_pow_left₀ (norm_nonneg _) (hx.le_brink t q) _

theorem peak_le (hx : Lit x) {t A} (h : ∀ q, energy x (t, q) ≤ A) :
    peak x t ≤ A := by
  have ha := (energy_nn ..).trans (h 1)
  apply (Real.le_sqrt (hx.brink_nonneg t) ha).mp
  exact ciSup_le fun q => (Real.le_sqrt (norm_nonneg _) ha).mpr (h q)

theorem peak_tot [TimeAPI] (hx : Lit x) :
    (∫ t, peak x t ∂timeVol) = edgeNorm x ^ 2 := by
  rw [edgeNorm, lp_sq hx.brink_lp]
  simp [peak]

section
variable [BaseAPI]

theorem e_int (hx : Fits 1 x) :
    Integrable (energy x) (timeVol.prod area3) :=
  int_sq (CRep.to_fn hx).memLp.norm

theorem layer_int (hx : Fits 1 x) :
    Integrable (layer x) timeVol :=
  (e_int hx).integral_prod_left

theorem layer_tot (hx : Fits 1 x) :
    (∫ t, layer x t ∂timeVol) ≤ wnorm 1 x ^ 2 := by
  have r := CRep.to_fn hx
  have h := lpNorm_le_wnorm_coeff r.memLp
  rw [r.coeff_eq] at h
  simp only [layer]
  rw [← integral_prod _ (e_int hx)]
  change (∫ z, ‖toFn x z‖ ^ 2 ∂cylVol) ≤ _
  rw [← lp_sq r.memLp]
  exact pow_le_pow_left₀ lpNorm_nonneg h _

variable [TimeAPI]

theorem layer_hi (hx : Lit x) (t) :
    layer x t ≤ wnorm 1 (atTime x t) ^ 2 := by
  have r := hx.slice t
  have h := lpNorm_le_wnorm_scoeff r.memLp
  rw [r.coeff_eq] at h
  have k := pow_le_pow_left₀ lpNorm_nonneg h 2
  rw [lp_sq r.memLp] at k
  exact k

theorem layer_lo (hx : Lit x) (t) :
    wnorm 1 (atTime x t) ^ 2 ≤ Fintype.card I * layer x t := by
  have r := hx.slice t
  have h := wnorm_scoeff_le r.memLp
  rw [r.coeff_eq] at h
  have k := pow_le_pow_left₀ (wnorm_nonneg ..) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), lp_sq r.memLp] at k
  exact k

end

/-! ### Schur test -/

structure Readings (O : COp I J) (p C : ℝ) (T : ℝ → ℝ → ℝ) : Prop where
  time : Pump timeVol p T
  lit {x : CField I} (hx : Fits 1 x) : Lit (O x)
  slice {x : CField I} (hx : Fits 1 x) (t) :
    layer (O x) t ≤ C ^ 2 * av timeVol T (layer x) t
  point {x : CField I} (hx : Fits 1 x) (t) :
    peak (O x) t ≤ C ^ 2 * p ^ 3 * av timeVol T (layer x) t
  edge {x : CField I} (hx : Lit x) (t) :
    peak (O x) t ≤ C ^ 2 * av timeVol T (peak x) t

theorem lit [KernelAPI.Regular] {O : COp I J} (r : RegularKernel .cyl O)
    (hx : Fits 1 x) : Lit (O x) :=
  ⟨(r.exists_mbd.choose_spec.ap hx.self).fits, r.toFn_continuous hx⟩

variable {O : COp I J} {p C : ℝ} {T : ℝ → ℝ → ℝ} {S : S3 → S3 → ℝ}

def warm (T : ℝ → ℝ → ℝ) (x : CField I) (t : ℝ) (q : S3) : ℝ :=
  av timeVol T (fun s => energy x (s, q)) t

theorem warm_nn (tK : Pump timeVol p T) (x : CField I) (t q) :
    0 ≤ warm T x t q := tK.nn_av (fun _ => energy_nn ..) t

section

variable [BaseAPI] (tK : Pump timeVol p T)
include tK

theorem warm_int (hx : Fits 1 x) (t) :
    Integrable (warm T x t) area3 :=
  (tK.int measurable_const measurable_fst (e_int hx)).integral_prod_right

theorem warm_eq (hx : Fits 1 x) (t) :
    (∫ q, warm T x t q ∂area3) = av timeVol T (layer x) t := by
  have hi := tK.int (measurable_const (a := t)) measurable_fst (e_int hx)
  refine (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_)
  simp only [integral_const_mul, av, layer]

variable [KernelAPI.Regular]
  (sK : Pump area3 (p ^ 3) S) (r : RegularKernel .cyl O)
  (h : ∀ z y : ESU, Fintype.card I * ‖kernel .cyl O z y‖ ≤
    C * (T z.1 y.1 * S z.2 y.2))

include sK r h

theorem send (hx : Fits 1 x) (t q) :
    energy (O x) (t, q) ≤ C ^ 2 * av area3 S (warm T x t) q := by
  let μ := timeVol.prod area3
  let k (z y : ESU) := T z.1 y.1 * S z.2 y.2
  let f (y : ESU) := ‖toFn x y‖
  have hf : MemLp f 2 μ := (CRep.to_fn hx).memLp.norm
  have K : Pump μ (p * p ^ 3) k := tK.prod sK
  have g : ‖toFn (O x) (t, q)‖ ≤ C * av μ k f (t, q) := by
    have e : toFn (O x) (t, q) =
        ∫ y, kernel .cyl O (t, q) y *ᵥ toFn x y ∂μ := r.eval hx _
    rw [e, av, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((K.int measurable_const measurable_id' (hf.integrable (by norm_num))).const_mul C)
      (.of_forall fun y => ?_)
    rw [← mul_assoc]
    exact (mulVec_bound ..).trans (mul_le_mul_of_nonneg_right (h _ y) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) g 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((K.sq hf _).trans_eq ?_) (sq_nonneg _)
  have hi := K.int (measurable_const (a := (t, q))) measurable_id' (e_int hx)
  refine (integral_prod_symm _ hi).trans ?_
  simp only [k, mul_assoc, mul_left_comm (T t _), integral_const_mul, av, warm]

theorem readings [TimeAPI] : Readings O p C T where
  time := tK
  lit := lit r
  slice hx t := by
    rw [← warm_eq tK hx]
    exact sK.mass (warm_int tK hx _) (warm_nn tK _ _)
      (fun _ => energy_nn ..) (sq_nonneg _) (send tK sK r h hx t)
  point hx t := by
    refine peak_le (lit r hx) (fun q => (send tK sK r h hx t q).trans ?_)
    rw [← warm_eq tK hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sK.point (warm_int tK hx _) (warm_nn tK _ _) q)
      (sq_nonneg _)
  edge hx t := by
    refine peak_le (lit r hx.fits) (fun q => (send tK sK r h hx.fits t q).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (sK.le (warm_nn tK _ _) (fun v => ?_) q) (sq_nonneg _)
    exact tK.av_mono (fun _ => energy_nn ..) (int_sq hx.brink_lp)
      (fun s => energy_le hx s v) t

end

end RealFields

/-! ### The estimates, with budget costs -/

section

variable {b : Budget}

/-- To prove a bound it's enough to bound the square. Here the
right-hand side may need rearranging. -/
theorem by_sq {x y z : Hy ℝ} (h : x ^ 2 ≲[b] z) (e : Ev (z = y ^ 2)) :
    x ≲[b] y := by
  have g := h.trans (.of_ev_eq e)
  simp only [sq] at g
  exact of_not_not fun j => Budget.StrictBound.mul j j g

theorem half {p : ℝ} (hp : 0 ≤ p) : (p ^ (0.5 : ℝ)) ^ 2 = p := by
  rw [← Real.rpow_mul_natCast hp]; norm_num
theorem three {p : ℝ} (hp : 0 ≤ p) : (p ^ (1.5 : ℝ)) ^ 2 = p ^ 3 := by
  rw [← Real.rpow_mul_natCast hp]; norm_num

theorem uniform {α : Type} [Nonempty α] {f : Hy (α → ℝ)} {Y : Hy ℝ}
    (h : ∀ x : Hy α, f x ≲[b] Y) :
    ∃ C : Hy ℝ, (C ≲[b] Y) ∧ Ev (∀ x, f x ≤ C) := by
  obtain ⟨D, hD, -, hu⟩ := b.uniform (fun _ => True) f (fun _ => Y) (fun x _ => h x)
  exact ⟨D * |Y|, (b.bound_one.mpr hD).mul_left (.abs .rfl),
    hu.mono fun g x => (le_abs_self _).trans (g x trivial)⟩

variable [HPeriod] {p C A X Y : Hy ℝ} {O : Hy (COp I J)}
  {T : Hy (ℝ → ℝ → ℝ)}
  (r : Ev (Readings O p C T)) (cost : C ≲[b] A)
  {x : Hy (CField I)}

include r

theorem lit' (hx : Ev (Fits 1 x)) : Ev (Lit (O x)) := by
  filter_upwards [r, hx] with _ s h; exact s.lit h

theorem pnn : Ev (0 ≤ p) := r.mono fun h => h.time.cost

theorem av_of_slice [BaseAPI] [TimeAPI] (hx : Ev (Lit x))
    (h : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[b] X) (t : Hy ℝ) :
    av timeVol T (layer x) t ≲[b] X ^ 2 := by
  obtain ⟨D, hD, g⟩ := uniform (f := fun t => wnorm 1 (atTime x t)) h
  refine .trans (.of_le (r.mono fun s => s.time.nn_av (layer_nn x) _) ?_) (hD.pow 2)
  filter_upwards [r, g, hx] with _ s j l
  exact s.time.le (layer_nn x) (fun v => (layer_hi l v).trans
    (pow_le_pow_left₀ (wnorm_nonneg ..) (j v) _)) _

theorem av_of_l2 [BaseAPI] (hx : Ev (Fits 1 x)) (h : wnorm 1 x ≲[b] X) (t : Hy ℝ) :
    av timeVol T (layer x) t ≲[b] p * X ^ 2 := by
  refine .trans (.of_le (r.mono fun s => s.time.nn_av (layer_nn x) _) ?_) (.mul .rfl (h.pow 2))
  filter_upwards [r, hx] with _ s j
  exact (s.time.point (layer_int j) (layer_nn x) t).trans
    (mul_le_mul_of_nonneg_left (layer_tot j) s.time.cost)

include cost

theorem slice_av [BaseAPI] [TimeAPI] (hx : Ev (Fits 1 x)) {t : Hy ℝ}
    (h : av timeVol T (layer x) t ≲[b] Y) :
    wnorm 1 (atTime (O x) t) ^ 2 ≲[b] A ^ 2 * Y := by
  refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_)
    (.mul_left (.const (Fintype.card J)) ((cost.pow 2).mul h))
  filter_upwards [r, hx] with _ s j
  exact (layer_lo (s.lit j) t).trans
    (mul_le_mul_of_nonneg_left (s.slice j t) (Nat.cast_nonneg _))

theorem point_av (hx : Ev (Fits 1 x)) (z : Hy ESU)
    (h : av timeVol T (layer x) z.1 ≲[b] Y) :
    ‖toFn (O x) z‖ ^ 2 ≲[b] A ^ 2 * p ^ 3 * Y := by
  refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_) (((cost.pow 2).mul .rfl).mul h)
  filter_upwards [r, hx] with _ s j
  exact (energy_le (s.lit j) z.1 z.2).trans (s.point j z.1)

theorem point_self (hx : Ev (Lit x)) (h : ∀ w : Hy ESU, ‖toFn x w‖ ≲[b] X) (z : Hy ESU) :
    ‖toFn (O x) z‖ ≲[b] A * X := by
  obtain ⟨D, hD, g⟩ := uniform (f := fun w => ‖toFn x w‖) h
  refine by_sq (.trans (.of_le (.of_forall (sq_nonneg _)) ?_)
    ((cost.pow 2).mul (hD.pow 2))) (.of_forall (mul_pow ..).symm)
  filter_upwards [r, hx, g] with _ s j k
  refine (energy_le (s.lit j.fits) z.1 z.2).trans ((s.edge j z.1).trans ?_)
  refine mul_le_mul_of_nonneg_left (s.time.le (peak_nn x) ?_ z.1) (sq_nonneg _)
  exact fun t => peak_le j fun q => pow_le_pow_left₀ (norm_nonneg _) (k (t, q)) _

variable [TimeAPI]

theorem edge_self (hx : Ev (Lit x)) (h : edgeNorm x ≲[b] X) :
    edgeNorm (O x) ≲[b] A * X := by
  refine by_sq (.trans (.of_le (.of_forall (sq_nonneg _)) ?_)
    ((cost.pow 2).mul (h.pow 2))) (.of_forall (mul_pow ..).symm)
  filter_upwards [r, hx] with _ s j
  rw [← peak_tot (s.lit j.fits), ← peak_tot j]
  exact s.time.mass (int_sq j.brink_lp) (peak_nn x) (peak_nn _) (sq_nonneg _) (s.edge j)

variable [BaseAPI]

theorem edge_l2 (hx : Ev (Fits 1 x)) (h : wnorm 1 x ≲[b] X) :
    edgeNorm (O x) ≲[b] p ^ (1.5 : ℝ) * A * X := by
  refine by_sq (z := A ^ 2 * p ^ 3 * X ^ 2) ?_ ?_
  · refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_)
      (((cost.pow 2).mul .rfl).mul (h.pow 2))
    filter_upwards [r, hx] with _ s j
    rw [← peak_tot (s.lit j)]
    have hn := mul_nonneg (sq_nonneg C) (pow_nonneg s.time.cost 3)
    exact (s.time.mass (layer_int j) (layer_nn x) (peak_nn _) hn (s.point j)).trans
      (mul_le_mul_of_nonneg_left (layer_tot j) hn)
  · filter_upwards [pnn r] with _ h
    rw [mul_pow, mul_pow (_ ^ (1.5 : ℝ)), three h]; ring

theorem lamp (l : OMB b 1 1 O A) : Lamp b A p O where
  lit := lit' r
  of_l2 hx h := {
    lit := lit' r hx
    l2 := (l.ap (RBall.iff.mpr ⟨hx, h⟩)).norm
    slice t := by
      refine by_sq (slice_av r cost hx (av_of_l2 r hx h t)) ?_
      filter_upwards [pnn r] with _ hp
      rw [mul_pow, mul_pow (_ ^ (0.5 : ℝ)), half hp]; ring
    edge := edge_l2 r cost hx h
    point z := by
      refine by_sq (point_av r cost hx z (av_of_l2 r hx h _)) (.of_forall ?_)
      intro; ring
  }
  slice hx h t := by_sq
    (slice_av r cost (hx.mono fun j => j.fits) (av_of_slice r hx h t))
    (.of_forall (mul_pow ..).symm)
  edge := edge_self r cost
  point_of_slice hx h z := by
    refine by_sq (point_av r cost (hx.mono fun j => j.fits) z (av_of_slice r hx h _)) ?_
    filter_upwards [pnn r] with _ hp
    rw [mul_pow, mul_pow (_ ^ (1.5 : ℝ)), three hp]; ring
  point := point_self r cost

end

/-! ### The two majorants -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem normalize {p u D : ℝ} {n : ℕ} {d : X → X → ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hd : Measurable (Function.uncurry d))
    (hn : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x) (hD : 1 ≤ D)
    (h : ∀ x, (∫ y, u / (1 + p * d x y) ^ n ∂μ) ≤ D) :
    Pump μ u (fun x y => u / (1 + p * d x y) ^ n / D) where
  cost := hu
  meas := (measurable_const.div
    ((measurable_const.add (measurable_const.mul hd)).pow_const n)).div_const D
  nn x y := by have := hn x y; positivity
  cap x y := by
    rw [div_div]
    exact div_le_self hu (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hp (hn x y)))) hD)
  symm x y := by rw [hs]
  one x := by rw [integral_div]; exact (div_le_one (by positivity)).mpr (h x)
end

def decay (y : ℝ) := ((1 + |y|) ^ 2)⁻¹
def bound := max 1 (∫ y, decay y)

theorem bound_one : 1 ≤ bound := le_max_left ..

theorem decay_int : Integrable decay volume := by
  have h := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by simp)
  convert h using 1
  ext y; rw [Real.rpow_neg (by positivity)]; norm_num [decay]

section
open RM.Period
variable [Period]

theorem arc_cont : Continuous (Function.uncurry arc) := by
  have h : LipschitzWith 1 (fun t => arc t 0) := by
    refine .of_dist_le_mul fun t s => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact (arc_sub_arc_le ..).trans (arc_le ..)
  simpa only [Function.comp_def, arc, sub_zero] using!
    (h.continuous.comp (continuous_fst.sub continuous_snd))

def tk (p : ℝ) (t s : ℝ) : ℝ := p / (1 + p * arc t s) ^ 2 / bound

theorem tp [TimeAPI] {p : ℝ} (hp : 0 ≤ p) : Pump timeVol p (tk p) := by
  refine normalize hp hp arc_cont.measurable arc_nonneg arc_comm bound_one fun t => ?_
  let f s := p / (1 + p * arc t s) ^ 2
  have h : Continuous f := by
    refine continuous_const.div ((continuous_const.add
      (continuous_const.mul (arc_cont.comp (continuous_const.prodMk continuous_id)))).pow 2) ?_
    intro s; dsimp; have := arc_nonneg t s; positivity
  have g : Function.Periodic f len := by
    intro s; dsimp [f]; rw [arc_periodic_right t s]
  let a := t - len / 2
  have hl : a ≤ a + len := le_add_of_nonneg_right len_pos.le
  calc (∫ s, f s ∂timeVol)
    _ = ∫ s in a..a + len, f s :=
      (time_integral g ((memLp_timeVol h).integrable le_rfl) _).symm
    _ = ∫ s in a..a + len, p • decay (p * s + (-p * t)) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le hl] at hs
      have e : fold (t - s) = t - s := by
        rw [fold, toIcoMod_eq_self]
        rcases hs with ⟨l, r⟩; constructor <;> dsimp [a] at l r <;> linarith only [l, r]
      dsimp [f]
      rw [decay, show p * s + -p * t = -(p * (t - s)) by ring, abs_neg, abs_mul,
        abs_of_nonneg hp, arc, e, div_eq_mul_inv]
    _ ≤ _ := by
      rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add,
        intervalIntegral.integral_of_le (by gcongr)]
      refine (setIntegral_le_integral decay_int (.of_forall ?_)).trans (le_max_right ..)
      intro s; simp only [Pi.zero_apply, decay]; positivity

end

def sk (p D : ℝ) (q r : S3) : ℝ := p ^ 3 / (1 + p * dist q r) ^ 6 / D

theorem sp [KernelAPI.Decay] [HPeriod] (b : Budget) {p : Hy ℝ} (hp : Ev (0 < p)) :
    ∃ D : Hy ℝ, (D ≲[b] 1) ∧ Ev (1 ≤ D) ∧ Ev (Pump area3 (p ^ 3) (sk p D)) := by
  obtain ⟨C, hC, g⟩ := uniform
    (f := fun q => ∫ r : S3, p ^ 3 / (1 + p * dist q r) ^ 6 ∂area3) (Y := 1)
    (fun q => b.of_bound (Page.space.integral_tail (n := 6) q hp (by decide)))
  refine ⟨max 1 C, .max .rfl hC, .of_forall (le_max_left ..), ?_⟩
  filter_upwards [hp, g] with _ h k
  exact normalize h.le (by positivity) (continuous_fst.dist continuous_snd).measurable
    (fun _ _ => dist_nonneg) dist_comm (le_max_left ..)
    (fun q => (k q).trans (le_max_right ..))

theorem factor [Period] {p D : ℝ} (hp : 0 ≤ p) (hD : 1 ≤ D) (z y : ESU) (A : ℝ) :
    |A * p ^ 4 / (1 + p * cdist z y) ^ 8| ≤
      (D * (bound * |A|)) * (tk p z.1 y.1 * sk p D z.2 y.2) := by
  let w := 1 + p * cdist z y
  let t := 1 + p * arc z.1 y.1
  let s := 1 + p * dist z.2 y.2
  have ht : 0 < t := by dsimp [t]; have := arc_nonneg z.1 y.1; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have lt : t ≤ w := by unfold t w cdist; gcongr; exact le_max_left ..
  have ls : s ≤ w := by unfold s w cdist; gcongr; exact le_max_right ..
  have hw := ht.trans_le lt
  have hb := bound_one
  calc
    _ = |A| * p ^ 4 / (w ^ 2 * w ^ 6) := by
      rw [← pow_add, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hp _),
        abs_of_nonneg (pow_nonneg hw.le _)]
    _ ≤ |A| * p ^ 4 / (t ^ 2 * s ^ 6) := by gcongr
    _ = _ := by
      change _ = _ * (p / t ^ 2 / bound * (p ^ 3 / s ^ 6 / D))
      field_simp

theorem result [BaseAPI] [TimeAPI] [KernelAPI] [HPeriod]
    {b : Budget} {A p : Hy ℝ} {O : Hy (COp I J)}
    (h : Swift .cyl b A p 8 O) (hp : Ev (0 < p)) : Lamp b A p O := by
  obtain ⟨D, hD, h1, s⟩ := sp b hp
  obtain ⟨C, hC, hpos, g⟩ := b.uniform (fun _ : ESU × ESU => True)
    (fun v => Fintype.card I * ‖kernel .cyl O v.1 v.2‖)
    (fun v => A * p ^ 4 / (1 + p * cdist v.1 v.2) ^ 8)
    (fun v _ => .mul_left (.const _) (h.bound v.1 v.2))
  have cost : C * (D * (bound * |A|)) ≲[b] A :=
    (b.bound_one.mpr hC).mul_left (hD.mul_left (.mul_left (.const _) (.abs .rfl)))
  refine lamp (T := tk p) ?_ cost (h.omb hp (by decide))
  filter_upwards [hp, h1, s, h.reg, hpos, g] with _ p0 d K r pos G
  refine readings (tp p0.le) K r (fun z y => ?_)
  rw [mul_assoc]
  exact (le_abs_self _).trans ((G (z, y) trivial).trans
    (mul_le_mul_of_nonneg_left (factor p0.le d z y A) pos.le))

public theorem provideLamp [BaseAPI] [TimeAPI] [KernelAPI] : LampAPI where
  swift h hp hn := by
    have g := hp.mono (fun v => zero_lt_one.trans_le v)
    exact result (h.lower g hn) g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Lighting.provideLamp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Lighting
