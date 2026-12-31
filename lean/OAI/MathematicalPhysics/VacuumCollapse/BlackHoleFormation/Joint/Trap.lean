module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.TrapAPI
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Glue

/-!
# Trapped-sphere donor theorem

For the §21 comparison's insertions of trapped spheres, we give an
independent explicit construction of the needed initial-data patch.
No spacetime or evolution needed.

* Part `Radial` is the Poisson solver plus flux bounds on the unit ball.
* Part `Conformal` verifies conformal-method formulas for CMC data and
  the coordinate-sphere expansion.
* Part `Hopf` builds a TT tensor from a Hopf field.
* Part `Bubble`: choose CMC and TT amplitudes balancing the scalar curvature
  of a round bubble, then use a bounded radial correction to the conformal
  factor to satisfy a different outer boundary condition while still
  solving the Lichnerowicz equation exactly. On the bubble equator,
  the spatial mean curvature remains much smaller than the absolute
  value of the surface trace of k, giving strict trapping. Either
  time orientation works.
* Finally: as the bubble scale shrinks, flux bounds give convergence of the
  correction to 1, smoothly off center by ODE bootstrap; thus the data tend
  to Euclidean there. This gives a suitable vacuum donor for the surgery.

The provider has no inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Joint.Trap
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.RealArith SmoothBranching.TensorRing.Gen

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## A radial Poisson problem

We solve Δw = 2 F(ρ, w), ρ = |x|², on the unit ball with boundary value 1;
we assume F smooth, nonnegative and vanishing at w = 0. We clamp the
arguments and use a compact fixed point theorem. The integral formula for
dw/dρ works at ρ = 0 too (even slightly negative, keeping all regularity
proofs in the open-set calculus).
-/

section Radial

def flux (w : ℝ → ℝ) (r : ℝ) := r ^ 3 * deriv w (r ^ 2)

structure Profile (F : ℝ × ℝ → ℝ) (w : ℝ → ℝ) : Prop where
  one : w 1 = 1
  mono : Monotone w
  diff : Differentiable ℝ w
  cd (t) : t ∈ Ico 0 1 → ContDiffAt ℝ ∞ w t
  nonneg : 0 ≤ w 0
  lap (t) : t ∈ Ico 0 1 → 3 * deriv w t + 2 * t * deriv (deriv w) t = F (t, w t)
  flux_mono : Monotone (flux w)
  flux_deriv (r) : r ^ 2 ≤ 1 →
    HasDerivAt (flux w) (r ^ 2 * F (r ^ 2, w (r ^ 2))) r

namespace Radial

open intervalIntegral

/-- Regular radial inverse-Laplacian derivative. -/
def avg (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..1, s ^ 2 * g (t * s ^ 2)

def K (C : ℝ) : Set (ℝ → ℝ) :=
  {w | w 1 = 1 ∧ ∀ x y, w x - w y ≤ C * |x - y|}

variable {C : ℝ}

lemma K_nonempty (h : 0 ≤ C) : (K C).Nonempty :=
  ⟨fun _ => 1, rfl, fun x y => by rw [sub_self]; positivity⟩

lemma K_convex : Convex ℝ (K C) := by
  rintro u ⟨u1, hu⟩ v ⟨v1, hv⟩ a b ha hb e
  constructor
  · simp [u1, v1, e]
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rarith [ha * hu x y, hb * hv x y, e * (C * |x - y|)]

lemma K_compact : IsCompact (K C) := by
  have hc : IsClosed (K C) := by
    simp only [K, ofPred_and, ofPred_forall]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).sub (continuous_apply y)) continuous_const)
  refine (isCompact_univ_pi fun x => isCompact_Icc (a := 1 - C * |1 - x|) (b := 1 + C * |x - 1|))
    |>.of_isClosed_subset hc ?_
  intro w hw x _
  exact ⟨by rarith [hw.1, hw.2 1 x], by rarith [hw.1, hw.2 x 1]⟩

lemma K_eval : Continuous (fun z : K C × ℝ => (z.1 : ℝ → ℝ) z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, x⟩
  let l := 𝓝 ((w, x) : K C × ℝ)
  let v (z : K C × ℝ) := (z.1 : ℝ → ℝ)
  have h : Tendsto (fun z => v z x) l (𝓝 ((w : ℝ → ℝ) x)) :=
    ((continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)).continuousAt
  have ht : Tendsto Prod.snd l (𝓝 x) := continuous_snd.continuousAt
  have hb : Tendsto (fun z => C * |z.2 - x|) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (ht.sub_const x).abs
  have h₁ := h.sub hb
  have h₂ := h.add hb
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun z => ?_) fun z => ?_
  · rw [abs_sub_comm]; exact sub_le_comm.mp (z.1.property.2 x z.2)
  · exact sub_le_iff_le_add'.mp (z.1.property.2 z.2 x)

variable {G : ℝ × ℝ → ℝ} {w : ℝ → ℝ}

/-- Fixed point derivative. -/
def D (G : ℝ × ℝ → ℝ) (w : ℝ → ℝ) : ℝ → ℝ := avg (fun t => G (t, w t))

lemma joint (hc : Continuous G) :
    Continuous (fun z : K C × ℝ => D G z.1 z.2) := by
  unfold D avg
  refine continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  unfold Function.uncurry
  have ht : Continuous (fun z : (K C × ℝ) × ℝ => z.1.2 * z.2 ^ 2) := by fun_prop
  exact (continuous_snd.pow 2).mul (hc.comp (ht.prodMk
    (K_eval.comp ((continuous_fst.comp continuous_fst).prodMk ht))))

lemma D_le (hb : ∀ z, ‖G z‖ ≤ C) (t : ℝ) : ‖D G w t‖ ≤ C := by
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one]
  intro s hs
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hs.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1.le hs.2)).trans (hb _)

lemma fixed (hc : Continuous G) (hb : ∀ z, ‖G z‖ ≤ C) :
    ∃ w, w 1 = 1 ∧ ∀ t, HasDerivAt w (D G w t) t := by
  have hC := (norm_nonneg _).trans (hb 0)
  have hd {w} (hw : w ∈ K C) : Continuous (D G w) :=
    (joint hc).comp ((continuous_const (y := (⟨w, hw⟩ : K C))).prodMk continuous_id)
  let P w (t : ℝ) := 1 + ∫ s in (1 : ℝ)..t, D G w s
  have hp : ContinuousOn P (K C) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun t =>
      continuous_const.add (continuous_parametric_intervalIntegral_of_continuous' (joint hc) 1 t))
  have hm : MapsTo P (K C) (K C) := by
    intro w hw
    refine ⟨by simp [P], fun x y => ?_⟩
    unfold P
    rw [add_sub_add_left_eq_sub, integral_interval_sub_left
      ((hd hw).intervalIntegrable _ _) ((hd hw).intervalIntegrable _ _)]
    exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const fun s _ => D_le hb s)
  obtain ⟨w, hw, he⟩ := schauder (K_nonempty hC) K_convex K_compact hp hm
  refine ⟨w, hw.1, fun t => ?_⟩
  nth_rw 1 [← he]
  exact (integral_hasDerivAt_right ((hd hw).intervalIntegrable _ _)
    ((hd hw).stronglyMeasurableAtFilter _ _) (hd hw).continuousAt).const_add _

lemma scaled {g : ℝ → ℝ} (hg : Continuous g) (t a : ℝ) :
    HasDerivAt (fun b => b ^ 3 * avg g (t * b ^ 2)) (a ^ 2 * g (t * a ^ 2)) a := by
  let f (s : ℝ) := s ^ 2 * g (t * s ^ 2)
  have hc : Continuous f := by unfold f; fun_prop
  refine (integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun b => ?_
  have hb := smul_integral_comp_mul_left (a := 0) (b := 1) f b
  simp only [smul_eq_mul, mul_zero, mul_one] at hb
  dsimp only [avg]
  rw [← hb, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr fun s _ => by simp only [f, mul_pow, ← mul_assoc]; ring

variable {F : ℝ × ℝ → ℝ}

lemma regular {b : ℝ} (hb : b < 0)
    (hw : Differentiable ℝ w) (he : deriv w = D G w)
    (hf : ∀ t ∈ Ioo b 1, ContDiffAt ℝ ∞ F (t, w t))
    (hg : ∀ t ∈ Ioo b 1, G (t, w t) = F (t, w t)) :
    ContDiffOn ℝ ∞ w (Ioo b 1) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa using hw.continuous.continuousOn (s := Ioo b 1)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo, he]
    refine ⟨hw.differentiableOn, by simp, fun t ht => ContDiffAt.contDiffWithinAt ?_⟩
    let g s := G (s, w s)
    have hc s (hs : s ∈ Ioo b 1) : ContDiffAt ℝ n g s :=
      let nh := isOpen_Ioo.mem_nhds hs
      (((hf s hs).of_le (WithTop.coe_le_coe.mpr le_top)).comp s
        (contDiffAt_id.prodMk (ih.contDiffAt nh))).congr_of_eventuallyEq
          (mem_of_superset nh fun z hz => hg z hz)
    refine ContDiffAt.integral (r₀ := fun z => z.2 ^ 2 * g (z.1 * z.2 ^ 2))
      contDiffAt_const contDiffAt_const ?_ (by simp)
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have h0 : (0 : ℝ) ∈ Ioo b 1 := ⟨hb, zero_lt_one⟩
    have hm := convex_Ioo b 1 ht h0 (sq_nonneg s) (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2))
      (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero] at hm
    rw [mul_comm] at hm
    exact (contDiffAt_snd.pow 2).mul
      ((hc _ hm).comp (f := fun z : ℝ × ℝ => z.1 * z.2 ^ 2) (t, s)
        (contDiffAt_fst.mul (contDiffAt_snd.pow 2)))

lemma lower (hg : ∀ t v, v ≤ 0 → G (t, v) = 0)
    (h1 : w 1 = 1) (hm : Monotone w) (hd : ∀ t, HasDerivAt w (D G w t) t) :
    ∃ b < 0, ∀ t, b ≤ t → 0 ≤ w t := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rcases lt_or_ge 0 (w 0) with h|h
  · obtain ⟨b, hb, hwb⟩ := (frequently_lt_nhds 0).and_eventually
      (hc.continuousAt.eventually (lt_mem_nhds h)) |>.exists
    exact ⟨b, hb, fun _ ht => hwb.le.trans (hm ht)⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show 0 ∈ Icc (w 0) (w 1) from ⟨h, by simp [h1]⟩)
  suffices hw : 0 ≤ w (-1) from ⟨-1, by simp, fun _ hz => hw.trans (hm hz)⟩
  have hl : -1 < t := (neg_neg_of_pos zero_lt_one).trans_le ht.1
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope w _ hl hc.continuousOn fun z _ => hd z
  have he' := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp heq
  have hzero : D G w z = 0 := by
    refine (integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hs' : z * s ^ 2 ≤ t := calc
      _ ≤ t * s ^ 2 := mul_le_mul_of_nonneg_right hz.2.le (sq_nonneg _)
      _ ≤ _ := mul_le_of_le_one_right ht.1 (pow_le_one₀ hs.1 hs.2)
    dsimp only
    rw [hg _ _ ((hm hs').trans_eq he), mul_zero]
  rw [hzero, zero_mul, he] at he'
  rarith [he']

end Radial

open Radial

lemma solve_profile {a : ℝ} (ha : a < 0) {F : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ Icc a 1 ×ˢ Icc 0 1, ContDiffAt ℝ ∞ F z)
    (hn : ∀ z ∈ Icc a 1 ×ˢ Icc 0 1, 0 ≤ F z)
    (hz : ∀ t ∈ Icc a 1, F (t, 0) = 0) :
    ∃ w, Profile F w := by
  have hc : ContinuousOn F (Icc a 1 ×ˢ Icc 0 1) :=
    fun z h => (hf z h).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have ha1 := ha.le.trans zero_le_one
  let P (z : ℝ × ℝ) := (min (max a z.1) 1, min (max 0 z.2) 1)
  have hp z : P z ∈ Icc a 1 ×ˢ Icc 0 1 :=
    ⟨⟨le_min (le_max_left ..) ha1, min_le_right ..⟩,
     ⟨le_min (le_max_left ..) zero_le_one, min_le_right ..⟩⟩
  let G := F ∘ P
  have gc : Continuous G := hc.comp_continuous (by unfold P; fun_prop) hp
  have gn z : 0 ≤ G z := hn _ (hp z)
  have gz t v (h : v ≤ 0) : G (t, v) = 0 := by
    simpa [G, P, h] using hz _ (hp (t, v)).1
  obtain ⟨w, h1, hd⟩ := fixed gc fun z => hC _ (hp z)
  have dw : Differentiable ℝ w := fun t => (hd t).differentiableAt
  have hm : Monotone w :=
    monotone_of_hasDerivAt_nonneg hd fun t =>
      intervalIntegral.integral_nonneg zero_le_one fun s _ => mul_nonneg (sq_nonneg _) (gn _)
  have he : deriv w = D G w := funext fun t => (hd t).deriv
  obtain ⟨b, hb, hw⟩ := lower gz h1 hm hd
  have hsmall : max a b < 0 := max_lt ha hb
  have hmem t (ht : t ∈ Icc (max a b) 1) : (t, w t) ∈ Icc a 1 ×ˢ Icc 0 1 :=
    ⟨⟨(max_le_iff.mp ht.1).1, ht.2⟩,
      hw _ (max_le_iff.mp ht.1).2, (hm ht.2).trans_eq h1⟩
  have hg t (ht : t ∈ Icc (max a b) 1) : G (t, w t) = F (t, w t) := by
    rcases hmem _ ht with ⟨⟨hat, ht1⟩, hw0, hw1⟩
    dsimp at hat ht1 hw0 hw1
    simp [G, P, hat, ht1, hw0, hw1]
  have hr := regular hsmall dw he (fun t ht => hf _ (hmem t (Ioo_subset_Icc_self ht)))
    fun t ht => hg t (Ioo_subset_Icc_self ht)
  have cd t (ht : t ∈ Ico 0 1) := hr.contDiffAt (isOpen_Ioo.mem_nhds
    (show t ∈ Ioo (max a b) 1 from ⟨hsmall.trans_le ht.1, ht.2⟩))
  have hs t r : HasDerivAt (fun z => z ^ 3 * deriv w (t * z ^ 2))
      (r ^ 2 * G (t * r ^ 2, w (t * r ^ 2))) r := by
    rw [he]
    exact scaled (gc.comp (continuous_id.prodMk dw.continuous)) t r
  have df r : HasDerivAt (flux w) (r ^ 2 * G (r ^ 2, w (r ^ 2))) r := by
    unfold flux
    simpa using hs 1 r
  refine ⟨w, h1, hm, dw, cd, hw _ hb.le, ?_, ?_, ?_⟩
  · intro t ht
    have hx := ((cd t ht).derivWithin (m := 1) (by decide)).differentiableAt (by simp)
    have hy := (hasDerivAt_pow 3 (1 : ℝ)).mul (HasDerivAt.comp (1 : ℝ)
      (show HasDerivAt (deriv w) (deriv (deriv w) t) (t * 1 ^ 2) from by simpa using hx.hasDerivAt)
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul t))
    have h := hy.unique (hs t 1)
    rw [← hg t ⟨hsmall.le.trans ht.1, ht.2.le⟩]
    norm_num at h
    rarith [h]
  · exact monotone_of_hasDerivAt_nonneg df fun t => mul_nonneg (sq_nonneg _) (gn _)
  · intro r h
    rw [← hg _ ⟨hsmall.le.trans (sq_nonneg _), h⟩]
    exact df _

namespace Profile

variable {F : ℝ × ℝ → ℝ} {w : ℝ → ℝ}

lemma range (h : Profile F w) {t} (ht : t ∈ Icc 0 1) : w t ∈ Icc 0 1 :=
  ⟨h.nonneg.trans (h.mono ht.1), (h.mono ht.2).trans_eq h.one⟩

lemma deriv_nonneg (h : Profile F w) (t : ℝ) : 0 ≤ deriv w t := h.mono.deriv_nonneg

/-- Scale-invariant flux bound, by looking at the next dyadic annulus. -/
lemma flux_small (h : Profile F w) {r} (hr : 0 < r) (hs : 2 * r ≤ 1) :
    flux w r ≤ 2 * r := by
  let f s := w (s ^ 2)
  let g s := deriv w (s ^ 2) * (2 * s)
  have hd s : HasDerivAt f (g s) s := by
    simpa [f, g, Function.comp_def] using (h.diff _).hasDerivAt.comp s (hasDerivAt_pow 2 s)
  have hr' : r < 2 * r := by rarith [hr]
  obtain ⟨s, hs', he⟩ := exists_hasDerivAt_eq_slope f g hr'
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s _ => hd s
  have hf t (ht : 0 < t) (ht' : t ≤ 1) : f t ∈ Icc 0 1 :=
    h.range ⟨sq_nonneg _, pow_le_one₀ ht.le ht'⟩
  have hb : r * g s ≤ 1 := by
    rarith [(eq_div_iff (sub_ne_zero.mpr hr'.ne')).mp he,
      (hf r hr (hr'.le.trans hs)).1, (hf _ (hr.trans hr') hs).2]
  have hz := pow_le_pow_left₀ (hr.trans hs'.1).le hs'.2.le 2
  refine (h.flux_mono hs'.1.le).trans (le_of_mul_le_mul_left ?_ hr)
  unfold g at hb
  unfold flux
  rarith [hb * sq_nonneg s, hz]

lemma flux_one (h : Profile F w) {r B} (hr : 0 < r) (hs : 2 * r ≤ 1) (hp : 0 ≤ B)
    (hb : ∀ t ∈ Icc (r ^ 2) 1, F (t, w t) ≤ B) :
    flux w 1 ≤ 2 * r + B := by
  have hr' : r < 1 := by rarith [hr, hs]
  have ht s (hs : s ∈ Icc r 1) : s ^ 2 ∈ Icc (r ^ 2) 1 :=
    ⟨pow_le_pow_left₀ hr.le hs.1 _, pow_le_one₀ (hr.le.trans hs.1) hs.2⟩
  have hd s hs := h.flux_deriv s (ht s hs).2
  obtain ⟨s, hs', he⟩ := exists_hasDerivAt_eq_slope _ _ hr'
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    fun s hs => hd s (Ioo_subset_Icc_self hs)
  have ht' := ht s (Ioo_subset_Icc_self hs')
  have hb' := (mul_le_mul_of_nonneg_left (hb _ ht') (sq_nonneg s)).trans
    (mul_le_of_le_one_left hp ht'.2)
  rarith [(eq_div_iff (sub_ne_zero.mpr hr'.ne')).mp he, hb' * hr', hp * hr,
    h.flux_small hr hs]

lemma deriv_le (h : Profile F w) {a t} (ha : 0 < a) (ht : t ∈ Icc a 1) :
    deriv w t ≤ flux w 1 / a ^ 3 := by
  have ht0 := ha.le.trans ht.1
  have hs : a ≤ √t := ht.1.trans (Real.le_sqrt ht0 ht0 |>.mpr
    (by rarith [ht.2 * ht0]))
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  calc
    _ ≤ √t ^ 3 * deriv w t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hs _) (h.deriv_nonneg _)
    _ = flux w √t := by rw [flux, Real.sq_sqrt ht0]
    _ ≤ _ := h.flux_mono (Real.sqrt_le_one.mpr ht.2)

lemma lower (h : Profile F w) {a t} (ha : 0 < a) (ht : t ∈ Ico a 1) :
    1 - flux w 1 / a ^ 3 ≤ w t := by
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope w (deriv w) ht.2 h.diff.continuous.continuousOn
    fun x _ => (h.diff x).hasDerivAt
  rarith [(eq_div_iff (sub_ne_zero.mpr ht.2.ne')).mp he, h.one,
    h.deriv_le ha ⟨ht.1.trans hs.1.le, hs.2.le⟩, h.deriv_nonneg s * ha.le.trans ht.1]

end Profile

end Radial

/-!
## Conformal method and expansion formulas in the conformally flat CMC case
-/

section Conformal

section Derivatives

variable {x : V 3} {i : Fin 3}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure D (x : V 3) (i : Fin 3) (f : V 3 → E) (v : E) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : pd i f x = v

namespace D

variable {f : V 3 → E} {v : E} {a b : V 3 → ℝ} {p q : ℝ}

lemma refl (i : Fin 3) (h : DifferentiableAt ℝ f x) : D x i f (pd i f x) := ⟨h, rfl⟩

lemma conv (h : D x i f v) {w} (e : v = w) : D x i f w := e ▸ h

lemma congr (h : D x i f v) {g} (e : g =ᶠ[𝓝 x] f) : D x i g v :=
  ⟨h.diff.congr_of_eventuallyEq e, by simpa only [pd, e.fderiv_eq] using h.eq⟩

lemma pi {a : Fin 3 → V 3 → E} {v} (h : ∀ j, D x i (a j) (v j)) :
    D x i (fun y j => a j y) v :=
  ⟨differentiableAt_pi.mpr fun j => (h j).diff,
    (pd_pi fun j => (h j).diff).trans (funext fun j => (h j).eq)⟩

lemma mat {a : V 3 → Mat 3 3} {v}
    (h : ∀ j k, D x i (fun y => a y j k) (v j k)) : D x i a v :=
  let hd := differentiableAt_matrix.mpr fun j k => (h j k).diff
  ⟨hd, Matrix.ext fun j k => (pd_matrix_elem hd j k).symm.trans (h j k).eq⟩

lemma elem {a : V 3 → Mat 3 3} {v} (h : D x i a v) (j k) :
    D x i (fun y => a y j k) (v j k) :=
  ⟨differentiableAt_matrix.mp h.diff j k, by rw [pd_matrix_elem h.diff, h.eq]⟩

lemma const (c : ℝ) : D x i (fun _ => c) 0 := ⟨differentiableAt_const _, by simp [pd]⟩

lemma proj (x : V 3) (i j : Fin 3) : D x i (fun y => y j) (if j = i then 1 else 0) :=
  ⟨by fun_prop, pd_proj j⟩

lemma add (ha : D x i a p) (hb : D x i b q) :
    D x i (fun y => a y + b y) (p + q) :=
  ⟨ha.diff.add hb.diff, by rw [pd_fun_add ha.diff hb.diff, ha.eq, hb.eq]⟩

lemma sub (ha : D x i a p) (hb : D x i b q) :
    D x i (fun y => a y - b y) (p - q) :=
  ⟨ha.diff.sub hb.diff, by rw [pd_fun_sub ha.diff hb.diff, ha.eq, hb.eq]⟩

lemma mul (ha : D x i a p) (hb : D x i b q) :
    D x i (fun y => a y * b y) (p * b x + a x * q) :=
  ⟨ha.diff.mul hb.diff, by rw [pd_fun_mul ha.diff hb.diff, ha.eq, hb.eq]⟩

lemma lm (ha : D x i a p) (c : ℝ) : D x i (fun y => c * a y) (c * p) := by
  simpa using (const c).mul ha

lemma rm (ha : D x i a p) (c : ℝ) : D x i (fun y => a y * c) (p * c) := by
  simpa using ha.mul (const c)

lemma comp (ha : D x i a p) {b : ℝ → ℝ} (hb : HasDerivAt b q (a x)) :
    D x i (fun y => b (a y)) (q * p) :=
  let h := hb.comp_hasFDerivAt x ha.diff.hasFDerivAt
  ⟨h.differentiableAt, by
    change pd i (b ∘ a) x = _
    rw [pd, h.fderiv, ← ha.eq]; rfl⟩

lemma pow (ha : D x i a p) (n : ℕ) :
    D x i (fun y => a y ^ n) (n * a x ^ (n-1) * p) :=
  ha.comp (hasDerivAt_pow n _)

lemma inv (ha : D x i a p) (h : a x ≠ 0) :
    D x i (fun y => (a y)⁻¹) (-((a x)⁻¹ ^ 2) * p) :=
  (ha.comp (hasDerivAt_inv h)).conv (by rw [inv_pow])

end D
end Derivatives

/-- Conformal metric. -/
def met (u : V 3 → ℝ) (x : V 3) : Mat 3 3 := u x ^ 4 • 1

variable {u : V 3 → ℝ} {x : V 3}

lemma metInv (h : u x ≠ 0) : (met u x)⁻¹ = (u x)⁻¹ ^ 4 • 1 := by
  apply Matrix.inv_eq_right_inv
  simp [met, smul_smul, h]

lemma metD (hu : DifferentiableAt ℝ u x) (i) :
    D x i (met u) ((4 * u x^3 * pd i u x) • 1) := by
  refine D.mat fun j k => ?_
  have h := ((D.refl i hu).pow 4).rm ((1 : Mat 3 3) j k)
  norm_num at h
  exact h

/-- Algebraic connection form. -/
def gamma (p : V 3) : T3 3 :=
  fun i j k => p j * (if i = k then 1 else 0) + p k * (if i = j then 1 else 0) -
    p i * (if j = k then 1 else 0)

lemma metChrist (hu : DifferentiableAt ℝ u x) (h : u x ≠ 0) :
    Coord.christ (met u) x = gamma (fun i => 2 * ((u x)⁻¹ * pd i u x)) := by
  funext i j k
  simp only [Coord.christ, (metD hu _).eq, metInv h, Matrix.smul_apply,
    Matrix.one_apply, gamma]
  tensor_ring [mul_inv_cancel₀ h]

lemma metPdChrist (hu : ContDiffAt ℝ 2 u x) (h : u x ≠ 0) (i) :
    pd i (Coord.christ (met u)) x = gamma (fun j =>
      2 * (-((u x)⁻¹ ^ 2) * pd i u x * pd j u x + (u x)⁻¹ * pd i (pd j u) x)) := by
  refine D.eq (D.congr (f := fun y => gamma (fun j => 2 * ((u y)⁻¹ * pd j u y))) ?_ ?_)
  · have du := (D.refl i (hu.differentiableAt (by decide))).inv h
    have dp (j) := hu.pd (m := 1) j (by decide) |>.differentiableAt (by decide)
    have dq (j) := (du.mul (D.refl i (dp j))).lm 2
    unfold gamma
    exact D.pi fun a => D.pi fun b => D.pi fun c =>
      (((dq b).rm _).add ((dq c).rm _)).sub ((dq a).rm _)
  · filter_upwards [hu.eventually (by decide), hu.continuousAt.eventually_ne h] with y hy hn
    exact metChrist (hy.differentiableAt (by decide)) hn

lemma metScalar (hu : ContDiffAt ℝ 2 u x) (h : u x ≠ 0) :
    Coord.scalar (met u) x = -8 * (u x)⁻¹ ^ 5 * ∑ i, pd i (pd i u) x := by
  simp only [Coord.scalar, metInv h, Matrix.smul_apply, Matrix.one_apply,
    Coord.ricci, Matrix.of_apply, Coord.riemannUp, metPdChrist hu h,
    metChrist (hu.differentiableAt (by decide)) h, gamma, ↓reduceIte]
  tensor_ring

/-- CMC data from a conformal factor `u`, a constant third-trace `H` and
a multiple `a` of a flat TT tensor `T`. -/
def cmc (u : V 3 → ℝ) (H a : ℝ) (T : V 3 → Mat 3 3) : Data :=
  fun x => (met u x, H • met u x + (a * (u x)⁻¹ ^ 2) • T x)

structure TT (T : V 3 → Mat 3 3) (x : V 3) : Prop where
  diff : DifferentiableAt ℝ T x
  symm (i j) : T x i j = T x j i
  trace : ∑ i, T x i i = 0
  traceD (j) : ∑ i, pd j T x i i = 0
  div (j) : ∑ i, pd i T x i j = 0

variable (H a : ℝ) {T : V 3 → Mat 3 3}

lemma cmc_k (T : V 3 → Mat 3 3) :
    (cmc u H a T).k x = H • (u x ^ 4 • 1) + (a * (u x)⁻¹ ^ 2) • T x := rfl

lemma cmc_mom (hu : DifferentiableAt ℝ u x) (h : u x ≠ 0) (ht : TT T x) :
    (cmc u H a T).mom x = 0 := by
  have dk (i) : D x i (cmc u H a T).k
      (H • ((4 * u x^3 * pd i u x) • 1) +
       ((a * (2 * (u x)⁻¹ * (-((u x)⁻¹ ^ 2) * pd i u x))) • T x +
         (a * (u x)⁻¹ ^ 2) • pd i T x)) := by
    refine D.mat fun j k => ?_
    have b := ((D.refl i hu).inv h).pow 2
    simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat] at b
    exact (((metD hu i).elem j k).lm H).add
      ((b.lm a).mul ((D.refl i ht.diff).elem j k))
  change Coord.mom (met u) _ x = 0
  funext j
  simp only [Coord.mom, metInv h, Coord.nabla, metChrist hu h, (dk _).eq, cmc_k,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, gamma, Pi.zero_apply]
  tensor_ring [mul_inv_cancel₀ h, ht.symm, ht.trace, ht.traceD, ht.div]

lemma cmc_ham (hu : ContDiffAt ℝ 2 u x) (h : u x ≠ 0) (ht : TT T x) :
    (cmc u H a T).ham x =
      -8 * (u x)⁻¹ ^ 5 * (∑ i, pd i (pd i u) x) + 6 * H ^ 2 -
      a ^ 2 * (u x)⁻¹ ^ 12 * (∑ i, ∑ j, T x i j * T x i j) := by
  change Coord.ham (met u) _ x = _
  have hA : (met u x)⁻¹ * (cmc u H a T).k x =
      H • 1 + (a * (u x)⁻¹ ^ 6) • T x := by
    ext i j
    simp only [Matrix.mul_apply, metInv h, cmc_k, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply]
    tensor_ring [mul_inv_cancel₀ h]
  simp only [Coord.ham, hA, metScalar hu h, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte]
  tensor_ring [ht.symm, ht.trace]

lemma cmc_valid (h : 0 < u x) (ht : TT T x) :
    (cmc u H a T).ValidAt x := by
  refine ⟨Matrix.PosDef.one.smul (pow_pos h 4), Matrix.IsSymm.ext fun i j => ?_⟩
  simp only [cmc_k, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  tensor_ring [ht.symm]

lemma cmc_expansion (hu : DifferentiableAt ℝ u x) (h : u x ≠ 0) (ht : TT T x)
    (time side : ℝ) (c : V 3) {r : ℝ} (he : rad (x - c) = r) (hr : 0 < r) :
    expansion (cmc u H a T) time side c x =
      time * (2 * H - a * (u x)⁻¹ ^ 6 * r⁻¹ ^ 2 *
        ∑ i, ∑ j, T x i j * (x - c) i * (x - c) j) +
      side * 2 * (u x)⁻¹ ^ 3 * r⁻¹ * (u x + 2 * ∑ i, (x - c) i * pd i u x) := by
  have hmet : (cmc u H a T).h = met u := rfl
  have hx : ∑ i, (x - c) i * (x - c) i = r ^ 2 := by rw [← he]; exact (rad_sq _).symm
  let g := (met u x)⁻¹
  have hv : g *ᵥ (x - c) = ((u x)⁻¹ ^ 4) • (x - c) := by
    rw [show g = _ from metInv h, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hs : √((x - c) ⬝ᵥ g *ᵥ (x - c)) = (u x)⁻¹ ^ 2 * r := by
    rw [hv, dotProduct_smul, ← rad_sq, he, smul_eq_mul,
      show 4 = 2 * 2 from rfl, pow_mul, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hi : (√((x - c) ⬝ᵥ g *ᵥ (x - c)))⁻¹ = u x ^ 2 * r⁻¹ := by
    rw [hs]
    simp [mul_comm]
  simp only [expansion, div_eq_mul_inv]
  unfold g at hi hv
  rw [hmet, hi, hv]
  simp only [metInv h, cmc_k, metChrist hu h, Matrix.add_apply, Matrix.smul_apply,
    Pi.smul_apply, gamma, Matrix.one_apply]
  tensor_ring [mul_inv_cancel₀ h, mul_inv_cancel₀ hr.ne', ht.trace, hx]

end Conformal

/-!
## Hopf tensor

On a round three-sphere, the traceless square of a unit Hopf field is TT,
with constant eigenvalues. We use its conformally transformed version in
the Euclidean stereographic chart. We verify all formulas directly.
-/

section Hopf
open scoped SmoothBranching.VRing

/-- Euclidean radius squared (our radial variable, smooth at zero). -/
def rho (y : V 3) : ℝ := y ⬝ᵥ y

lemma rho_nonneg (y : V 3) : 0 ≤ rho y := by
  rw [rho, ← rad_sq]; exact sq_nonneg _

lemma rho_cd : ContDiff ℝ ∞ rho := by
  unfold rho dotProduct; fun_prop

lemma yD (c x : V 3) (i j : Fin 3) :
    D x i (fun z => (z - c) j) (if j = i then 1 else 0) :=
  ((D.proj x i j).sub (D.const (c j))).conv (sub_zero _)

lemma rhoD (c x : V 3) (i) :
    D x i (fun z => rho (z - c)) (2 * (x - c) i) := by
  unfold rho dotProduct
  simp only [Fin.sum_univ_three]
  have h j := (yD c x i j).mul (yD c x i j)
  refine (((h 0).add (h 1)).add (h 2)).conv ?_
  fin_cases i <;> vring

namespace Hopf

def m (r : ℝ) (y : V 3) : ℝ := r ^ 2 + rho y

def e (j k : Fin 3) : ℝ := if j = k then 1 else 0

/-- Hopf direction of Euclidean length `m`. -/
def p (r : ℝ) (y : V 3) (j : Fin 3) : ℝ :=
  (r ^ 2 - rho y) * e j 0 + 2 * y 0 * y j +
    2 * r * (y 1 * e j 2 - y 2 * e j 1)

def p' (r : ℝ) (y : V 3) (i j : Fin 3) : ℝ :=
  (0 - 2 * y i) * e j 0 + (2 * e 0 i * y j + 2 * y 0 * e j i) +
    2 * r * (e 1 i * e j 2 - e 2 i * e j 1)

lemma pD (r) (c x : V 3) (i j) : D x i (fun z => p r (z - c) j) (p' r (x - c) i j) :=
  let d := yD c x i
  ((((D.const _).sub (rhoD c x i)).rm _).add (((d 0).lm _).mul (d j))).add
    ((((d 1).rm _).sub ((d 2).rm _)).lm _)

section

variable (r : ℝ) (y : V 3)

lemma pp : ∑ i, p r y i * p r y i = m r y ^ 2 := by vring

lemma yp : ∑ i, y i * p r y i = y 0 * m r y := by vring
lemma div_p : ∑ i, p' r y i i = 6 * y 0 := by vring
lemma p_dp : ∀ j, ∑ i, p r y i * p' r y i j = 4 * y 0 * p r y j - 2 * m r y * y j := by
  rw [← funext_iff]; vring
lemma p_dp' : ∀ j, ∑ i, p r y i * p' r y j i = 2 * m r y * y j := by
  rw [← funext_iff]; vring

end

/-- With `q = p/m`, the TT tensor `(ε/√m)^6 (3q⊗q - δ)`. -/
def field (ε r : ℝ) (y : V 3) : Mat 3 3 :=
  Matrix.of fun i j =>
    ε ^ 6 * (m r y)⁻¹ ^ 5 *
      (3 * p r y i * p r y j - (m r y * m r y) * e i j)

lemma field_cd (ε r : ℝ) (y : V 3) (hm : m r y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × V 3 => field z.1 z.2.1 z.2.2) (ε, r, y) := by
  have hr := rho_cd
  unfold field m p
  apply contDiffAt_matrix.mpr
  intro i j
  simp only [Matrix.of_apply]
  fun_prop (disch := exact hm)

lemma field_zero (r : ℝ) (y : V 3) : field 0 r y = 0 := by
  ext; simp [field]

lemma field_TT (ε r : ℝ) (c x : V 3) (hn : m r (x - c) ≠ 0) :
    TT (fun z => field ε r (z - c)) x := by
  have hm k : D x k (fun z => m r (z - c)) (2 * (x - c) k) :=
    ((D.const _).add (rhoD c x k)).conv (zero_add _)
  have hi k := (((hm k).inv hn).pow 5).lm (ε ^ 6)
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff] at hi
  have hd k i j := (hi k).mul
    ((((pD r c x k i).lm 3).mul (pD r c x k j)).sub
      (((hm k).mul (hm k)).rm (e i j)))
  have hdiff : DifferentiableAt ℝ (fun z => field ε r (z - c)) x :=
    differentiableAt_matrix.mpr fun i j => (hd 0 i j).diff
  have he k i j := (pd_matrix_elem (d := k) hdiff i j).symm.trans (hd k i j).eq
  constructor
  · exact hdiff
  · intro i j
    simp only [field, Matrix.of_apply, e]
    tensor_ring
  · simp only [field, Matrix.of_apply, e, ↓reduceIte]
    tensor_ring [pp r (x - c)]
  · intro k
    simp only [he, e, ↓reduceIte]
    tensor_ring [pp r (x - c), p_dp' r (x - c)]
  · intro j
    simp only [he, e]
    tensor_ring [yp r (x - c), div_p r (x - c), p_dp r (x - c), mul_inv_cancel₀ hn]

section

variable (ε r : ℝ) (y : V 3)

lemma field_norm (hn : m r y ≠ 0) :
    ∑ i, ∑ j, field ε r y i j * field ε r y i j =
      6 * (ε ^ 6 * (m r y)⁻¹ ^ 3) ^ 2 := by
  simp only [field, Matrix.of_apply, e]
  tensor_ring [pp r y, mul_inv_cancel₀ hn]

lemma field_bound (hm : 0 < m r y) :
    -(ε ^ 6 * (m r y)⁻¹ ^ 3 * rho y) ≤ ∑ i, ∑ j, field ε r y i j * y i * y j := by
  rw [← sub_nonneg]
  convert show 0 ≤ ε ^ 6 * (m r y)⁻¹ ^ 5 * 3 * (∑ i, p r y i * y i) ^ 2 from by positivity using 1
  simp only [field, Matrix.of_apply, e, rho, dotProduct]
  tensor_ring [mul_inv_cancel₀ hm.ne']

end

end Hopf

end Hopf

/-!
## Hopf bubble profile

Write the radial conformal factor U as B + w where B is the round bubble.
The CMC and TT amplitudes are tuned so that the Lichnerowicz equation has
B itself as a solution. We solve for a bounded nonnegative correction w,
so U tends instead to 1 away from the bubble center.
-/

section Bubble

/-- Bubble scale (stereographic equator). -/
def R (ε : ℝ) := ε ^ 3

def B (ε t : ℝ) := ε / √(R ε ^ 2 + t)

def U (ε : ℝ) (w : ℝ → ℝ) (t : ℝ) := B ε t + w t

def F (ε : ℝ) (z : ℝ × ℝ) :=
  let b := B ε z.1
  let u := b + z.2
  (3 / 32) * ε ^ 2 * (9 * (u ^ 5 - b ^ 5) + 25 * b ^ 5 * (1 - (b / u) ^ 7))

variable {ε t : ℝ} {w : ℝ → ℝ}

lemma R_pos (he : 0 < ε) : 0 < R ε := pow_pos he _

lemma m_pos (he : 0 < ε) (ht : 0 ≤ t) : 0 < R ε ^ 2 + t :=
  add_pos_of_pos_of_nonneg (pow_pos (R_pos he) _) ht

lemma B_pos (he : 0 < ε) (hm : 0 < R ε ^ 2 + t) : 0 < B ε t :=
  div_pos he (Real.sqrt_pos.mpr hm)

lemma B_sq (hm : 0 < R ε ^ 2 + t) : B ε t ^ 2 = ε ^ 2 * (R ε ^ 2 + t)⁻¹ := by
  rw [B, div_pow, Real.sq_sqrt hm.le, div_eq_mul_inv]

lemma B_six (hm : 0 < R ε ^ 2 + t) : B ε t ^ 6 = ε ^ 6 * (R ε ^ 2 + t)⁻¹ ^ 3 := by
  rw [show 6 = 2 * 3 from rfl, pow_mul, B_sq hm, mul_pow, ← pow_mul]

lemma B_cd (hm : 0 < R ε ^ 2 + t) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B z.1 z.2) (ε, t) :=
  contDiffAt_fst.div
    ((((contDiffAt_fst.pow 3).pow 2).add contDiffAt_snd).sqrt hm.ne')
    (Real.sqrt_pos.mpr hm).ne'

lemma F_cd {v} (hm : 0 < R ε ^ 2 + t) (hu : 0 < B ε t + v) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => F z.1 z.2) (ε, t, v) := by
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => B z.1 z.2.1) (ε, t, v) :=
    (B_cd hm).comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (ε, t, v)
       (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  dsimp [F]
  fun_prop (disch := exact hu.ne')

lemma F_nonneg {v} (hb : 0 < B ε t) (hv : 0 ≤ v) : 0 ≤ F ε (t, v) := by
  have hl : B ε t ≤ B ε t + v := le_add_of_nonneg_right hv
  have h₁ := sub_nonneg_of_le (pow_le_pow_left₀ hb.le hl 5)
  have h₂ := sub_nonneg_of_le (pow_le_one₀
    (div_nonneg hb.le (hb.le.trans hl)) ((div_le_one (hb.trans_le hl)).mpr hl) (n := 7))
  dsimp [F]
  positivity

lemma solve (he : 0 < ε) : ∃ w, Profile (F ε) w := by
  have hp := pow_pos (R_pos he) 2
  have hm {t} (ht : t ∈ Icc (-(R ε ^ 2 / 2)) 1) : 0 < R ε ^ 2 + t := by rarith [hp, ht.1]
  have hb {t} ht := B_pos he (hm (t := t) ht)
  refine solve_profile (neg_neg_of_pos (half_pos hp)) ?_ ?_ ?_
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact (F_cd (hm ht) (add_pos_of_pos_of_nonneg (hb ht) hv.1)).comp
      (f := fun z => (ε, z)) _ (contDiffAt_const.prodMk contDiffAt_id)
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    exact F_nonneg (hb ht) hv.1
  · intro t ht
    simp [F, (hb ht).ne']

lemma F_upper (he : 0 < ε) (ht : ε ^ 2 ≤ t) {v : ℝ} (hv : v ∈ Icc 0 1) :
    F ε (t, v) ≤ 32 * ε ^ 2 := by
  have hm := m_pos he ((sq_nonneg _).trans ht)
  have hb := B_pos he hm
  have hb' : B ε t ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hm)).mpr ((Real.le_sqrt he.le hm.le).mpr
      (ht.trans (le_add_of_nonneg_left (sq_nonneg _))))
  have hu := add_nonneg hb.le hv.1
  have hu' : B ε t + v ≤ 2 := by rarith [hb', hv.2]
  have hl : 9 * ((B ε t + v) ^ 5 - B ε t ^ 5) +
      25 * B ε t ^ 5 * (1 - (B ε t / (B ε t + v)) ^ 7) ≤ 313 := by
    rarith [pow_le_pow_left₀ hu hu' 5, pow_le_pow_left₀ hb.le hb' 5,
      pow_nonneg (div_nonneg hb.le hu) 7 * pow_nonneg hb.le 5]
  dsimp [F]
  rarith [hl * sq_nonneg ε, sq_nonneg ε]

lemma Profile.flux_bound (h : Profile (F ε) w) (he : 0 < ε) (hs : 2 * ε ≤ 1) :
    flux w 1 ≤ 2 * ε + 32 * ε ^ 2 :=
  h.flux_one he hs (by positivity) fun t ht =>
    F_upper he ht.1 (h.range ⟨(sq_nonneg _).trans ht.1, ht.2⟩)

lemma B_deriv (hm : 0 < R ε ^ 2 + t) :
    HasDerivAt (B ε) (-(1 / 2) * B ε t / (R ε ^ 2 + t)) t := by
  have hd := ((hasDerivAt_id' t).const_add (R ε ^ 2)).sqrt hm.ne'
  have hp := Real.sqrt_pos.mpr hm
  convert (hasDerivAt_const t ε).div hd hp.ne' using 1
  all_goals try rfl
  dsimp [B]
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

lemma B_second (hm : 0 < R ε ^ 2 + t) :
    HasDerivAt (deriv (B ε)) (3 / 4 * B ε t / (R ε ^ 2 + t) ^ 2) t := by
  have hm' := (hasDerivAt_id' t).const_add (R ε ^ 2)
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun s => -(1 / 2) * B ε s / (R ε ^ 2 + s)) ?_ ?_
  · convert ((B_deriv hm).const_mul (-(1 / 2))).div hm' hm.ne' using 1
    field_simp
    ring
  · exact (hm'.continuousAt.eventually (lt_mem_nhds hm)).mono fun s hs => (B_deriv hs).deriv

lemma B_lap (hm : 0 < R ε ^ 2 + t) :
    3 * deriv (B ε) t + 2 * t * deriv (deriv (B ε)) t =
      -(3 / 2) * ε ^ 2 * B ε t ^ 5 := by
  rw [(B_deriv hm).deriv, (B_second hm).deriv,
    show B ε t ^ 5 = B ε t * (B ε t ^ 2) ^ 2 by ring, B_sq hm]
  field_simp
  unfold R
  rarith

namespace Profile

variable (h : Profile (F ε) w) (he : 0 < ε)

include h he

lemma U_pos (ht : 0 ≤ t) : 0 < U ε w t :=
  add_pos_of_pos_of_nonneg (B_pos he (m_pos he ht)) (h.nonneg.trans (h.mono ht))

lemma U_cd (ht : t ∈ Ico 0 1) : ContDiffAt ℝ ∞ (U ε w) t :=
  ((B_cd (m_pos he ht.1)).comp (f := fun s => (ε, s)) t
    (contDiffAt_const.prodMk contDiffAt_id)).add (h.cd t ht)

omit he in
lemma U_deriv (hm : 0 < R ε ^ 2 + t) :
    deriv (U ε w) t = deriv (B ε) t + deriv w t :=
  ((B_deriv hm).differentiableAt.hasDerivAt.add (h.diff t).hasDerivAt).deriv

lemma U_lap (ht : t ∈ Ico 0 1) :
    3 * deriv (U ε w) t + 2 * t * deriv (deriv (U ε w)) t =
      (3 / 32) * ε ^ 2 * (9 * U ε w t ^ 5 - 25 * B ε t ^ 12 * (U ε w t)⁻¹ ^ 7) := by
  have hm := m_pos he ht.1
  have hw := ((h.cd _ ht).derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have h2 : HasDerivAt (deriv (U ε w)) (deriv (deriv (B ε)) t + deriv (deriv w) t) t := by
    refine ((B_second hm).differentiableAt.hasDerivAt.add hw.hasDerivAt).congr_of_eventuallyEq ?_
    exact ((continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds hm)).mono
      fun _ hs => h.U_deriv hs
  have hw' := h.lap _ ht
  change _ = (3 / 32) * ε ^ 2 * (9 * (U ε w t ^ 5 - B ε t ^ 5) +
    25 * B ε t ^ 5 * (1 - (B ε t / U ε w t) ^ 7)) at hw'
  rw [h.U_deriv hm, h2.deriv]
  rarith [B_lap hm, hw']

end Profile

lemma Profile.equator (h : Profile (F ε) w) (he : 0 < ε) (ht : t = R ε ^ 2)
    (hs : 2 * R ε ≤ 1) :
    (U ε w t)⁻¹ ≤ 2 * ε ^ 2 ∧ U ε w t + 4 * t * deriv (U ε w) t ∈ Icc 0 9 := by
  have hr := R_pos he
  have ht0 : 0 < t := ht ▸ pow_pos hr _
  have ht1 : t ≤ 1 := ht ▸ pow_le_one₀ hr.le (by rarith [hs])
  have hm := m_pos he ht0.le
  have hb := B_pos he hm
  have hw := h.range ⟨ht0.le, ht1⟩
  constructor
  · refine (one_div_le_one_div_of_le hb (show B ε t ≤ U ε w t from
      le_add_of_nonneg_right hw.1) |>.trans ?_).trans' (by rw [one_div])
    rw [B, one_div, inv_div, div_le_iff₀ he]
    apply (Real.sqrt_le_left (by positivity)).mpr
    subst t
    unfold R
    rarith [pow_pos he 6]
  · rw [h.U_deriv hm]
    have hc : B ε t + 4 * t * deriv (B ε) t = 0 := by
      rw [(B_deriv hm).deriv]
      field_simp
      rw [ht]
      rarith
    have hd : t * deriv w t ≤ 2 := by
      subst t
      apply le_of_mul_le_mul_left _ hr
      have hf := h.flux_small hr hs
      unfold flux at hf
      rarith [hf]
    unfold U
    exact ⟨by rarith [hc, hw.1, ht0 * h.deriv_nonneg t], by rarith [hc, hw.2, hd]⟩

/-! ## Bubble data and geometry -/

def factor (c : V 3) (ε : ℝ) (w : ℝ → ℝ) (x : V 3) := U ε w (rho (x - c))

def bubble (time : ℝ) (c : V 3) (ε : ℝ) (w : ℝ → ℝ) : Data :=
  cmc (factor c ε w) (-(3 / 2) * time * ε) ((5 / 2) * time * ε)
    (fun x => Hopf.field ε (R ε) (x - c))

namespace Profile

variable (h : Profile (F ε) w) (he : 0 < ε)
  {c x : V 3} {time : ℝ}

include h he

lemma factor_cd (hx : rho (x - c) < 1) : ContDiffAt ℝ ∞ (factor c ε w) x :=
  (h.U_cd he ⟨rho_nonneg _, hx⟩).comp x
    (rho_cd.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))

lemma factor_pd (hx : rho (x - c) < 1) (i) :
    pd i (factor c ε w) x = deriv (U ε w) (rho (x - c)) * (2 * (x - c) i) :=
  ((rhoD c x i).comp ((h.U_cd he ⟨rho_nonneg _, hx⟩).differentiableAt
    (by decide)).hasDerivAt).eq

lemma factor_lap (hx : rho (x - c) < 1) :
    ∑ i, pd i (pd i (factor c ε w)) x =
      2 * (3 * deriv (U ε w) (rho (x - c)) +
        2 * rho (x - c) * deriv (deriv (U ε w)) (rho (x - c))) := by
  have hd := ((h.U_cd he ⟨rho_nonneg _, hx⟩).derivWithin (m := 1)
    (by decide)).differentiableAt (by decide)
  have near := (rho_cd.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    (x := x) |>.eventually (gt_mem_nhds hx)
  have heq i := ((((rhoD c x i).comp hd.hasDerivAt).mul ((yD c x i i).lm 2)).congr
    (g := pd i (factor c ε w)) (near.mono fun _ hy => h.factor_pd he hy i)).eq
  have hr : ∑ i, (x - c) i * (x - c) i = rho (x - c) := rfl
  simp only [heq, ↓reduceIte]
  tensor_ring! [hr]

lemma bubble_cd (hx : rho (x - c) < 1) :
    ContDiffAt ℝ ∞ (bubble time c ε w) x := by
  have hu := h.factor_cd he hx
  have hn : factor c ε w x ≠ 0 := (h.U_pos he (rho_nonneg _)).ne'
  have hb : ContDiffAt ℝ ∞ (fun y => Hopf.field ε (R ε) (y - c)) x :=
    (Hopf.field_cd _ _ _ (m_pos he (rho_nonneg _)).ne').comp (f := fun y => (ε, R ε, y - c)) x
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)))
  have hh : ContDiffAt ℝ ∞ (met (factor c ε w)) x := (hu.pow 4).smul contDiffAt_const
  exact hh.prodMk (((contDiffAt_const (c := -(3 / 2) * time * ε)).smul hh).add
    (((contDiffAt_const (c := (5 / 2) * time * ε)).mul ((hu.inv hn).pow 2)).smul hb))

lemma bubble_vac (hx : rho (x - c) < 1) (ht : time * time = 1) :
    (bubble time c ε w).VacAt x := by
  have hu := h.factor_cd he hx
  have hp : 0 < factor c ε w x := h.U_pos he (rho_nonneg _)
  have hm := m_pos he (rho_nonneg (x - c))
  have tt := Hopf.field_TT ε (R ε) c x hm.ne'
  unfold bubble
  refine ⟨cmc_valid _ _ hp tt, ?_, cmc_mom _ _ (hu.differentiableAt (by decide)) hp.ne' tt⟩
  rw [cmc_ham _ _ (hu.of_le (by decide)) hp.ne' tt,
    h.factor_lap he hx, h.U_lap he ⟨rho_nonneg _, hx⟩, Hopf.field_norm _ _ _ hm.ne']
  unfold factor at hp ⊢
  rw [Hopf.m, ← B_six hm]
  tensor_ring [ht, mul_inv_cancel₀ hp.ne']

omit h in
private lemma negative {u J s A : ℝ} (hs : ε ≤ 1 / 32) (ht : time * time = 1)
    (hp : 0 < u) (hu : u⁻¹ ≤ 2 * ε ^ 2) (hj : -(u ^ 6 * R ε ^ 2) ≤ J)
    (hside : s ≤ 1) (ha : A ∈ Icc 0 9) :
    time * (2 * (-(3 / 2) * time * ε) - 5 / 2 * time * ε * u⁻¹ ^ 6 * (R ε)⁻¹ ^ 2 * J) +
      s * 2 * u⁻¹ ^ 3 * (R ε)⁻¹ * A < 0 := by
  have hr := R_pos he
  have hb : -1 ≤ u⁻¹ ^ 6 * (R ε)⁻¹ ^ 2 * J := by
    field_simp; rarith [hj]
  have h₁ : time * (2 * (-(3 / 2) * time * ε) - 5 / 2 * time * ε * u⁻¹ ^ 6 * (R ε)⁻¹ ^ 2 * J)
      ≤ -ε / 2 := by
    rarith [ht * ε, ht * (ε * u⁻¹ ^ 6 * (R ε)⁻¹ ^ 2 * J), he * hb]
  have h₂ : s * 2 * u⁻¹ ^ 3 * (R ε)⁻¹ * A ≤ 144 * ε ^ 3 := calc
    _ ≤ 1 * 2 * (2 * ε ^ 2) ^ 3 * (R ε)⁻¹ * 9 := by
      have ⟨ha₀, ha₁⟩ := ha
      gcongr
    _ = _ := by unfold R; field_simp; ring
  rarith [h₁, h₂, he, he * pow_le_pow_left₀ he.le hs 2]

lemma expansion_neg (hs : ε ≤ 1 / 32) (ht : time * time = 1)
    (hx : rad (x - c) = R ε) {s} (hside : s ≤ 1) :
    expansion (bubble time c ε w) time s c x < 0 := by
  have hr := R_pos he
  have hρ : rho (x - c) = R ε ^ 2 := by rw [← hx]; exact (rad_sq _).symm
  have hsmall : 2 * R ε ≤ 1 := by
    unfold R; rarith [pow_le_pow_left₀ he.le hs 3]
  have hlo := rho_nonneg (x - c)
  have hhi : rho (x - c) < 1 := hρ ▸ pow_lt_one₀ hr.le (by rarith [hsmall]) (by decide)
  have hp : 0 < factor c ε w x := h.U_pos he hlo
  have hm := m_pos he hlo
  obtain ⟨hu, ha⟩ := h.equator he hρ hsmall
  rw [bubble, cmc_expansion _ _ ((h.factor_cd he hhi).differentiableAt (by decide))
    hp.ne' (Hopf.field_TT _ _ _ _ hm.ne') _ _ _ hx hr]
  refine negative he hs ht hp hu ?_ hside ?_
  · refine le_trans ?_ (Hopf.field_bound _ _ _ hm)
    rw [Hopf.m, ← B_six hm, hρ, neg_le_neg_iff]
    -- bound B by U
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← hρ]
    exact pow_le_pow_left₀ (B_pos he hm).le
      (le_add_of_nonneg_right (h.nonneg.trans (h.mono hlo))) _
  · convert ha using 1
    simp only [h.factor_pd he hhi]
    unfold factor
    have hy : ∑ i, (x - c) i * (x - c) i = rho (x - c) := rfl
    tensor_ring [hy]

end Profile

end Bubble

/-! ## Smooth convergence and conclusion -/

local notation "L" => 𝓝[>] (0 : ℝ)
local notation "I" => Ioo (0 : ℝ) 1

lemma eps_tendsto : Tendsto (fun ε => ε) L (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

def jet (w : ℝ → ℝ) (t : ℝ) := (w t, deriv w t)

variable {w : ℝ → ℝ → ℝ} {t : ℝ}

lemma jet_tendsto (hw : ∀ᶠ ε in L, Profile (F ε) (w ε)) (ht : t ∈ I) :
    Tendsto (fun z => jet (w z.1) z.2) (L ×ˢ 𝓝 t) (𝓝 (1, 0)) := by
  have hs : ∀ᶠ ε in L, 0 < ε ∧ 2 * ε ≤ 1 :=
    (eventually_mem_nhdsWithin).and
      ((eps_tendsto.const_mul 2).eventually (ge_mem_nhds (by norm_num)))
  have hf : Tendsto (fun ε => flux (w ε) 1) L (𝓝 0) := by
    have h := (eps_tendsto.const_mul 2).add ((eps_tendsto.pow 2).const_mul 32)
    norm_num at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (hw.mono fun ε hε => mul_nonneg (by norm_num) (hε.deriv_nonneg _)) ?_
    exact (hw.and hs).mono fun _ hε => hε.1.flux_bound hε.2.1 hε.2.2
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  have ev : ∀ᶠ z in L ×ˢ 𝓝 t, Profile (F z.1) (w z.1) ∧ z.2 ∈ Ico a 1 :=
    (tendsto_fst.eventually hw).and (tendsto_snd.eventually (Ico_mem_nhds hat ht.2))
  have h : Tendsto (fun z => flux (w z.1) 1 / a ^ 3) (L ×ˢ 𝓝 t) (𝓝 0) := by
    simpa [Function.comp_def] using (hf.div_const (a ^ 3)).comp tendsto_fst
  have h₁ := h.const_sub 1
  rw [sub_zero] at h₁
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (ev.mono fun _ hz => hz.1.lower ha hz.2)
    (ev.mono fun _ hz => (hz.1.mono hz.2.2.le).trans_eq hz.1.one)).prodMk_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (ev.mono fun _ hz => hz.1.deriv_nonneg _)
      (ev.mono fun _ hz => hz.1.deriv_le ha (Ico_subset_Icc_self hz.2)))

def rhs (z : ℝ × ℝ × ℝ × ℝ) :=
  (z.2.2.2, (F z.1 (z.2.1, z.2.2.1) - 3 * z.2.2.2) / (2 * z.2.1))

lemma rhs_cd (ht : t ∈ I) : ContDiffAt ℝ ∞ rhs (0, t, 1, 0) := by
  have hf : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ × ℝ × ℝ => F z.1 (z.2.1, z.2.2.1)) (0, t, 1, 0) :=
    (F_cd (by simpa [R] using ht.1) (by simp [B])).comp
      (f := fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.1)) (0, t, 1, 0) (by fun_prop)
  unfold rhs
  fun_prop (disch := exact mul_ne_zero (by norm_num) ht.1.ne')

lemma rhs_deriv {ε v} (h : Profile (F ε) v) (ht : t ∈ I) :
    HasDerivAt (jet v) (rhs (ε, t, jet v t)) t := by
  have hi := Ioo_subset_Ico_self ht
  have hd := ((h.cd _ hi).derivWithin (m := 1)
    (by decide)).differentiableAt (by decide)
  have he : rhs (ε, t, jet v t) = (deriv v t, deriv (deriv v) t) :=
    Prod.ext rfl ((div_eq_iff (mul_ne_zero (by norm_num) ht.1.ne')).mpr
      (by dsimp [jet]; rw [← h.lap t hi]; ring))
  rw [he]; exact (h.diff t).hasDerivAt.prodMk hd.hasDerivAt

lemma smooth_limit (hw : ∀ᶠ ε in L, Profile (F ε) (w ε)) (ht : t ∈ I) :
    TendsCAt ∞ L w (fun _ => 1) t := by
  suffices TendsCAt ∞ L (fun ε => jet (w ε)) (fun _ => (1, 0)) t from this.fst
  have h := jet_tendsto hw ht
  have hd : ∀ᶠ z in L ×ˢ 𝓝 t, HasDerivAt (jet (w z.1)) (rhs (z.1, z.2, jet (w z.1) z.2)) z.2 := by
    filter_upwards [tendsto_fst.eventually hw, tendsto_snd.eventually
      (isOpen_Ioo.eventually_mem ht)] with z hz ht using rhs_deriv hz ht
  refine TendsCAt.infty ?_
  intro n
  induction n with
  | zero =>
    exact TendsCAt.zero h (hd.mono fun _ hz => hz.continuousAt)
      (Eventually.of_forall fun _ => continuousAt_const)
  | succ n ih =>
    have hh := ((tendsCAt_const eps_tendsto).prodMk (tendsCAt_id.prodMk ih)).andThen
      ((rhs_cd ht).of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ × ℝ)) := ContinuousLinearMap.toSpanSingletonCLE
    refine TendsCAt.succ_of_hasFDerivAt h ?_ ?_ (hh.andThen e.contDiff.contDiffAt.tendsCAt)
    · exact hd
    · exact Eventually.of_forall fun y =>
        (show HasDerivAt (fun _ => ((1, 0) : ℝ × ℝ)) (rhs (0, y, 1, 0)) y from
          (by rw [show rhs (0, y, 1, 0) = 0 by simp [rhs, F]]; exact hasDerivAt_const y _))

lemma bubble_limit (hw : ∀ᶠ ε in L, Profile (F ε) (w ε)) (time : ℝ) (c : V 3)
    {x : V 3} (hx : rho (x - c) ∈ I) :
    TendsCAt ∞ L (fun ε => bubble time c ε (w ε)) Data.euclidean x := by
  have he := tendsCAt_const (n := ∞) (x := x) eps_tendsto
  have hy := (contDiffAt_id.sub (contDiffAt_const (c := c))).tendsCAt (x := x) (n := ∞) (l := L)
  have ht := hy.andThen rho_cd.contDiffAt.tendsCAt
  have hm : 0 < R 0 ^ 2 + rho (x - c) := add_pos_of_nonneg_of_pos (sq_nonneg _) hx.1
  have hb := (he.prodMk ht).andThen (B_cd hm).tendsCAt
  have hu : TendsCAt ∞ L (fun ε => factor c ε (w ε)) (fun _ => 1) x := by
    have h := hb.add (ht.andThen (smooth_limit hw hx))
    simp only [B, zero_div, zero_add] at h
    exact h
  have hr := he.andThen (show ContDiffAt ℝ ∞ R 0 from contDiffAt_id.pow 3).tendsCAt
  have hp := (he.prodMk (hr.prodMk hy)).andThen (Hopf.field_cd _ _ _ hm.ne').tendsCAt
  have h₁ := (hu.pow 4).smul (contDiffAt_const (c := (1 : Mat 3 3))).tendsCAt
  have h₂ := (((contDiffAt_const (c := -(3 / 2) * time)).tendsCAt.mul he).smul h₁).add
    ((((contDiffAt_const (c := (5 / 2) * time)).tendsCAt.mul he).mul
      ((hu.inv one_ne_zero).pow 2)).smul hp)
  have h := h₁.prodMk h₂
  simp only [one_pow, one_smul, mul_zero, zero_mul, zero_smul, zero_add] at h
  exact h

public theorem donor_api : API := by
  have he : ∀ᶠ ε in L, 0 < ε := eventually_mem_nhdsWithin
  classical
  let w ε := if h : 0 < ε then (solve h).choose else 0
  have hw : ∀ᶠ ε in L, Profile (F ε) (w ε) :=
    he.mono fun ε h => by simpa [w, h] using (solve h).choose_spec
  constructor
  intro B hr n δ time hδ ht
  have ht' : time * time = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hl {y : V 3} (hy : rad y ≤ 4 * B.r) : rho y < 1 := by
    rw [rho, ← rad_sq]
    exact pow_lt_one₀ (rad_nonneg _) (hy.trans_lt hr) (by decide)
  let d ε := bubble time B.c ε (w ε)
  have hd : ∀ᶠ ε in L, Insert.Donor B n δ (d ε) := by
    refine Insert.eventually_donor n hδ ?_ ?_
    · filter_upwards [he, hw] with ε he hw
      exact ⟨fun x hx => (hw.bubble_cd he (hl (le_of_lt hx))).contDiffWithinAt,
        fun x hx => hw.bubble_vac he (hl (le_of_lt hx)) ht'⟩
    · intro x hx
      refine bubble_limit hw _ _ ⟨?_, hl hx.2⟩
      rw [rho, ← rad_sq]; exact pow_pos (B.pos.trans_le hx.1) _
  have hs := eps_tendsto.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
  have hi : ∀ᶠ ε in L, R ε < B.r :=
    (eps_tendsto.pow 3).eventually (gt_mem_nhds (by simpa using B.pos))
  obtain ⟨ε, he, hw, hd, hs, hi⟩ := (he.and (hw.and (hd.and (hs.and hi)))).exists
  exact ⟨d ε, ⟨B.c, R ε, R_pos he⟩, hd, fun x hx => lt_of_le_of_lt hx hi,
    fun x hx => ⟨hw.expansion_neg he hs ht' hx le_rfl, hw.expansion_neg he hs ht' hx (by norm_num)⟩⟩

end Joint.Trap
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Trap.donor_api
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
