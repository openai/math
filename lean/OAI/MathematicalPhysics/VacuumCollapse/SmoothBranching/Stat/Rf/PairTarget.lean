module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOXHat
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairRapid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak.PairVoices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Rapid covariance calculus

Slot-action estimates and diagonal evaluation on the target covariance
(Rf2.5, Rf7). Keep the volume normalization throughout. The targets
are actual Galerkin pairs.

For left actions: use ordinary composition at all orders (scaling
the rapid symbol by powers of the frequency). For right
actions transpose at principal order.

Also compare the diagonal value to a fiber integral. Use this for
the mean cancellation: the target covariance seen by quadratic
vertices gives the corresponding symbol stress up to a full order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "N" => Freq.N

variable {I J K : Type} {m r : ℝ}

namespace SmoothFast

variable [Freq] {T U V' : Hy (FPair I J)} {C : Hy ℝ}

lemma sub_trans (h : SmoothFast (T-U) C) (g : SmoothFast (U-V') C) : SmoothFast (T-V') C := by
  simpa using h.add g

lemma sub_symm (h : SmoothFast (T-U) C) : SmoothFast (U-T) C := by simpa using h.neg

lemma of_sub (h : SmoothFast U C) (g : SmoothFast (T-U) C) : SmoothFast T C := by
  simpa using g.add h

lemma cong_order (h : SmoothFast T (N^m)) (e : m = r) : SmoothFast T (N^r) := e ▸ h

lemma of_product (h : SmoothFast T (N^m*N^r)) : SmoothFast T (N^(m+r)) :=
  h.trans (.of_ev_eq (Freq.huge.pos.mono fun hp => (Real.rpow_add hp _ _).symm))

variable [Fintype I] [Fintype J] [Fintype K] [SmoothFastAPI] [Later]

lemma sub_left {A : Hy (FOp 3 I K)} (h : SmoothFast (T-U) (N^m)) (g : StdOp sharp r A) :
    SmoothFast (onFst (Port J) A T - onFst (Port J) A U) (N^(m+r)) := by
  simpa only [map_sub, add_comm r] using (h.left g).of_product

lemma sub_right {B : Hy (FOp 3 J K)} (h : SmoothFast (T-U) (N^m)) (g : StdOp sharp r B) :
    SmoothFast (onSnd (Port I) B T - onSnd (Port I) B U) (N^(m+r)) := by
  simpa only [map_sub, add_comm r] using (h.right g).of_product

end SmoothFast

/-! ## Principal actions -/

namespace CovCalc

variable [Fintype I] [Fintype J] [Fintype K]

lemma swap_raw (a : MSym 3 J I) :
    swapPair (raw a) = toPair (qt 1 (swapSym a)) := by
  funext ⟨⟨k, j⟩, ⟨l, i⟩⟩
  simp only [swapPair_apply, raw, LinearMap.comp_apply, toPair_apply, Prod.swap, revFreq, mat_qt,
    sub_neg_eq_add, qtCenter_zero, qtCenter_one, freq_neg, add_comm l]
  rfl

lemma swap_symb {b : Hy (MSym 3 I J)} (hb : Symb sharp 1 0 m b) :
    Symb sharp 1 0 m (swapSym b) :=
  .matrix fun i j => (reflect_symb hb).entry j i

variable [Freq] {a : Hy (MSym 3 J I)}

lemma swap (ha : RapidSym m a) : RapidSym m (swapSym a) := ha.reflect.transpose

lemma left_mul (ha : RapidSym m a) {b : Hy (MSym 3 I K)} (hb : Symb sharp 1 0 r b) :
    RapidSym (m+r) (fun z => b z * a z) :=
  (ha.mat_mul_left hb).cong_order (add_comm ..)

lemma right_mul_swap (ha : RapidSym m a) {b : Hy (MSym 3 J K)} (hb : Symb sharp 1 0 r b) :
    RapidSym (m+r) (fun z => a z * swapSym b z) :=
  ha.mat_mul (swap_symb hb)

lemma scaled (ha : RapidSym m a) (s : ℝ) :
    Symb sharp 1 0 (m+s) ((↑(N^s : ℝ) : ℂ) • a) := by
  simpa only [Complex.coe_smul] using ha s

variable [QTAPI]

lemma raw_fast (ha : RapidSym m a) : SmoothFast (raw a) (N^m) :=
  Streak.fast_of_std m fun s => by simpa only [map_smul] using (scaled ha s).std 0

lemma change_raw (ha : RapidSym m a) (t : ℝ) :
    SmoothFast (toPair (qt t a) - raw a) (N^(m-1)) := by
  simp only [raw, LinearMap.comp_apply, ← map_sub]
  refine Streak.fast_of_std _ fun s => ?_
  rw [show m-1+s = m+s-1 by ring]
  simpa only [map_smul, smul_sub] using ((scaled ha s).leading t).sub_quant 0

lemma left_raw (ha : RapidSym m a) {b : Hy (MSym 3 I K)} {A : Hy (FOp 3 I K)}
    (hA : Leading sharp r A b) :
    SmoothFast (onFst (Port J) A (raw a) - raw (fun z => b z * a z)) (N^(m+r-1)) := by
  simp only [raw, LinearMap.comp_apply, ← toPair_comp, ← map_sub]
  refine Streak.fast_of_std _ fun s =>
    ((hA.comp ((scaled ha s).leading 0)).2.congr ?_).cong_order (by ring)
  filter_upwards with i
  rw [map_smul, LinearMap.comp_smul, smul_sub, ← map_smul]
  congr 2
  funext z
  simp only [Pi.smul_apply, Matrix.mul_smul]

variable [SmoothFastAPI] [Later]

lemma cut (ha : RapidSym m a) (s : ℝ) :
    SmoothFast (target N a - raw a) (N^s) := by
  simp only [target_raw]
  have g := raw_fast ha
  have e (t) := ((g.right_lpLow (t-m)).of_product).cong_order (sub_add_cancel t m)
  exact (((g.of_sub (e m)).left_lpLow (s-m)).of_product.cong_order (sub_add_cancel s m)).sub_trans
    (e s)

lemma fast (ha : RapidSym m a) : SmoothFast (target N a) (N^m) :=
  (raw_fast ha).of_sub (cut ha m)

lemma swap_fast (ha : RapidSym m a) :
    SmoothFast (swapPair (target N a) - target N (swapSym a)) (N^(m-1)) := by
  have h := (cut ha (m-1)).swap
  simp only [map_sub, swap_raw] at h
  exact (h.sub_trans (change_raw (swap ha) 1)).sub_trans (cut (swap ha) _).sub_symm

lemma left_fast (ha : RapidSym m a) {b : Hy (MSym 3 I K)} {A : Hy (FOp 3 I K)}
    (hA : Leading sharp r A b) :
    SmoothFast (onFst (Port J) A (target N a) - target N (fun z => b z * a z))
      (N^(m+r-1)) :=
  (((cut ha (m-1)).sub_left hA.std).cong_order (by ring)).sub_trans
    ((left_raw ha hA).sub_trans (cut (left_mul ha hA.1) _).sub_symm)

lemma right_fast (ha : RapidSym m a) {b : Hy (MSym 3 J K)} {B : Hy (FOp 3 J K)}
    (hB : Leading sharp r B b) :
    SmoothFast (onSnd (Port I) B (target N a) - target N (fun z => a z * swapSym b z))
      (N^(m+r-1)) := by
  suffices SmoothFast
      (swapPair (onSnd (Port I) B (target N a) - target N (fun z => a z * swapSym b z)))
      (N^(m+r-1)) from this.swap
  simp only [map_sub, swapPair_onSnd]
  refine (((swap_fast ha).sub_left hB.std).cong_order (by ring)).sub_trans
    ((left_fast (swap ha) hB).sub_trans ?_)
  have e (a : MSym 3 J I) (b : MSym 3 J K) :
      swapSym (fun z => a z * swapSym b z) = (fun z => b z * swapSym a z) := by
    funext z
    simp [swapSym, Matrix.transpose_mul]
  simpa only [e] using (swap_fast (right_mul_swap ha hB.1)).sub_symm

end CovCalc

theorem target_api [QTAPI] [SmoothFastAPI] : TargetAPI where
  fast := CovCalc.fast
  swap := CovCalc.swap
  swap_fast := CovCalc.swap_fast
  left_mul ha hb := CovCalc.left_mul ha hb
  right_mul_swap ha hb := CovCalc.right_mul_swap ha hb
  left_fast := CovCalc.left_fast
  right_fast := CovCalc.right_fast

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.target_api

/-! ## Diagonal and quadrature

For the uncut quantization, each spatial frequency of the diagonal
is precisely a Riemann sum; use the error with just one derivative.
Our quadrature lemma also establishes summability from the
oscillation bound. The scale in frequency space is N, and we have
enough decay to pay for volume (`weight`).
-/

namespace Fiber

open MeasureTheory
open scoped Real

local notation "τ" => (2*Real.pi)

lemma quadrature_grid {f : V 3 → ℂ} {g : V 3 → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (ho : ∀ x y, ‖x-y‖ ≤ 1 → ‖f x - f y‖ ≤ g y) :
    Summable (fun k => f (grid k)) ∧
    ‖(∑' k, f (grid k)) - ∫ x, f x‖ ≤ ∫ x, g x := by
  have h : ∀ᵐ x ∂tvol, Summable (fun k => f (grid k)) ∧
      ‖(∑' k, f (grid k)) - periodSum f x‖ ≤ periodSum g x := by
    filter_upwards [ae_summable_period hf, ae_summable_period hg,
      ae_restrict_mem measurableSet_Icc] with x fx gx hx
    have hx' : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      by rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]; exact hx.2 i
    have b (k) := ho (grid k) (x + grid k) (by simpa)
    have s := gx.of_norm.of_norm_bounded b
    have s' : Summable (fun k => f (grid k)) := by simpa using s.add fx.of_norm
    exact ⟨s', (s'.hasSum.sub fx.of_norm.hasSum).norm_le_of_bounded gx.of_norm.hasSum b⟩
  have b := norm_integral_le_of_norm_le (f := fun x => _ - periodSum f x)
    (integrable_periodSum hg) (h.mono fun _ hx => hx.2)
  rw [integral_sub (integrable_const _) (integrable_periodSum hf),
    integral_periodSum hf, integral_periodSum hg, integral_const] at b
  exact ⟨h.exists.choose_spec.1, by simpa using b⟩

def bell (x : V 3) := brk x ^ (-4:ℝ)
def weight (p : ℝ) (x : V 3) := bell (p⁻¹ • x)
def mass := (τ^3)⁻¹ * ∫ x, bell x

lemma weight_pos (p : ℝ) (x : V 3) : 0 < weight p x :=
  Real.rpow_pos_of_pos (brk_pos _) _

lemma weight_integrable {p : ℝ} (hp : 0 < p) : Integrable (weight p) :=
  (integrable_brk (by norm_num)).comp_smul (inv_ne_zero hp.ne')

lemma dim : Module.finrank ℝ (V 3) = 3 := by simp [V]

lemma weight_integral {p : ℝ} (hp : 0 < p) :
    ∫ x, weight p x = p^3 * ∫ x, bell x := by
  unfold weight
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := (inv_pos.mpr hp).le),
    dim, inv_pow, inv_inv, smul_eq_mul]

lemma quadrature {p C : ℝ} (hp : 0 < p) {f : V 3 → ℂ} (hf : Integrable f)
    (ho : ∀ x y, ‖x-y‖ ≤ τ → ‖f x - f y‖ ≤ C * weight p y) :
    Summable (fun k => f (freq k)) ∧
      ‖(p^3)⁻¹ • (∑' k, f (freq k)) - ((τ*p)^3)⁻¹ • ∫ x, f x‖ ≤ C * mass := by
  have ht : 0 < τ := by positivity
  obtain ⟨s, b⟩ := quadrature_grid (hf.comp_smul ht.ne')
    (((weight_integrable hp).const_mul C).comp_smul ht.ne') (by
      intro x y h
      apply ho
      rwa [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_le_iff_le_one_right ht])
  refine ⟨s, ?_⟩
  rw [Measure.integral_comp_smul_of_nonneg _ f _ (hR := ht.le), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg _ _ _ (hR := ht.le), dim, weight_integral hp,
    smul_eq_mul] at b
  rw [mul_pow, mul_inv_rev, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (pow_pos hp _)]
  exact b.trans (le_of_eq (by unfold mass; ring))

variable [Fintype I] [Fintype J]

structure Regular (a : MSym 3 J I) : Prop where
  per : ∀ y, TPer (fun x => a (x, y))
  continuous : Continuous a
  majorant : ∃ g : V 3 → ℝ, Integrable g ∧ ∀ x y, ‖a (x, y)‖ ≤ g y

namespace Regular

variable {a : MSym 3 J I} (h : Regular a)
include h

lemma integrable (x) : Integrable (fun y => a (x, y)) :=
  let ⟨_, hi, hb⟩ := h.majorant
  hi.mono' (h.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall (hb x))

lemma pair_per (p) : TPer (pairMean p a) := by
  intro x k
  unfold pairMean fiberMean
  simp only [show ∀ y, a (x + grid k, y) = a (x, y) from fun y => h.per y x k]

lemma pair_cont (p) : Continuous (pairMean p a) := by
  obtain ⟨g, hi, hb⟩ := h.majorant
  have c : Continuous (fiberMean p a) := by
    unfold fiberMean
    exact (continuous_of_dominated (fun x => (h.integrable x).1)
      (fun x => .of_forall (hb x)) hi
      (.of_forall fun _ => h.continuous.comp (continuous_id.prodMk continuous_const))).const_smul
        ((τ*p)^3)⁻¹
  exact continuous_pi fun _ => c.matrix_elem _ _

lemma fubini (p d i j) :
    Integrable (fun y => xhat a d y i j) ∧
      vanalyze (pairMean p a) (d, i, j) =
        ((τ*p)^3)⁻¹ • ∫ y, xhat a d y i j := by
  let F x y := osc (-d) x * a (x, y) i j
  have cont := h.continuous.matrix_elem i j
  have hf : Integrable (Function.uncurry F) (tvol.prod volume) := by
    obtain ⟨g, hi, hb⟩ := h.majorant
    refine (hi.comp_snd tvol).mono'
      (((continuous_osc _).comp continuous_fst).mul cont).aestronglyMeasurable
      (.of_forall fun z => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_osc, one_mul]
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hb z.1 z.2)
  have ex (y) : xhat a d y i j = ∫ x, F x y ∂tvol :=
    analyze_eq (integrable_tvol (cont.comp (continuous_id.prodMk continuous_const))) d
  simp only [ex]
  refine ⟨hf.integral_prod_right, ?_⟩
  change analyze (fun x => pairMean p a x (i, j)) d = _
  rw [analyze_eq (integrable_tvol (continuous_pi_iff.mp (h.pair_cont p) _)),
    ← integral_integral_swap hf, ← integral_smul]
  congr 1
  funext x
  unfold pairMean fiberMean F
  have e : (∫ y, a (x, y)) i j = ∫ y, a (x, y) i j :=
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.integral_comp_comm
      (h.integrable x)).symm
  rw [Matrix.smul_apply, e, integral_const_mul, mul_smul_comm]

lemma error {p C : ℝ} (hp : 0 < p) (d i j)
    (ho : ∀ x y, ‖x-y‖ ≤ τ → ‖xhat a d x i j - xhat a d y i j‖ ≤ C * weight p y) :
    ‖(pairDiag p (CovCalc.raw a) - vanalyze (pairMean p a)) (d, i, j)‖ ≤ C * mass := by
  obtain ⟨hi, e⟩ := h.fubini p d i j
  obtain ⟨s, b⟩ := quadrature hp hi ho
  have r (k) : CovCalc.raw a ((k, i), (d-k, j)) = xhat a d (freq (k-d)) i j := by
    simp [CovCalc.raw, toPair_apply, revFreq, mat_qt, qtCenter_zero]
  rw [Pi.sub_apply, e, pairDiag_apply]
  simp_rw [r]
  have hs := (Equiv.subRight d).hasSum_iff.mpr s.hasSum
  change HasSum (fun k => xhat a d (freq (k-d)) i j) _ at hs
  rw [hsum_eq_of_hasSum hs]
  exact b

end Regular

/-! ### Quadrature estimate on rapid symbols -/

variable [Freq]

lemma spread {z y : Hy (V 3)} (h : Ev (‖z-y‖ ≤ τ)) :
    brk (N⁻¹ • y) ≲ 1 ∨ brk (N⁻¹ • y) ≲ brk z / N := by
  have g : ‖y‖ ≲ brk z := by
    have b : ‖y‖ ≲ (τ+1)*brk z := by
      refine Bound.of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [h] with i h
      linarith [norm_le_brk z, norm_sub_norm_le y z, norm_sub_rev y z,
        mul_le_mul_of_nonneg_left (one_le_brk z) (by positivity : 0 ≤ τ)]
    ugrow [b]
  have t : ((Fintype.card (Fin 3) : ℝ)*‖N⁻¹ • y‖) ≲ brk z / N := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [g]
  have b := Bound.of_le (.of_forall (brk_pos _).le) (.of_forall (brk_le (N⁻¹ • y)))
  by_cases e : brk z / N ≲ 1
  · exact .inl (b.trans (.add .rfl (t.trans e)))
  · exact .inr (b.trans (.add (StrictBound.bound e) t))

lemma price_weight {z y : Hy (V 3)} (m : ℝ) {b : Hy ℝ} (h : Ev (‖z-y‖ ≤ τ))
    (g : ∀ d : ℝ, N^d * b ≲[sharp] brk z ^ (m+d)) :
    b ≲[sharp] N^m * weight N y := by
  unfold weight bell
  have p := Freq.huge.pos
  have q : Ev (0 < brk z) := .of_forall (brk_pos _)
  have q' : Ev (0 < brk (N⁻¹ • y)) := .of_forall (brk_pos _)
  rcases spread h with w | w
  · ugrow [g (-m), p, q, q', w]
  · ugrow [g (-m-4), p, q, q', w]

variable {a : Hy (MSym 3 J I)}

lemma regular (ha : RapidSym m a) : Ev (Regular a) := by
  obtain ⟨C, _, _, h⟩ := sharp.uniform (fun _ => True) (fun z => ‖a z‖)
    (fun z => N^m * weight N z.2) (by
      intro z _
      refine price_weight (z := z.2) m (.of_forall (by intro; rw [sub_self, norm_zero]; positivity)) ?_
      intro d
      have b := (ha d).val z
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] at b
      ugrow [b])
  have hc := ha.basic.cd (j := 1) le_top
  filter_upwards [ha.per, hc, h, Freq.huge.pos] with i hp hc h hn
  refine ⟨hp, hc.continuous, _, ((weight_integrable hn).const_mul (N^m)).const_mul C,
    fun x y => ?_⟩
  simpa only [abs_norm, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn _) (weight_pos _ _))]
    using h (x, y) trivial

variable [QTAPI]

lemma hat_bound (ha : RapidSym m a) {z y : Hy (V 3)} (h : Ev (‖z-y‖ ≤ τ))
    (d : Hy (Λ 3)) (hr : 0 ≤ r) :
    ‖xhat a d z‖ ≲[sharp] N^m * brk (freq d) ^ (-r) * weight N y := by
  have g := price_weight m (b := ‖xhat a d z‖ * brk (freq d) ^ r) h (by
    intro s
    have b := QTAPI.xhat_decay (CovCalc.scaled ha s) QTGood.standard d z hr
    simp only [xhat_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero] at b
    ugrow [b])
  ugrow [g, show Ev (0 < brk (freq d)) from .of_forall (brk_pos _)]

def slope (a : MSym 3 J I) d x y t :=
  ∑ i : Fin 3, ((↑((x-y) i) : ℂ) • xhat (pξ i a) d (y + (t:ℝ) • (x-y)))

lemma slope_bound (ha : RapidSym m a) (d : Hy (Λ 3)) (hr : 0 ≤ r)
    {x y : Hy (V 3)} (h : Ev (‖x-y‖ ≤ τ)) {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    ‖slope a d x y t‖ ≲[sharp] N^(m-1) * brk (freq d) ^ (-r) * weight N y := by
  have hz : Ev (‖y+t • (x-y) - y‖ ≤ τ) := by
    filter_upwards [h, ht] with j h ht
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h
  unfold slope
  generalize (Finset.univ : Finset (Fin 3)) = u
  induction u using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact .zero
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      (.add ?_ ih)
    have g : ‖(x-y) i‖ ≲[sharp] 1 :=
      .trans (.of_le (.of_forall (norm_nonneg _))
        (h.mono fun h => (norm_le_pi_norm ..).trans h)) (.const _)
    simpa only [norm_smul, Complex.norm_real, one_mul] using
      g.mul (hat_bound (ha.pξ i) hz d hr)

lemma entry (ha : RapidSym m a) (d : Hy (Λ 3)) (hr : 0 ≤ r) (i j) :
    ‖(pairDiag N (CovCalc.raw a) - vanalyze (pairMean N a)) (d, i, j)‖ ≲[sharp]
      N^(m-1) * brk (freq d)^(-r) := by
  let B : Hy ℝ := N^(m-1) * brk (freq d)^(-r)
  obtain ⟨C, hC, _, h⟩ := sharp.uniform
    (fun (x, y, t) => ‖x-y‖ ≤ τ ∧ t ∈ Set.Icc 0 1)
    (fun (x, y, t) => ‖slope a d x y t‖)
    (fun (_, y, _) => B * weight N y)
    (fun _ h => slope_bound ha d hr (h.mono And.left) (h.mono And.right))
  have b : C*B*mass ≲[sharp] B := by ugrow [sharp.bound_one.mpr hC]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) b
  filter_upwards [regular ha, h, ha.basic.cd (j := 1) le_top, Freq.huge.pos] with _ g h cd hn
  refine g.error hn d i j (fun x y he => ?_)
  have hb (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖slope a d x y t‖ ≤ C*B*weight N y := by
    have p : 0 < B := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos (brk_pos _) _)
    simpa only [abs_norm, abs_of_pos (mul_pos p (weight_pos ..)), ← mul_assoc] using
      h (x, y, t) ⟨he, ht⟩
  have diff (t : ℝ) : HasDerivAt (fun t => xhat a d (y+t • (x-y))) (slope a d x y t) t :=
    xhat_line cd d y (x-y) t
  have b' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (diff t).hasDerivWithinAt) hb
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  refine (Matrix.norm_entry_le_entrywise_sup_norm (xhat a d x - xhat a d y)).trans ?_
  simpa using b'

lemma approx (ha : RapidSym m a) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (CovCalc.raw a) - vanalyze (pairMean N a)) (N^(m-1)) := by
  refine RBall.vsob_mono ?_ (.of_forall (le_max_right 0 s))
  let r := max 0 s
  refine rBall_fiber_iff.mpr fun (i, j) => ?_
  refine ((Streak.tail_mass r).dom_mul (c := N^(m-1)) ?_).trans (.of_ev_eq (.of_forall (mul_one _)))
  intro d
  simp only [Streak.tail_norm, Streak.span, pr_apply, ← neg_add']
  have g := entry ha d (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_max_left 0 s)) i j
  exact (.mul .rfl g : sharp.Bound _ _).trans (.of_ev_eq (.of_forall (mul_left_comm ..)))

variable [SmoothFastAPI] [Later]

lemma mean_ball (ha : RapidSym m a) (s : ℝ) :
    OBall sharp (vsob s) (vanalyze (pairMean N a)) (N^m) := by
  have b : N^(m-1) ≲[sharp] N^m := by ugrow [Freq.large, Freq.huge.pos]
  simpa only [sub_sub_cancel] using ((CovCalc.raw_fast ha).diag s).sub ((approx ha s).trans b)

lemma diag_target (ha : RapidSym m a) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (target N a) - vanalyze (pairMean N a)) (N^(m-1)) := by
  simpa only [map_sub, sub_add_sub_cancel] using
    ((CovCalc.cut ha (m-1)).diag s).add (approx ha s)

lemma synth (ha : RapidSym m a) :
    Ev (vsynth (vanalyze (pairMean N a)) = pairMean N a) := by
  filter_upwards [regular ha, (mean_ball ha 2).fits] with i g b
  exact vsynth_vanalyze (g.pair_per N) (g.pair_cont N) (b.summable_vsob (by norm_num))

end Fiber

theorem fiber_mean_api [QTAPI] [SmoothFastAPI] : FiberMeanAPI where
  synth_mean := Fiber.synth
  mean_integrable ha := (Fiber.regular ha).mono fun g => g.integrable
  mean_ball := Fiber.mean_ball
  diag_target := Fiber.diag_target

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.fiber_mean_api

/-! ## Mean cancellation (Rf2.5, Rf7)

Each quadratic atom is a diagonal of the pair after the two
input slot actions, followed by a coefficient and output slot.
If input slot orders sum to −1 this is already small. When they
sum to zero the stress symbol is the frozen expression obtained
by inserting principal symbols at opposite frequencies. Use this
with an output slot including Galerkin cutoff.
-/

namespace MeanCancel

open MeasureTheory Streak

variable {L M : Type}

section
variable [Freq] [Fintype M]

structure Accounts (T : Hy (FPair I I)) (W : Hy (FOp 3 M I))
    (F : Hy (Quadratic I)) (f : Hy (PS 3 → Arr M)) : Prop where
  int : Ev (∀ x, Integrable (fun y => f (x, y)))
  error : OBall sharp (vsob 1) (imprint N F T - W (vanalyze (fiberMean N f))) N⁻¹

variable {T : Hy (FPair I I)} {W : Hy (FOp 3 M I)}
  {F G : Hy (Quadratic I)} {f g : Hy (PS 3 → Arr M)}

lemma Accounts.congr (h : Accounts T W @F f) (e : Ev (f = g)) :
    Accounts T W @F g :=
  ⟨(h.int.and e).mono fun ⟨h,e⟩ => by rwa [← e],
   h.error.congr (e.mono fun e => by rw [e])⟩

lemma Accounts.add (h : Accounts T W @F f) (k : Accounts T W @G g) :
    Accounts T W (F+G) (f+g) := by
  refine ⟨(h.int.and k.int).mono fun ⟨h,k⟩ x => (h x).add (k x), (h.error.add k.error).congr ?_⟩
  filter_upwards [h.int, k.int] with i h k
  have e : fiberMean N (f+g) = fiberMean N f + fiberMean N g := by
    funext x
    simp only [Pi.add_apply, fiberMean, integral_add (h x) (k x), smul_add]
  rw [map_add, LinearMap.add_apply, e, map_add, map_add, sub_add_sub_comm]

lemma Accounts.skip (h : Accounts T W @F 0) (k : Accounts T W @G g) :
    Accounts T W (F+G) g :=
  (h.add k).congr (.of_forall (zero_add _))

lemma Accounts.smul (h : Accounts T W @F f) (c : ℂ) :
    Accounts T W (c • F) (c • f) := by
  refine ⟨h.int.mono fun h x => (h x).smul c, ?_⟩
  have e (f : PS 3 → Arr M) (p : ℝ) : fiberMean p (c • f) = c • fiberMean p f := by
    funext x
    simp only [Pi.smul_apply, fiberMean, integral_smul, smul_comm c]
  simpa only [map_smul, LinearMap.smul_apply, e, ← smul_sub, one_mul] using
    h.error.smul (a := c) (.const _)

lemma small (h : OBall sharp (vsob 1) (imprint N F T) N⁻¹) :
    Accounts T W @F 0 := by
  refine ⟨.of_forall fun _ => integrable_zero .., ?_⟩
  have e (p : ℝ) : fiberMean p (0 : PS 3 → Arr M) = 0 := by
    funext x
    simp [fiberMean]
  simpa only [e, map_zero, sub_zero]

end

variable [Fintype I] [Fintype J] [Fintype K]

def entries : Matrix J K ℂ →ₗ[ℂ] Arr (J × K) :=
  LinearMap.pi fun p => Matrix.entryLinearMap ℂ ℂ p.1 p.2

def pack (c : Ink M (J × K)) (u : MSym 3 K J) (z : PS 3) :=
  c z.1 *ᵥ entries (u z)

lemma mean_pack [Fintype M] {u : MSym 3 K J} (hu : Fiber.Regular u)
    (c : Ink M (J × K)) (p : ℝ) :
    (∀ x, Integrable (fun y => pack c u (x, y))) ∧
    fiberMean p (pack c u) = fieldMul c (pairMean p u) := by
  let D x := (((c x).mulVecLin ∘ₗ entries).restrictScalars ℝ).toContinuousLinearMap
  refine ⟨fun x => (D x).integrable_comp (hu.integrable x), ?_⟩
  funext x
  unfold pairMean fiberMean
  let a := ((2*Real.pi*p)^3)⁻¹
  change a • (∫ y, D x (u (x, y))) = D x (a • (∫ y, u (x, y)))
  rw [(D x).integral_comp_comm (hu.integrable x), map_smul]

def load (q : MSym 3 I I) (t : ℝ) (A : Slot I J) (B : Slot I K) : MSym 3 K J :=
  fun z => A.top t z * (q z * swapSym (B.top t) z)

lemma load_cut {q : MSym 3 I I} (hq : ∀ z, eucl z.2 ≤ 3 → q z = 0)
    (t : ℝ) (A : Slot I J) (B : Slot I K) :
    load q t A B =
      (fun z => homCut (A.top t) z * (q z * swapSym (homCut (B.top t)) z)) := by
  funext z
  unfold load swapSym
  rcases le_total (eucl z.2) 3 with h|h
  · rw [hq z h, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  · have p := le_trans (by norm_num : (2:ℝ) ≤ 3) h
    rw [homCut_eq p, homCut_eq (by simpa only [eucl_neg] using p)]

omit [Fintype J] in
lemma unit_col (a : Matrix J I ℂ) (i : I) (j : J) :
    (a *ᵥ unit i) j = a j i := by
  classical
  simp [Matrix.mulVec, dotProduct, unit_apply]

lemma entries_load (q : MSym 3 I I) (t : ℝ) (A : Slot I J) (B : Slot I K) (z : PS 3) :
    entries (load q t A B z) =
      ∑ i, ∑ j, q z i j •
        outer (A.top t z *ᵥ unit i) (B.top t (z.1, -z.2) *ᵥ unit j) := by
  funext p
  change (load q t A B z) p.1 p.2 = _
  simp only [load, swapSym, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, outer_apply, unit_col, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

lemma pack_load (c : Ink M (J × K)) (q : MSym 3 I I) (t : ℝ) (A : Slot I J) (B : Slot I K)
    (z : PS 3) :
    pack c (load q t A B) z =
      ∑ i, ∑ j, q z i j •
        c z.1 *ᵥ outer (A.top t z *ᵥ unit i) (B.top t (z.1, -z.2) *ᵥ unit j) := by
  change (c z.1).mulVecLin (entries (load q t A B z)) = _
  simp only [entries_load, map_sum, map_smul]
  rfl

lemma columns_pack (c : Ink M (J × K)) (u : Arr K) (v : Arr J) (x : V 3) :
    columns c Prod.swap x *ᵥ outer u v = c x *ᵥ outer v u := by
  funext i
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p =>
    congrArg (_ * ·) (mul_comm _ _)

lemma frozen {X : Indices} (s : Sys I X) (q : MSym 3 I I) (t : ℝ) :
    s.frozenPair t q = (2:ℂ)⁻¹ •
      ((pack (s.q₁ t) (load q t s.L s.U₁) +
        pack (s.q₂ t) (load q t s.U₀ s.U₀)) +
       (pack (columns (s.q₁ t) Prod.swap) (load q t s.U₁ s.L) +
        pack (columns (s.q₂ t) Prod.swap) (load q t s.U₀ s.U₀))) := by
  funext z
  simp only [Sys.frozenPair, Sys.frozen₀, Pi.smul_apply, Pi.add_apply, pack_load,
    columns_pack, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm ..

variable [QTAPI] [SmoothFastAPI] [Freq] [Later]
  {q : Hy (MSym 3 I I)} {A : Hy (Slot I J)} {B : Hy (Slot I K)}
  {a b v : ℝ}

lemma cross_loaded (hq : RapidSym 0 q) (hl : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (hA : SlotGood a A) (hB : SlotGood b B) (t : Hy ℝ) :
    RapidSym (a+b) (load q t A B) ∧
    SmoothFast (crossOp (A.inGal N t) (B.inGal N t) (target N q) -
      target N (load q t A B)) (N^(a+b-1)) := by
  have u := hA.leading t
  have v := hB.leading t
  have r := CovCalc.right_mul_swap hq v.1
  have e := hl.mono fun h => (load_cut h t A B).symm
  refine ⟨((CovCalc.left_mul r u.1).cong_order (by ring)).congr e, ?_⟩
  have rv := ((((CovCalc.fast hq).right_lpLow (-1)).of_product.sub_right v.std).cong_order
    (by ring)).sub_trans (CovCalc.right_fast hq v)
  have rv' := (rv.sub_left standard_cut).sub_trans
    (((CovCalc.fast r).left_lpLow (-1)).of_product.cong_order (by ring))
  have ru := ((rv'.sub_left u.std).cong_order (by ring)).sub_trans (CovCalc.left_fast r u)
  refine (ru.cong_order (by ring)).congr ?_
  filter_upwards [e] with i e
  rw [crossOp_eq, Slot.inGal, Slot.inGal, onFst_comp, onSnd_comp, e]
  rfl

omit [QTAPI] [SmoothFastAPI] [Later] in
lemma fin_target : Ev (FinSupp (target N q)) :=
  Freq.huge.one_lt.mono fun h => (target_capped h.le _).finSupp
    ((finite_cap _).prod (finite_cap _))

/-- The diagonal, after two actions, is captured by a rapid symbol.
This is the only local calculation required from the model. The
slot `load` will supply the symbol. -/
structure Loaded (m : ℝ) (p : Hy (MSym 3 I I))
    (U : Hy (FOp 3 I J)) (V' : Hy (FOp 3 I K)) (u : Hy (MSym 3 K J)) : Prop where
  rapid : RapidSym m u
  error (s : ℝ) : OBall sharp (vsob s)
    (pairDiag N (crossOp U V' (target N p)) - vanalyze (pairMean N u)) (N^(m-1))

variable {p : Hy (MSym 3 I I)} {t : Hy ℝ}
  {U : Hy (FOp 3 I J)} {V' : Hy (FOp 3 I K)} {u : Hy (MSym 3 K J)}

lemma Loaded.diag (h : Loaded m p U V' u) (s : ℝ) :
    OBall sharp (vsob s) (pairDiag N (crossOp U V' (target N p))) (N^m) := by
  have g : N^(m-1) ≲[sharp] N^m := by ugrow [Freq.large, Freq.huge.pos]
  simpa only [sub_add_cancel] using ((h.error s).trans g).add (Fiber.mean_ball h.rapid s)

lemma loaded (hq : RapidSym 0 q) (hl : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (hA : SlotGood a A) (hB : SlotGood b B) :
    Loaded (a+b) q (A.inGal N t) (B.inGal N t) (load q t A B) := by
  obtain ⟨r, g⟩ := cross_loaded hq hl hA hB t
  refine ⟨r, fun s => ?_⟩
  simpa only [map_sub, sub_add_sub_cancel] using (g.diag s).add (Fiber.diag_target r _)

variable [PairBoundsAPI] [Fintype M] {W : Hy (FOp 3 M I)} {c : Hy (Ink M (J × K))} {𝓥 : Venue}

lemma save [Fintype L] {W' : Hy (FOp 3 L I)}
    (h : Loaded (-1) p U V' u) (hA : Clear U) (hB : Clear V')
    (hc : Clean c) (hw : Output 𝓥 v W) :
    Accounts (target N p) W' (atom₂ U V' c W) 0 := by
  apply small
  simpa only [Real.rpow_neg_one] using
    atom_diag fin_target hA hB hc hw (h.diag 2).fits (h.diag (1+v))

lemma pay (h : Loaded 0 p U V' u) (hA : Clear U) (hB : Clear V')
    (hc : Clean c) (hw : Output 𝓥 v W) :
    Accounts (target N p) W (atom₂ U V' c W) (pack c u) := by
  have b := ((hw.vmul hc).ink.ord.bd 1).ap (h.error (1+v))
  simp only [map_sub, one_mul, zero_sub, Real.rpow_neg_one] at b
  have k := (Fiber.regular h.rapid).mono fun g => mean_pack g c N
  refine ⟨k.mono And.left, b.congr ?_⟩
  filter_upwards [atom_exact fin_target hA hB hc (h.diag 2).fits W, k, hc.cont,
    Fiber.synth h.rapid, (Fiber.mean_ball h.rapid 2).fits] with i e k cont syn fit
  rw [e, k.2, LinearMap.comp_apply, LinearMap.comp_apply, clear_vmul cont fit, syn]
  rfl

def Both (m : ℝ) (p q : Hy (MSym 3 I I)) (t : Hy ℝ)
    (R A : Hy (Slot I J)) (B : Hy (Slot I K)) : Prop :=
  Loaded m p (R.inGal N t) (B.inGal N t) (load q t A B) ∧
  Loaded m p (B.inGal N t) (R.inGal N t) (load q t B A)

omit [PairBoundsAPI] in
lemma both (hq : RapidSym 0 q) (hl : Ev (∀ z, eucl z.2 ≤ 3 → q z = 0))
    (hA : SlotGood a A) (hB : SlotGood b B) (e : a+b = m) :
    Both m q q t A A B := by
  subst m
  exact ⟨loaded hq hl hA hB, add_comm b a ▸ loaded hq hl hB hA⟩

variable {X Y : Indices} {s : Hy (PairSheet I X Y)}

/-- Three pairs of input slots (actual slots with symbols from the
base system), both orderings. `p` is the symbol encoding of the pair;
`q` the symbol for the frozen calculation. -/
structure Test (s : Hy (PairSheet I X Y)) (p q : Hy (MSym 3 I I)) (t : Hy ℝ) : Prop where
  left : Both (-1) p q t s.L s.base.L s.base.U₀
  right : Both 0 p q t s.L s.base.L s.base.U₁
  two : Both 0 p q t s.U s.base.U₀ s.base.U₀

lemma account (hs : PairSheet.Valid 𝓥 s) (test : Test s p q t) :
    Accounts (target N p) (s.base.V₀.outGal N t) (s.sys.q N t) (s.base.frozenPair t q) := by
  have w := slot_out hs.base.V₀ (.inl rfl) t
  have v := slot_out hs.base.V₁ (.inr rfl) t
  have h : Clean (s.base.q₀ t) := hs.base.q₀.sym t
  have k : Clean (s.base.q₁ t) := hs.base.q₁.sym t
  have g : Clean (s.base.q₂ t) := hs.base.q₂.sym t
  have l := (slot_in hs.L le_rfl t).clear
  have r := (slot_in hs.U (by norm_num) t).clear
  have a := (slot_in hs.base.U₀ (by norm_num) t).clear
  have b := (slot_in hs.base.U₁ (by norm_num) t).clear
  have add (F G : Quadratic I) : (F+G).flip = F.flip + G.flip := rfl
  simp only [PairSheet.q_atoms, sym₂, add, flip_atom, frozen]
  refine .smul (.add (.add (.skip ?_ ?_) ?_) (.add (.skip ?_ ?_) ?_)) _
  · exact save test.left.1 l a h v
  · exact pay test.right.1 l b k w
  · exact pay test.two.1 r a g w
  · exact save test.left.2 a l (h.columns _) v
  · exact pay test.right.2 b l (k.columns _) w
  · exact pay test.two.2 a r (g.columns _) w

lemma cancel (hs : PairSheet.Valid 𝓥 s) (test : Test s p q t)
    (mean : OBall sharp (vsob 1) (s.base.d t + s.base.principalStress N t q) N⁻¹) :
    OBall sharp (vsob 1) (s.sys.src N t + imprint N (s.sys.q N t) (target N p)) N⁻¹ := by
  simp only [PairSheet.src]
  have a := (account hs test).error
  have k := standard_cut.ord.bd (I := I) 1
  simp only [add_zero] at k
  have b := k.ap mean
  simp only [map_add, one_mul, Sys.principalStress] at b
  simpa only [Slot.outGal, LinearMap.comp_apply, add_assoc, add_sub_cancel, Sys.src] using b.add a

end MeanCancel

theorem target_stress_api [QTAPI] [SmoothFastAPI] [PairBoundsAPI] : TargetStressAPI where
  estimate := by
    intro _ _ I _ X s hs p hp t ht
    have hq := hp.qsum_rapid.at_time t
    have hl : Ev (∀ z, eucl z.2 ≤ 3 → qsum p t z = 0) := hp.low.mono fun h z hz => by
      rw [qsum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => h i _ _ hz
    exact MeanCancel.cancel hs.sheet
      ⟨MeanCancel.both hq hl hs.L hs.U₀ (add_zero _),
       MeanCancel.both hq hl hs.L hs.U₁ (neg_add_cancel _),
       MeanCancel.both hq hl hs.U₀ hs.U₀ (add_zero _)⟩ (hp.mean t ht)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.target_stress_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
