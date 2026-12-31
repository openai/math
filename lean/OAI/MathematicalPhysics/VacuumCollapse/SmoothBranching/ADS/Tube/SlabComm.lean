module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Derivative gain and commutation

The Fourier and commutator estimates (`SlabAPI`) for tube continuation
(ADS, `aprobe`, `atube`). The retarded primitives gain one derivative,
uniformly for truncated integrals on the time slab, in exponentially
weighted L². They also have smoothing commutator estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open Tube.Extensions SmoothBranching.Extensions
open scoped DecArith RealArith

open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

/-!
## Pulse: Wavelet Fourier estimates on a slab

For `SlabAPI`. We only need a mode estimate under endpoint vanishing.
This is for short kernels: the input is required to vanish for a margin
at the top of the slab, so output at all relevant scales does too.

Exponential conjugation is built into the test phase. Integration by
parts gives both the derivative symbol relation and, via kernels with
differentiated velocity profiles, integrable decay at scales longer
than inverse (complex) frequency.
-/

namespace Pulse

open ContinuousLinearMap
open Micro (freq osc tvol)
variable [Setup] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [UIdx] {f : Fld E} {T Λ R s : ℝ} {k : Axis}

/-! ### Endpoint conditions -/

structure Cap (T R : ℝ) (f : Fld E) : Prop extends Fine f where
  left (x : V 4) : x 0 ≤ firstTime → f x = 0
  right (x : V 4) : x 0 ∈ Set.Icc (T - 1.1*R) T → f x = 0

lemma Cap.weaken (hf : Cap T R f) (hR : 0 ≤ R) : Cap T 0 f :=
  ⟨hf.toFine, hf.left, fun _ hx => hf.right _ ⟨by darith [hx.1,hR],hx.2⟩⟩

def vol (T : ℝ) := volume.restrict (Set.Icc (tx firstTime (0 : V 3)) (tx T 1))

lemma tank (T : ℝ) : Tank (vol T) := .of_cp isCompact_Icc

lemma integral_tx (hf : Continuous f) :
    ∫ x, f x ∂vol T = ∫ t in Set.Icc firstTime T, ∫ x, f (tx t x) ∂tvol := by
  let e := fun z : ℝ × V 3 => tx z.1 z.2
  have mp : MeasurePreserving e ((volume.restrict (Set.Icc firstTime T)).prod tvol)
      (vol T) := by
    have : Set.Icc firstTime T ×ˢ Set.Icc 0 1 = e ⁻¹' Set.Icc (tx firstTime 0) (tx T 1) := by
      ext
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Icc, e, Pi.le_def,
        Fin.forall_fin_succ, tx_zero, tx_succ]
      exact and_and_and_comm
    rw [Micro.tvol, Measure.prod_restrict, this]
    exact measurePreserving_tx.restrict_preimage measurableSet_Icc
  rw [← mp.integral_comp (txCLE 3).toHomeomorph.measurableEmbedding f]
  exact integral_prod _ ((mp.integrable_comp hf.aestronglyMeasurable).mpr ((tank T).int hf))

lemma Cap.integral_pd [CompleteSpace E] (hf : Cap T 0 f) (hT : firstTime ≤ T) (i : Fin 4) :
    ∫ x, pd i f x ∂vol T = 0 := by
  have hc := (hf.pd i).cont
  rw [integral_tx hc]
  cases i using Fin.cases with
  | zero =>
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hf.deriv_slice _)
        (hc.integral_slice.intervalIntegrable ..)]
    simp only [hf.left (tx firstTime _) le_rfl, hf.right (tx T _) ⟨by simp,le_rfl⟩,
      integral_zero, sub_self]
  | succ i => simp only [hf.slice_pd, integral_zero]

lemma Cap.shift (hf : Cap T R f) (hT : firstTime ≤ T)
    {a : V 4} (ha : a 0 ∈ Set.Icc 0 (1.1*R)) :
    ∫ x, f (x-a) ∂vol T = ∫ x, f x ∂vol T := by
  let m (t) := ∫ x, f (tx t x) ∂tvol
  have hi := hf.cont.integral_slice.intervalIntegrable (μ := volume)
  have he (t) : ∫ x, f (tx t x - a) ∂tvol = m (t - a 0) := by
    convert (hf.periodic.slice (t - a 0)).integral_comp_add (-(sp a)) using 2
    simp only [sub_eq_add_neg, tx_add, tx_neg, tx_sp]
  rw [integral_tx hf.cont, integral_tx (f := fun x => f (x-a))
    (hf.cont.comp (continuous_id.sub continuous_const))]
  simp only [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  change ∫ t in firstTime..T, m (t - a 0) = _
  rw [intervalIntegral.integral_comp_sub_right]
  have adj x y z : (∫ t in x..y, m t) + ∫ t in y..z, m t = ∫ t in x..z, m t :=
    intervalIntegral.integral_add_adjacent_intervals (hi ..) (hi ..)
  have zero (u : ℝ) (hz : ∀ t ∈ Set.Icc (u-a 0) u, ∀ x, f (tx t x) = 0) :
      ∫ t in u-a 0..u, m t = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr ?_) (intervalIntegral.integral_zero)
    rw [Set.uIcc_of_le (sub_le_self _ ha.1)]
    exact fun t ht => by simp only [m, hz t ht, integral_zero]
  rw [← add_zero (∫ t in _.._, m t), ← zero T (fun t ht x =>
    hf.right _ ⟨(sub_le_sub_left ha.2 _).trans ht.1,ht.2⟩), adj,
    ← adj _ firstTime, zero _ (fun t ht x => hf.left _ ht.2), zero_add]

/-! ### Testing against a frequency -/

def sym (Λ : ℝ) (k : Axis) (i : Fin 4) : ℂ :=
  Complex.I * (freq k i) + if i = 0 then ↑Λ else 0

def test (Λ : ℝ) (k : Axis) (x : V 4) : ℂ :=
  wt Λ (x 0) * osc (-k) x

omit [Setup] [UIdx] in
lemma fine_osc (k : Axis) : Fine (osc k) := by
  refine ⟨Micro.contDiff_osc _, fun x l => ?_⟩
  have : lat l = Micro.grid (Fin.cons 0 l : Axis) := by
    funext i
    cases i using Fin.cases <;> simp [lat, Micro.grid]
  rw [this, Micro.tper_osc]

lemma fine_test (Λ : ℝ) (k : Axis) : Fine (test Λ k) :=
  ((fine_wt Λ).lin Complex.ofRealCLM).bilin (mul ℝ ℂ) (fine_osc (-k))

lemma pd_test (i : Fin 4) (x : V 4) :
    pd i (test Λ k) x = -(sym Λ k i) * test Λ k x := by
  let g (x : V 4) := (wt Λ (x 0) : ℂ)
  have hg : Fine g := (fine_wt Λ).lin Complex.ofRealCLM
  have hd : pd i g x = Complex.ofReal (pd i (fun x => wt Λ (x 0)) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ((fine_wt Λ).diff _).hasFDerivAt).pd
  change pd i (g * _) x = _
  rw [pd_mul (hg.diff _) ((fine_osc _).diff _), hd, pd_wt, Micro.pd_osc,
    Micro.freq_neg, Pi.neg_apply]
  simp only [test, sym, g]
  split <;> push_cast <;> ring

def hat (T Λ : ℝ) (k : Axis) (L : E →L[ℝ] ℝ) (f : Fld E) : ℂ :=
  ∫ x, test Λ k x * ↑(L (f x)) ∂vol T

lemma Cap.tested (hf : Cap T R f) (Λ : ℝ) (k : Axis) (L : E →L[ℝ] ℝ) :
    Cap T R (fun x => test Λ k x * ↑(L (f x))) :=
  ⟨(fine_test Λ k).bilin (mul ℝ ℂ) (hf.lin (Complex.ofRealCLM.comp L)),
   fun x hx => by rw [hf.left x hx, map_zero, Complex.ofReal_zero, mul_zero],
   fun x hx => by rw [hf.right x hx, map_zero, Complex.ofReal_zero, mul_zero]⟩

lemma hat_pd (hT : firstTime ≤ T) (hf : Cap T 0 f) (L : E →L[ℝ] ℝ) (i : Fin 4) :
    hat T Λ k L (pd i f) = sym Λ k i * hat T Λ k L f := by
  have hg := hf.tested Λ k L
  let g : Fld ℂ := fun x => ↑(L (f x))
  have cg : Fine g := hf.lin (Complex.ofRealCLM.comp L)
  rw [hat, hat, ← integral_const_mul]
  refine Eq.trans ?_ (zero_add _)
  rw [← hg.integral_pd hT i, ← integral_add ((tank T).int (hg.pd i).cont)
    (((tank T).int hg.cont).const_mul _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hd : pd i g x = ↑(L (pd i f x)) :=
    (((Complex.ofRealCLM.comp L).hasFDerivAt.comp x (hf.diff _).hasFDerivAt)).pd
  change _ = pd i (test _ _ * g) x + _
  rw [pd_mul ((fine_test _ _).diff _) (cg.diff _), hd, pd_test,
    mul_assoc, neg_mul]
  abel

lemma hat_smul (L : E →L[ℝ] ℝ) (c : ℝ) :
    hat T Λ k L (c • f) = c * hat T Λ k L f := by
  rw [hat, hat, ← integral_const_mul]
  simp only [Pi.smul_apply, map_smul, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm _ (c : ℂ)]

lemma hat_integral [CompleteSpace E] {X : Type}
    [NormedAddCommGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (hμ : Tank μ) {g : X → Fld E}
    (hg : Continuous (fun z : X × V 4 => g z.1 z.2)) (L : E →L[ℝ] ℝ) :
    hat T Λ k L (fun x => ∫ y, g y x ∂μ) = ∫ y, hat T Λ k L (g y) ∂μ := by
  unfold hat
  rw [hμ.swap (tank T)]
  · congr 1
    funext x
    rw [integral_const_mul, integral_complex_ofReal, L.integral_comp_comm]
    exact hμ.int (hg.comp (continuous_id.prodMk continuous_const))
  exact ((fine_test _ _).cont.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp (L.continuous.comp hg))

lemma hat_shift (hT : firstTime ≤ T) (hf : Cap T R f) (hΛ : 0 ≤ Λ)
    {a : V 4} (ha : a 0 ∈ Set.Icc 0 (1.1*R)) (L : E →L[ℝ] ℝ) :
    ‖hat T Λ k L (fun x => f (x-a))‖ ≤ ‖hat T Λ k L f‖ := by
  let d := Real.exp (-Λ * a 0)
  let c : ℂ := d * osc (-k) a
  have hc : ‖c‖ ≤ 1 := by
    rw [norm_mul, Micro.norm_osc, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΛ) ha.1)
  have he x : test Λ k x = c * test Λ k (x-a) := by
    rw [test, test]
    dsimp only [c, d]
    rw [mul_mul_mul_comm, ← Micro.osc_at_add, add_sub_cancel, ← Complex.ofReal_mul]
    rw [wt, wt, ← Real.exp_add, Pi.sub_apply]
    congr 3
    rarith
  have eq : hat T Λ k L (fun x => f (x-a)) = c * hat T Λ k L f := by
    rw [hat, hat, ← (hf.tested Λ k L).shift hT ha, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [he x, mul_assoc])
  rw [eq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

/-! ### Scale estimate -/

def Low (T Λ : ℝ) (k : Axis) (B : ℝ) (f : Fld E) :=
  ∀ L : E →L[ℝ] ℝ, ‖hat T Λ k L f‖ ≤ ‖L‖ * B

variable {B : ℝ}
lemma Low.derive (hT : firstTime ≤ T) (hf : Cap T 0 f)
    (h : Low T Λ k B f) (i : Fin 4) :
    Low T Λ k (‖sym Λ k‖ * B) (pd i f) := by
  intro L
  rw [hat_pd hT hf, norm_mul, mul_left_comm ‖L‖]
  exact mul_le_mul (norm_le_pi_norm _ i) (h L) (norm_nonneg _) (norm_nonneg _)

omit [UIdx] in
lemma delay (hs : s ∈ Set.Icc 0 R) {v : V 4} (hv : v ∈ drum) :
    (s • v) 0 ∈ Set.Icc 0 (1.1*R) := by
  obtain ⟨ha,hb⟩ := drum_time hv
  change 0 ≤ s * v 0 ∧ s * v 0 ≤ _
  exact ⟨mul_nonneg hs.1 (by darith [ha]), by darith [mul_le_mul_of_nonneg_left hb hs.1,hs.2,hs.1]⟩

variable [CompleteSpace F] (W : Wavelet E F)

lemma low_scale (hT : firstTime ≤ T) (hf : Cap T R f) (hΛ : 0 ≤ Λ)
    (hs : s ∈ Set.Icc 0 R) (hb : 0 ≤ B) (h : Low T Λ k B f) :
    Low T Λ k (W.fee * B) (W.scale s f) := by
  intro L
  unfold Wavelet.scale
  rw [hat_integral (g := fun v x => W.density v (f (x - s • v))) drum_tank,
    mul_left_comm, Wavelet.fee, ← integral_mul_const]
  · refine norm_integral_le_of_norm_le (drum_tank.int (W.cd.continuous.norm.mul continuous_const)) ?_
    filter_upwards [ae_restrict_mem compact_drum.measurableSet] with v hv
    let M := L.comp (W.density v)
    refine (hat_shift hT hf hΛ (delay hs hv) M).trans ((h M).trans ?_)
    rw [← mul_assoc, mul_comm _ ‖L‖]
    exact mul_le_mul_of_nonneg_right (opNorm_comp_le ..) hb
  · exact (W.cd.continuous.comp continuous_fst).clm_apply
      (hf.cont.comp (continuous_snd.sub ((continuous_const (y := s)).smul continuous_fst)))

lemma cap_scale (hf : Cap T R f) (hs : s ∈ Set.Icc 0 R) : Cap T 0 (W.scale s f) := by
  have hz x (hz : ∀ v ∈ drum, f (x - s • v) = 0) : W.scale s f x = 0 := by
    rw [Wavelet.scale]
    exact (setIntegral_congr_fun compact_drum.measurableSet
      (fun v hv => by rw [hz v hv,map_zero])).trans (integral_zero ..)
  refine ⟨W.fine_play (.point s) hf.toFine, fun x hx => hz x fun v hv =>
      hf.left _ ((sub_le_self _ (delay hs hv).1).trans hx),
    fun x hx => hz x fun v hv => hf.right _ ?_⟩
  exact ⟨sub_le_sub (by darith [hx.1]) (delay hs hv).2,
    (sub_le_self _ (delay hs hv).1).trans hx.2⟩

lemma scale_gain (hT : firstTime ≤ T) (hf : Cap T R f) (hs : s ∈ Set.Icc 0 R)
    (L : F →L[ℝ] ℝ) (i : Fin 4) :
    ‖hat T Λ k L ((W.derived i).scale s f)‖ =
      (s * ‖sym Λ k i‖) * ‖hat T Λ k L (W.scale s f)‖ := by
  have h : W.scale s (pd i f) = pd i (W.scale s f) :=
    W.play_pd (.point s) hf.cd i
  rw [← W.scale_derived hf.cd, hat_smul, h, hat_pd hT (cap_scale W hf hs),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, mul_assoc]

/-! ### Symbol bound -/

def price : ℝ :=
  1 + 2 * (W.fee + ∑ i, ((W.derived i).derived i).fee)

omit [CompleteSpace F] [UIdx] in
lemma price_pos : 0 < price W :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by rarith) (add_nonneg W.fee_nonneg
    (Finset.sum_nonneg fun _ _ => Wavelet.fee_nonneg _)))

lemma low_scale_gain (hT : firstTime ≤ T) (hf : Cap T R f) (hΛ : 0 ≤ Λ)
    (hs : s ∈ Set.Icc 0 R) (hb : 0 ≤ B) (h : Low T Λ k B f) (L : F →L[ℝ] ℝ) :
    ‖hat T Λ k L (W.scale s f)‖ * (1 + s * ‖sym Λ k‖)^2 ≤
      price W * (‖L‖ * B) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖sym Λ k i‖) Finset.univ_nonempty
  rw [show ‖sym Λ k‖ = ‖sym Λ k i‖ from le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _)))
    (norm_le_pi_norm _ i)]
  have h₁ := low_scale W hT hf hΛ hs hb h L
  have h₂ := low_scale ((W.derived i).derived i) hT hf hΛ hs hb h L
  rw [scale_gain _ hT hf hs,scale_gain _ hT hf hs] at h₂
  have hp : 2 * (W.fee + ((W.derived i).derived i).fee) ≤ price W := by
    have hl := Finset.single_le_sum (f := fun i => ((W.derived i).derived i).fee)
      (fun _ _ => Wavelet.fee_nonneg _) (Finset.mem_univ i)
    unfold price
    rarith [hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) hb))
  rarith [h₁,h₂,mul_nonneg (sq_nonneg (1 - s * ‖sym Λ k i‖))
    (norm_nonneg (hat T Λ k L (W.scale s f)))]

lemma low_raw (hT : firstTime ≤ T) (hf : Cap T R f) (hΛ : 0 ≤ Λ)
    (hR : 0 ≤ R) (hb : 0 ≤ B) (h : Low T Λ k (‖sym Λ k‖ * B) f) :
    Low T Λ k (price W * B) (W.raw R f) := by
  intro L
  have hc : Continuous (fun z : ℝ × V 4 => W.scale z.1 f z.2) := by
    unfold Wavelet.scale
    apply drum_tank.cont
    exact (W.cd.continuous.comp continuous_snd).clm_apply
      (hf.cont.comp (continuous_fst.snd.sub (continuous_fst.fst.smul continuous_snd)))
  unfold Wavelet.raw
  rw [hat_integral (.of_cp isCompact_Icc) hc]
  let d := ‖sym Λ k‖
  let A := ‖L‖ * (price W * B)
  let g (s : ℝ) := A*d / (1+s*d)^2
  have hp s (hs : 0 ≤ s) : 0 < 1+s*d :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (norm_nonneg _))
  have hc : ContinuousOn g (Set.Icc 0 R) :=
    continuousOn_const.div (((continuous_const.add
      (continuous_id.mul continuous_const)).pow _).continuousOn)
      (fun _ hs => pow_ne_zero _ (hp _ hs.1).ne')
  refine (norm_integral_le_of_norm_le (hc.integrableOn_compact isCompact_Icc) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply (le_div_iff₀ (sq_pos_of_pos (hp _ hs.1))).mpr
    refine (low_scale_gain W hT hf hΛ hs (mul_nonneg (norm_nonneg _) hb) h L).trans ?_
    unfold A d
    rarith
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
    let p (s : ℝ) := -A / (1+s*d)
    have hd s (hs : s ∈ Set.uIcc 0 R) : HasDerivAt p (g s) s := by
      rw [Set.uIcc_of_le hR] at hs
      simpa [g] using! (hasDerivAt_const s (-A)).div
        (((hasDerivAt_id' s).mul_const d).const_add 1) (hp _ hs.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hR)]
    have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (mul_nonneg (price_pos W).le hb)
    have hr : p R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (hp _ hR).le
    rw [show p 0 = -A by simp [p],sub_neg_eq_add]
    exact add_le_of_nonpos_left hr

lemma Cap.derive (hf : Cap T R f) (hR : 0 < R) (i : Fin 4) : Cap T R (pd i f) := by
  have z {a b : ℝ} (hab : a < b) (h : ∀ x, x 0 ∈ Set.Icc a b → f x = 0)
      (x : V 4) (hx : x 0 ∈ Set.Icc a b) : pd i f x = 0 := by
    let s := {x : V 4 | x 0 ∈ Set.Icc a b}
    have hc : Convex ℝ s := (convex_Icc _ _).linear_preimage (proj 0).toLinearMap
    obtain ⟨m,hm,hn⟩ := exists_between hab
    have hu : UniqueDiffOn ℝ s :=
      uniqueDiffOn_convex hc ⟨fun _ => m, mem_interior_iff_mem_nhds.mpr
        ((continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt (Icc_mem_nhds hm hn))⟩
    rw [hf.eq_pd .zero hu h i hx, pd_zero]
  refine ⟨hf.pd i, fun x hx => ?_, z (by darith [hR]) hf.right⟩
  exact z (show x 0 - 1 < firstTime by darith [hx]) (fun _ hy => hf.left _ hy.2) x
    ⟨by darith,hx⟩

end Pulse

/-!
## Gain: One-derivative gain

Uniform in truncation and exponential weight on the time slab; see `SlabAPI`.
Use the mode estimate in `Pulse` on an extended (unit time) slab.
Cut the input off to the future for endpoint conditions; then use causality.
-/

namespace Pulse

open ContinuousLinearMap
open Micro (freq osc tvol)
variable [Setup] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable [UIdx] {Λ R : ℝ} {f : Fld E}

/-! ### Parseval -/

abbrev roof := firstTime + 1

lemma tx_roof : MeasurePreserving (· + tx firstTime (0 : V 3)) tvol (vol roof) := by
  let a := tx firstTime (0 : V 3)
  have e : tx roof (1 : V 3) = 1 + a := by
    funext i
    cases i using Fin.cases <;> simp [roof, a, add_comm]
  have : Set.Icc (0 : V 4) 1 = (· + a) ⁻¹' Set.Icc a (tx roof 1) := by
    ext x; simp [e]
  rw [Micro.tvol, this]
  exact (measurePreserving_add_right volume a).restrict_preimage measurableSet_Icc

def energy (T Λ : ℝ) (f : Fld E) : ℝ := ∫ x, height Λ f x ^ 2 ∂vol T

lemma parseval (hf : Continuous f) (L : E →L[ℝ] ℝ) (Λ : ℝ) :
    HasSum (fun k => ‖hat roof Λ k L f‖ ^ 2)
      (energy roof Λ (fun x => L (f x))) := by
  let a := tx firstTime (0 : V 3)
  let g (x : V 4) := wt Λ (x 0) * L (f x)
  let u : Fld ℂ := fun x => g (x+a)
  have cu : Continuous u := Complex.continuous_ofReal.comp
    (((cont_wt Λ).mul (L.continuous.comp hf)).comp (continuous_id.add continuous_const))
  have em := (Homeomorph.addRight a).measurableEmbedding
  have eq k : hat roof Λ k L f = osc (-k) a * Micro.analyze u k := by
    rw [hat, ← tx_roof.integral_comp em, Micro.analyze_eq (Micro.integrable_tvol cu) k,
      ← integral_const_mul]
    congr 1
    funext x
    simp only [u, g, test, Complex.ofReal_mul, Micro.osc_at_add]
    dsimp only [a]
    ring
  rw [energy, ← tx_roof.integral_comp em]
  have hu x : height Λ (fun x => L (f x)) (x+a) = ‖u x‖ := by
    simp only [height, u, g, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (wt_pos _ _).le]
  unfold a at hu
  simp only [eq, norm_mul, Micro.norm_osc, one_mul, hu]
  exact Micro.hasSum_analyze_sq (Micro.memLp_tvol cu _)

lemma scalar_low (T Λ : ℝ) (k : Axis) (f : Fld ℝ) :
    Low T Λ k ‖hat T Λ k (.id ..) f‖ f := by
  intro L
  have eq : hat T Λ k L f = hat T Λ k (.id ..) (L 1 • f) := by
    have e x : L (f x) = L 1 * f x := by
      simpa [mul_comm] using L.map_smul (f x) 1
    simp only [hat, e, id_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, hat_smul,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (by simpa only [norm_one,mul_one] using L.le_opNorm 1)
    (norm_nonneg _)

lemma energy_raw [CompleteSpace F] (W : Wavelet ℝ F) (hΛ : 0 ≤ Λ) (hR : 0 < R)
    {f : Fld ℝ} (hf : Cap roof R f) (i : Fin 4) (L : F →L[ℝ] ℝ) :
    energy roof Λ (fun x => L (W.raw R (pd i f) x)) ≤
      (‖L‖ * price W)^2 * energy roof Λ f := by
  have hd := hf.derive hR i
  have hc : Continuous (W.raw R (pd i f)) :=
    (W.fine_play (.range R) hd.toFine).cont
  apply hasSum_le _ (parseval hc L Λ) ((parseval hf.cont (.id ..) Λ).mul_left _)
  intro k
  rw [← mul_pow,mul_assoc]
  have hT : firstTime ≤ roof := le_add_of_nonneg_right zero_le_one
  exact pow_le_pow_left₀ (norm_nonneg _)
    (low_raw W hT hd hΛ hR.le (norm_nonneg _)
      (Low.derive hT (hf.weaken hR.le) (scalar_low _ _ _ _) i) L) _

/-! ### Extending -/

def slice (Λ : ℝ) (f : Fld E) (t : ℝ) := ∫ x, height Λ f (tx t x) ^ 2 ∂tvol

section
omit [NormedSpace ℝ E]
lemma slice_cts (hf : Continuous f) : Continuous (slice Λ f) :=
  ((cont_height Λ hf).pow 2).integral_slice

lemma energy_eq {T} (hT : firstTime ≤ T) (hf : Continuous f) :
    energy T Λ f = ∫ t in firstTime..T, slice Λ f t := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  exact integral_tx ((cont_height Λ hf).pow 2)

lemma energy_mass : energy topTime Λ f = mass Λ f ^ 2 := mass_sq.symm

lemma energy_top (h : Span) (hf : Continuous f) :
    mass Λ f ^ 2 ≤ energy roof Λ f := by
  rw [← energy_mass,energy_eq h.order.le hf]
  have ht : topTime ≤ roof := by unfold roof; darith [h.length]
  rw [energy_eq (h.order.le.trans ht) hf,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((slice_cts hf).intervalIntegrable _ topTime) ((slice_cts hf).intervalIntegrable _ roof)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _)

end
/-- Extend smoothly to the full unit time cube, cutting off at time t.
Agreement is on a neighborhood (through the first derivatives we use). -/
lemma extend (h : Span) (hf : Quiet f) (Λ : ℝ) (hr : R ≤ reach)
    {t : ℝ} (ht : topTime < t) (hu : t ≤ topTime + 0.1) :
    ∃ g : Fld E, Cap roof R g ∧
      (∀ i x, x 0 ≤ topTime → pd i g x = trim (pd i f) x) ∧
      energy roof Λ g ≤ energy t Λ f := by
  obtain ⟨m,h₁,h₂⟩ := exists_between ht
  let b : Fld ℝ := fun x => Real.smoothTransition ((t-x 0)/(t-m))
  let g : Fld E := fun x => b x • trim f x
  have cb : Fine b := ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).div_const _),
    fun x k => by simp [b,lat]⟩
  have hg : Fine g := cb.bilin (lsmul ℝ ℝ) hf.trim.toFine
  have z x (hx : t ≤ x 0) : g x = 0 := by
    have : b x = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h₂.le))
    simp [g,this]
  refine ⟨g,⟨hg, fun x hx => by simp [g,trim_le hx],fun x hx => z x ?_⟩, ?_, ?_⟩
  · unfold reach at hr
    exact le_trans (by unfold roof; darith [hr,hu,h.length]) hx.1
  · intro i x hx
    rw [hf.trim_pd]
    have e : g =ᶠ[𝓝 x] trim f := by
      filter_upwards [(continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousAt
        (ge_mem_nhds (lt_of_le_of_lt hx h₁))] with y hy
      have : b y = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ (sub_pos.mpr h₂)).mpr (by change y 0 ≤ m at hy; rarith [hy]))
      simp [g,this]
    exact e.pd_eq
  have lt := (h.order.trans ht).le
  have rt : t ≤ roof := by unfold roof; darith [hu,h.length]
  rw [energy_eq lt hf.cont,energy_eq (lt.trans rt) hg.cont,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((slice_cts hg.cont).intervalIntegrable _ t) ((slice_cts hg.cont).intervalIntegrable ..)]
  have hz : (∫ s in t..roof, slice Λ g s) = 0 := by
    refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le rt]
    exact fun s hs => by simp [slice,height,z (tx s _) hs.1]
  rw [hz,add_zero]
  apply intervalIntegral.integral_mono_on lt ((slice_cts hg.cont).intervalIntegrable ..)
    ((slice_cts hf.cont).intervalIntegrable ..)
  intro s hs
  unfold slice
  refine integral_mono (((cont_height _ hg.cont).pow 2).integrable_slice s)
    (((cont_height _ hf.cont).pow 2).integrable_slice s) fun x => ?_
  change height Λ g (tx s x) ^ 2 ≤ height Λ f _ ^ _
  refine pow_le_pow_left₀ height_nonneg (mul_le_mul_of_nonneg_left ?_ (wt_pos _ _).le) _
  unfold g
  rw [norm_smul, hf.trim_ge hs.1]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (show 0 ≤ b _ from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma short [CompleteSpace F] (W : Wavelet ℝ F)
    (h : Span) (hΛ : 0 ≤ Λ) (hR : 0 < R) (hr : R ≤ reach)
    {f : Fld ℝ} (hf : Quiet f) (i : Fin 4) (L : F →L[ℝ] ℝ) :
    mass Λ (fun x => L (W.run R (pd i f) x)) ≤ ‖L‖ * price W * mass Λ f := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (norm_nonneg _) (price_pos W).le) mass_nonneg)
  rw [mul_pow, ← energy_mass (f := f), energy_eq h.order.le hf.cont]
  refine ge_of_tendsto (tendsto_const_nhds.mul ((intervalIntegral.continuous_primitive
    (slice_cts hf.cont).intervalIntegrable _).continuousAt.continuousWithinAt
      (s := Set.Ioi topTime))) ?_
  filter_upwards [Ioc_mem_nhdsGT (show topTime < topTime + 0.1 by darith)] with t ht
  obtain ⟨g,hg,he,hle⟩ := extend h hf Λ hr ht.1 ht.2
  have hc : Continuous (fun x => L (W.raw R (pd i g) x)) :=
    L.continuous.comp (W.fine_play (.range R) (hg.pd i)).cont
  unfold mass
  rw [localMass.congr _ hc, ← energy_eq (h.order.trans ht.1).le hf.cont]
  · exact (energy_top h hc).trans ((energy_raw W hΛ hR hg i L).trans
      (mul_le_mul_of_nonneg_left hle (sq_nonneg _)))
  · intro x hx
    exact congrArg L (W.play_eq (m := .range R) hR.le fun _ hs _ hv =>
      (he i _ ((drum_earlier hs.1 hv x).time.trans hx.2)).symm)
  · exact L.continuous.comp (W.fine_act (.range R) (hf.pd i).toFine).cont

/-! ### Long scales -/

lemma long (W : Wavelet E F) (h : Span) (hr : reach ≤ R) :
    Set.EqOn (W.run R f) (W.run reach f) slab := by
  intro x hx
  have hz s (hs : reach ≤ s) : W.skim s f x = 0 := by
    rw [Wavelet.skim, Wavelet.scale]
    refine (setIntegral_congr_fun compact_drum.measurableSet ?_).trans (integral_zero ..)
    intro v hv
    dsimp only
    rw [trim_le,map_zero]
    change x 0 - s * v 0 ≤ firstTime
    have hp := mul_le_mul_of_nonneg_left (drum_time hv).1 (reach_pos.le.trans hs)
    unfold reach at hs
    darith [hs,hp,h.length,hx.2]
  rw [W.run_integral, W.run_integral]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Set.Icc_subset_Icc_right hr) fun s hs =>
      hz s (le_of_not_ge fun h => hs.2 ⟨hs.1.1,h⟩)

lemma scalar [CompleteSpace F] (W : Wavelet ℝ F)
    (h : Span) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {f : Fld ℝ} (hf : Quiet f) (i : Fin 4) (L : F →L[ℝ] ℝ) :
    mass Λ (fun x => L (W.run R (pd i f) x)) ≤ ‖L‖ * price W * mass Λ f := by
  rcases hR.eq_or_lt with rfl|hr
  · rw [W.run_integral]
    simp only [integral_Icc_eq_integral_Ioc,Set.Ioc_self,setIntegral_empty,map_zero]
    exact (mass_zero.le).trans (mul_nonneg (mul_nonneg (norm_nonneg _) (price_pos W).le) mass_nonneg)
  rcases le_total R reach with h₁|h₁
  · exact short W h hΛ hr h₁ hf i L
  have hc t : Continuous (fun x => L (W.run t (pd i f) x)) :=
    L.continuous.comp (W.fine_act (.range t) (hf.pd i).toFine).cont
  exact (localMass.congr (hc R) (hc reach) (fun _ hx =>
    congrArg L (long W h h₁ hx))).le.trans (short W h hΛ reach_pos le_rfl hf i L)

end

/-! ### Finite-dimensional reduction -/

variable [FiniteDimensional ℝ F]

lemma scalar_smoothing (W : Wavelet ℝ F) : Smoothing W := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let m := e.symm.toContinuousLinearMap
  let p i := (proj i).comp e.toContinuousLinearMap
  let c := ‖m‖ * (∑ i, ‖p i‖ * price W)
  refine ⟨max c 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro _ h Λ R hΛ hR f hf j
  let g := W.run R (pd j f)
  have hg : Continuous g := (W.fine_act (.range R) (hf.pd j).toFine).cont
  have hc i : Continuous (fun x => p i (g x)) := (p i).continuous.comp hg
  have he : (fun x => m (fun i => p i (g x))) = g :=
    funext fun _ => e.symm_apply_apply _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left c 1) mass_nonneg)
  change mass Λ g ≤ _
  rw [← he]
  unfold c
  rw [mul_assoc, Finset.sum_mul]
  exact (localMass.lin m (continuous_pi hc)).trans
    (mul_le_mul_of_nonneg_left ((localMass.pi hc).trans
      (Finset.sum_le_sum (fun i _ => scalar W h hΛ hR hf j (p i)))) (norm_nonneg _))

lemma smoothing [FiniteDimensional ℝ E] (W : Wavelet E F) : Smoothing W := by
  let b := Module.finBasis ℝ E
  let p i := (b.coord i).toContinuousLinearMap
  let q i := toSpanSingleton ℝ (b i)
  choose C hC hc using fun i => scalar_smoothing (W.pre (q i))
  let A := ∑ i, C i * ‖p i‖
  refine ⟨max A 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro _ h Λ R hΛ hR f hf j
  let g i := fun x => p i (f x)
  have hg i : Quiet (g i) := hf.lin (p i)
  have he : pd j f = ∑ i, fun x => q i (pd j (g i) x) := by
    funext x
    have h i : pd j (g i) x = p i (pd j f x) :=
      ((p i).hasFDerivAt.comp x (hf.diff _).hasFDerivAt).pd
    simp only [Finset.sum_apply,h]
    exact (b.sum_repr _).symm
  have hd i := ((hg i).pd j).toFine
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A 1) mass_nonneg)
  change mass Λ (W.act (.range R) (pd j f)) ≤ _
  rw [he, W.act_sum _ _ (fun i _ => (hd i).lin (q i))]
  unfold A
  rw [Finset.sum_mul]
  rw [Finset.sum_fn]
  refine (localMass.sum _ (fun i _ => (W.fine_act _ ((hd i).lin (q i))).cont)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [← W.pre_act (q i) _ (hd i), mul_assoc]
  exact (hc i h hΛ hR (hg i) j).trans (mul_le_mul_of_nonneg_left
    (localMass.lin (p i) hf.cont) (hC i).le)

end Pulse

/-!
## Exclude: Exclusion estimate

Translation of the wavelet Fourier estimate to truncated Cartan.
-/

namespace Pulse

open ContinuousLinearMap
open Micro (freq osc tvol)
variable [Setup] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open SlabTests
section
variable [UIdx]

lemma test_re (k : Axis) (x : V 4) : (test 0 k x).re = Real.cos (wave k x) := by
  simp [test, wt_zero, Micro.osc, Micro.cis, wave, Complex.exp_re]

lemma test_im (k : Axis) (x : V 4) : (test 0 k x).im = -Real.sin (wave k x) := by
  simp [test, wt_zero, Micro.osc, Micro.cis, wave, Complex.exp_im]

variable [CompleteSpace E] [CompleteSpace F] {k : Axis} {f : Fld E} {R B : ℝ}

lemma cc_cont (k : Axis) : Continuous (fun x => Real.cos (wave k x)) := by
  simp only [← test_re]
  exact Complex.continuous_re.comp (fine_test _ _).cont

lemma ss_cont (k : Axis) : Continuous (fun x => Real.sin (wave k x)) := by
  have h x : Real.sin (wave k x) = -(test 0 k x).im := by rw [test_im, neg_neg]
  simp only [h]
  exact (Complex.continuous_im.comp (fine_test 0 k).cont).neg

lemma cc_map (hf : Fine f) (L : E →L[ℝ] F) :
    L (cc k f) = cc k (fun x => L (f x)) := by
  unfold cc
  rw [← L.integral_comp_comm]
  · simp only [map_smul]
  · exact ((cc_cont k).smul hf.cont).integrable_svol

lemma hat_re (hf : Fine f) (L : E →L[ℝ] ℝ) :
    (hat topTime 0 k L f).re = L (cc k f) := by
  rw [cc_map hf L, cc]
  let g (x : V 4) := test 0 k x * ↑(L (f x))
  have cg : Continuous g := (fine_test _ _).cont.mul
    (Complex.continuous_ofReal.comp (L.continuous.comp hf.cont))
  refine (Complex.reCLM.integral_comp_comm cg.integrable_svol).symm.trans ?_
  simp [g, test_re]

lemma ss_map (hf : Fine f) (L : E →L[ℝ] F) :
    L (ss k f) = ss k (fun x => L (f x)) := by
  unfold ss
  rw [← L.integral_comp_comm]
  · simp only [map_smul]
  · exact ((ss_cont k).smul hf.cont).integrable_svol

lemma hat_im (hf : Fine f) (L : E →L[ℝ] ℝ) :
    (hat topTime 0 k L f).im = -L (ss k f) := by
  rw [ss_map hf L, ss, ← integral_neg]
  let g (x : V 4) := test 0 k x * ↑(L (f x))
  have cg : Continuous g := (fine_test _ _).cont.mul
    (Complex.continuous_ofReal.comp (L.continuous.comp hf.cont))
  refine (Complex.imCLM.integral_comp_comm cg.integrable_svol).symm.trans ?_
  simp [g, test_im]

lemma low_of_pair (hf : Fine f) (hb : ‖cc k f‖ + ‖ss k f‖ ≤ B) :
    Low topTime 0 k B f := by
  intro L
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hat_re hf, hat_im hf, abs_neg]
  exact (add_le_add (L.le_opNorm _) (L.le_opNorm _)).trans
    ((mul_add ..).symm.le.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

lemma Low.pair (hf : Fine f) (hb : 0 ≤ B) (h : Low topTime 0 k B f) :
    ‖cc k f‖ + ‖ss k f‖ ≤ 2*B := by
  rw [two_mul]
  refine add_le_add ?_ ?_
  · obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (cc k f)
    change L _ = ‖_‖ at he
    rw [← he, ← hat_re hf]
    exact (Complex.re_le_norm _).trans ((h L).trans (mul_le_of_le_one_left hb hL))
  · obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (ss k f)
    change L _ = ‖_‖ at he
    rw [← he, ← neg_neg (L _), ← hat_im hf]
    exact ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans
      ((h L).trans (mul_le_of_le_one_left hb hL))

omit [Setup] [UIdx] in
lemma sym_zero (k : Axis) (i : Fin 4) : sym 0 k i = Complex.I * freq k i := by simp [sym]

omit [Setup] [UIdx] in
lemma ray_times (k : Axis) (i : Fin 4) : ‖sym 0 k‖ * ray k i = freq k i := by
  have he j : ‖sym 0 k j‖ = ‖freq k j‖ := by rw [sym_zero]; simp
  have hn : ‖sym 0 k‖ = ‖freq k‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (he j).le.trans (norm_le_pi_norm _ _)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (he j).ge.trans (norm_le_pi_norm _ _)
  rw [hn, ray, Pi.smul_apply, smul_eq_mul]
  by_cases h : freq k = 0
  · simp [h]
  exact mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h) _

omit [Setup] [UIdx] [CompleteSpace E] in
lemma dual_ext {x y : E} (h : ∀ L : E →L[ℝ] ℝ, L x = L y) : x = y := by
  obtain ⟨L,_,he⟩ := exists_dual_vector'' ℝ (x-y)
  exact sub_eq_zero.mp (norm_eq_zero.mp (Eq.trans he.symm (by rw [map_sub,h,sub_self])))

lemma cc_parts (h : Span) (hf : Cap topTime 0 f) :
    cc k (parts f) = ‖sym 0 k‖ • (fun i => ray k i • ss k f) := by
  funext i
  change (proj i : Frm E →L[ℝ] E) (cc k (parts f)) = ‖sym 0 k‖ • ray k i • _
  rw [smul_smul, ray_times, cc_map hf.parts]
  refine dual_ext fun L => ?_
  change L (cc k (pd i f)) = _
  rw [map_smul, ← hat_re (hf.pd i), hat_pd h.order.le hf, sym_zero]
  simp [hat_im hf.toFine]

lemma ss_parts (h : Span) (hf : Cap topTime 0 f) :
    ss k (parts f) = -(‖sym 0 k‖ • (fun i => ray k i • cc k f)) := by
  funext i
  change (proj i : Frm E →L[ℝ] E) (ss k (parts f)) = -(‖sym 0 k‖ • ray k i • _)
  rw [smul_smul, ray_times, ss_map hf.parts]
  refine dual_ext fun L => ?_
  change L (ss k (pd i f)) = _
  rw [map_neg,map_smul, ← neg_eq_iff_eq_neg, ← hat_im (hf.pd i),hat_pd h.order.le hf,sym_zero]
  simp [hat_re hf.toFine]

end

open CEFE.FormCalc

variable [FiniteDimensional ℝ E]

section
variable [UIdx] {u : Fld (Frm E)} {R : ℝ}

lemma edge_low (k : Axis) (h : Span) (hu : Cap topTime 0 u) :
    Low topTime 0 k (‖sym 0 k‖ * (‖curl k (cc k u)‖ + ‖curl k (ss k u)‖)) (edge₁ u) := by
  apply low_of_pair hu.toFine.edge₁
  let L : Frm (Frm E) →L[ℝ] Two E := alt₁.toContinuousLinearMap
  change ‖cc k (fun x => L (parts u x))‖ + ‖ss k (fun x => L (parts u x))‖ ≤ _
  rw [← cc_map hu.parts, ← ss_map hu.parts,cc_parts h hu,ss_parts h hu,map_neg,
    map_smul,map_smul,norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    mul_add, add_comm]
  exact le_rfl

lemma edge_cap (hR : 0 < R) (hu : Cap topTime R u) :
    Cap topTime R (edge₁ u) := by
  let L : Frm (Frm E) →L[ℝ] Two E := alt₁.toContinuousLinearMap
  have z x (hx : ∀ i, pd i u x = 0) : edge₁ u x = 0 := by
    change L (parts u x) = 0
    rw [show parts u x = 0 from funext hx,map_zero]
  exact ⟨hu.toFine.edge₁, fun x hx => z x fun i => (hu.derive hR i).left x hx,
    fun x hx => z x fun i => (hu.derive hR i).right x hx⟩

lemma edge_trim (hu : Quiet u) : trim (edge₁ u) = edge₁ (trim u) := by
  let L : Frm (Frm E) →L[ℝ] Two E := alt₁.toContinuousLinearMap
  have ht : trim (parts u) = parts (trim u) :=
    funext fun x => funext fun i => congrFun (hu.trim_pd i) x
  change trim (fun x => L (parts u x)) = fun x => L (parts (trim u) x)
  rw [← ht]
  simp only [trim,map_smul]
  rfl

end

lemma exclusion : Exclusion E := by
  let W : Wavelet (Two E) (Frm E) := H₂
  have hp := price_pos W
  refine ⟨2 * price W, mul_pos (by rarith) hp, ?_⟩
  intro _ h R hR u hu he k
  let B := ‖curl k (cc k u)‖ + ‖curl k (ss k u)‖
  have hb : 0 ≤ B := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [mul_assoc]
  apply Low.pair (W.fine_act (.range R) hu.edge₁.toFine) (mul_nonneg hp.le hb)
  change Low topTime 0 k (price W * B) (W.raw R (trim (edge₁ u)))
  rw [edge_trim hu]
  rcases hR.eq_or_lt with rfl|hpR
  · intro L
    unfold Wavelet.raw hat
    simpa using mul_nonneg (norm_nonneg L) (mul_nonneg hp.le hb)
  have hc : Cap topTime R (trim u) := by
    refine ⟨hu.trim.toFine, fun _ => trim_le, fun x hx => ?_⟩
    rcases le_total (x 0) firstTime with a|a
    · exact trim_le a
    rw [hu.trim_ge a]
    exact he x ⟨a,hx.2⟩ (by darith [hpR,hx.1])
  apply low_raw W h.order.le (edge_cap hpR hc) le_rfl hR hb
  have hh := edge_low k h (hc.weaken hR)
  have h₁ : cc k (trim u) = cc k u :=
    integral_congr_ae (ae_slab.mono fun _ hx => congrArg (_ • ·) (hu.trim_ge hx.1))
  have h₂ : ss k (trim u) = ss k u :=
    integral_congr_ae (ae_slab.mono fun _ hx => congrArg (_ • ·) (hu.trim_ge hx.1))
  rw [h₁,h₂] at hh
  exact hh

end Pulse

/-!
## Comm: Kernel commutators

A coefficient passing through a kernel. We keep a Lipschitz gain
and can pay one input derivative by velocity integration by parts on
each scale. With two available derivatives on the coefficient, subtract
the full Taylor term. This pays two input derivatives on the remainder.
On the Taylor piece, one of the derivatives trades a scale factor
for a modified kernel; then the Fourier smoothing gain applies.
-/

namespace Ripple
open scoped FilterAll Ultra.Grow

open ContinuousLinearMap
variable [Setup] {E F G J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (W : Wavelet G J) (L : E →L[ℝ] F →L[ℝ] G)

/-! ### Frozen action -/

section
variable [UIdx] {a : Fld E} {b c : V 4 → Fld E} {f : Fld F}

def piece (s : ℝ) (b : V 4 → Fld E) (f : Fld F) (x : V 4) :=
  W.scale s (fun y => L (b x y) (trim f y)) x

structure Reg (b : V 4 → Fld E) : Prop where
  cont : Continuous (fun z : V 4 × V 4 => b z.1 z.2)
  cd x : ContDiff ℝ ∞ (b x)

lemma piece_cts (hb : Reg b) (hf : Fine f) :
    Continuous (fun z : ℝ × V 4 => piece W L z.1 b f z.2) := by
  unfold piece Wavelet.scale
  apply drum_tank.cont
  have cy : Continuous (fun z : (ℝ × V 4) × V 4 => z.1.2 - z.1.1 • z.2) :=
    continuous_fst.snd.sub (continuous_fst.fst.smul continuous_snd)
  exact (W.cd.continuous.comp continuous_snd).clm_apply ((L.continuous.comp
    (hb.cont.comp (continuous_fst.snd.prodMk cy))).clm_apply (hf.trim.cont.comp cy))

lemma piece_cont (s : ℝ) (hb : Reg b) (hf : Fine f) : Continuous (piece W L s b f) :=
  (piece_cts W L hb hf).comp (continuous_const.prodMk continuous_id)

lemma piece_step (hb : Reg b) (hc : Reg c)
    (hf : Quiet f) {i : Fin 4} (hd : ∀ x, pd i (b x) = c x) (s : ℝ) :
    s • piece W L s b (pd i f) =
      piece (W.derived i) L s b f - s • piece W L s c f := by
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply,piece]
  rw [← W.scale_derived (f := fun y => L (b x y) (trim f y))
     (((L.contDiff.comp (hb.cd x)).clm_apply hf.trim.cd))]
  have e y : pd i (fun y => L (b x y) (trim f y)) y =
      L (c x y) (trim f y) + L (b x y) (trim (pd i f) y) := by
    rw [pd_bilinear L ((hb.cd x).differentiable (by simp) _) (hf.trim.diff _),hd,hf.trim_pd]
  simp only [Pi.smul_apply,Wavelet.scale,e,map_add]
  have cy : Continuous (fun v => x - s • v) :=
    continuous_const.sub ((continuous_const (y := s)).smul continuous_id)
  rw [integral_add,smul_add,add_sub_cancel_left]
  · exact drum_tank.int (W.cd.continuous.clm_apply ((L.continuous.comp
      ((hc.cd x).continuous.comp cy)).clm_apply (hf.trim.cont.comp cy)))
  · exact drum_tank.int (W.cd.continuous.clm_apply ((L.continuous.comp
      ((hb.cd x).continuous.comp cy)).clm_apply ((hf.pd i).trim.cont.comp cy)))

def Near (s : ℝ) (x y : V 4) := x ∈ slab ∧ y ∈ slab ∧ dist y x ≤ 2*s

lemma piece_le {Λ s A : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 ≤ s)
    (hb : Reg b) (hf : Quiet f) (hA : 0 ≤ A)
    (hl : ∀ x y, Near s x y → ‖b x y‖ ≤ A) :
    mass Λ (piece W L s b f) ≤ W.fee * (‖L‖ * A * mass Λ f) := by
  have cy : Continuous (fun z : V 4 × V 4 => z.2 - s • z.1) :=
    continuous_snd.sub ((continuous_const (y := s)).smul continuous_fst)
  have cg := hf.trim.cont.comp cy
  let g v x := L (b x (x-s•v)) (trim f (x-s•v))
  have cg' : Continuous (fun z : V 4 × V 4 => g z.1 z.2) :=
    (L.continuous.comp (hb.cont.comp (continuous_snd.prodMk cy))).clm_apply cg
  have cn := (W.cd.continuous.comp continuous_fst).clm_apply cg'
  unfold piece Wavelet.scale
  rw [Wavelet.fee, ← integral_mul_const]
  refine (localMass.integral (f := fun v x => W.density v (g v x)) drum_tank cn).trans
    (integral_mono_ae (drum_tank.int (localMass.cont cn))
      (drum_tank.int (W.cd.continuous.norm.mul continuous_const)) ?_)
  filter_upwards [ae_restrict_mem compact_drum.measurableSet] with v hv
  have cv : Continuous (g v) := cg'.comp ((continuous_const (y := v)).prodMk continuous_id)
  refine (localMass.lin _ cv).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hp := mul_nonneg (norm_nonneg L) hA
  have c : Continuous (fun x => trim f (x-s•v)) :=
    hf.trim.cont.comp (continuous_id.sub continuous_const)
  refine (localMass.le_mul cv c hp ?_).trans (mul_le_mul_of_nonneg_left ?_ hp)
  · intro x hx
    rcases le_total firstTime ((x-s•v) 0) with h|h
    · have hm := hl x (x-s•v) ⟨hx,⟨h, (drum_earlier hs hv x).time.trans hx.2⟩,drum_dist hv x hs⟩
      exact (L.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) (norm_nonneg _))
    · simp [g,trim_le h]
  · simp only [sub_eq_add_neg]
    have ha : (-(s•v)) 0 ≤ 0 := neg_nonpos.mpr (mul_nonneg hs
      (by darith [(drum_time hv).1] : 0 ≤ v 0))
    exact (hf.trim_shift ha).trans (mul_le_of_le_one_left mass_nonneg
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΛ ha)))

end

omit [Setup] in
lemma uniform {α : Type} [Nonempty α] {A : Hy ℝ}
    (p : Hy (α → Prop)) (z : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → z x ≲ A) :
    ∃ D : Hy ℝ, D ≲ A ∧ Ev (0 ≤ D) ∧ Ev (∀ x, p x → z x ≤ D) := by
  obtain ⟨C,hC,hp,hq⟩ := Budget.base.uniform p z (fun _ => A)
    (fun x hx => Budget.bound_base.mpr (h x hx))
  have : C ≲ 1 := Budget.bound_base.mp (Budget.base.bound_one.mpr hC)
  exact ⟨C * |A|, by vgrow [this],
    filter_all _ => mul_nonneg (¡hp).le (abs_nonneg _),
    filter_all _ => fun x hx => (le_abs_self _).trans ((¡hq) x hx)⟩

structure Small (s A : Hy ℝ) (b : Hy (V 4 → Fld E)) : Prop where
  reg : Ev (Reg b)
  val : ∀ x y : Hy (V 4), Ev (Near s x y) → ‖b x y‖ ≲ A

section
variable {b c : Hy (V 4 → Fld E)} {f : HF F} {s Λ A : Hy ℝ} {i : Fin 4}

lemma small_piece (hΛ : Ev (0 ≤ Λ)) (hs : Ev (0 ≤ s))
    (hf : Ev (Quiet f)) (hb : Small s A b) :
    mass Λ (piece W L s b f) ≲ A * mass Λ f := by
  obtain ⟨_,hd,hp,h⟩ := uniform (fun z : V 4 × V 4 => Near s z.1 z.2)
    (fun z => ‖b z.1 z.2‖) (fun z => hb.val z.1 z.2)
  refine (Bound.of_le (.of_forall mass_nonneg) (filter_all _ =>
    piece_le W L ¡hΛ ¡hs ¡hb.reg ¡hf ¡hp (fun x y => (¡h) (x,y)))).trans ?_
  vgrow [hd]

lemma step (hs : Ev (0 < s))
    (hf : Ev (Quiet f)) (hb : Ev (Reg b)) (hc : Ev (Reg c))
    (h : Ev (∀ x, pd i (b x) = c x))
    (u : mass Λ (piece (W.derived i) L s b f) ≲ s * A)
    (v : mass Λ (piece W L s c f) ≲ A) :
    mass Λ (piece W L s b (pd i f)) ≲ A := by
  have k : s * mass Λ (piece W L s b (pd i f)) ≲ s * A := by
    refine .trans (.of_le (filter_all _ => mul_nonneg (¡hs).le mass_nonneg) ?_)
      (u.add (.mul (.refl _) v))
    exact filter_all _ => by
      have hf' := (¡hf).toFine
      have cu := piece_cont (W.derived i) L s ¡hb hf'
      have cv := piece_cont W L s ¡hc hf'
      have ht := localMass.sub (Λ := Λ) (s := slab) cu (cv.const_smul s)
      rw [← piece_step W L ¡hb ¡hc ¡hf ¡h,localMass.smul,
        localMass.smul, abs_of_pos ¡hs] at ht
      exact ht
  vgrow [k,hs]

lemma once (hΛ : Ev (0 ≤ Λ)) (hs : Ev (0 < s))
    (hf : Ev (Quiet f)) (hb : Small s (s*A) b) (hc : Small s A c)
    (h : Ev (∀ x, pd i (b x) = c x)) :
    mass Λ (piece W L s b (pd i f)) ≲ A * mass Λ f := by
  have hp : Ev (0 ≤ s) := filter_all _ => (¡hs).le
  apply step W L hs hf hb.reg hc.reg h _ (small_piece W L hΛ hp hf hc)
  simpa only [← mul_assoc] using small_piece (W.derived i) L hΛ hp hf hb

/-! ### Taylor terms -/

lemma recover (hb : Ev (Reg b)) (hz : Ev (∀ x, b x x = 0))
    (hd : ∀ j (x y : Hy (V 4)), Ev (Near s x y) → ‖pd j (b x) y‖ ≲ A) :
    Small s (s*A) b := by
  obtain ⟨D,hdD,hp,h⟩ := uniform (A := A)
    (fun z : V 4 × V 4 => Near s z.1 z.2)
    (fun z => ∑ j, ‖pd j (b z.1) z.2‖)
    (fun z hz => Bound.sum fun j _ => hd j z.1 z.2 hz)
  refine ⟨hb,fun x y hy => ?_⟩
  have hv : Ev (‖b x y‖ ≤ D * (2*s)) := filter_all _ => by
    obtain ⟨hx,hy,hd⟩ := ¡hy
    have hc : Convex ℝ (slab ∩ Metric.closedBall x (2*s)) :=
      convex_slabTo.inter (convex_closedBall ..)
    have hh := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => ((¡hb).cd x).differentiable (by simp) _)
      (fun z hz => (norm_fderiv_le_sum_pd _ _).trans ((¡h) (x,z) ⟨hx,hz⟩))
      ⟨hx,Metric.mem_closedBall_self (dist_nonneg.trans hd)⟩ ⟨hy,hd⟩
    rw [(¡hz), sub_zero, ← dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hd ¡hp)
  exact (Bound.of_le (.of_forall (norm_nonneg _)) hv).trans (by vgrow [hdD])

end

def drop (a : Fld E) (x y : V 4) := a y - a x
def rem (a : Fld E) (x y : V 4) := drop a x y - fderiv ℝ a x (y-x)

section
omit [Setup]
variable {a : Fld E}

lemma reg_input (ha : Fine a) : Reg (fun _ => a) :=
  ⟨ha.cont.comp continuous_snd, fun _ => ha.cd⟩

lemma reg_drop (ha : Fine a) : Reg (drop a) :=
  ⟨(reg_input ha).cont.sub (ha.cont.comp continuous_fst), fun _ => ha.cd.sub contDiff_const⟩

lemma reg_rem (ha : Fine a) : Reg (rem a) :=
  ⟨(reg_drop ha).cont.sub (((ha.cd.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    (continuous_snd.sub continuous_fst)),
   fun x => ((reg_drop ha).cd x).sub
    ((fderiv ℝ a x).contDiff.comp (contDiff_id.sub contDiff_const))⟩

lemma d_drop (i : Fin 4) (x : V 4) : pd i (drop a x) = pd i a :=
  funext fun _ => pd_sub_const (a x)

lemma d_rem (ha : Fine a) (i : Fin 4) (x : V 4) :
    pd i (rem a x) = drop (pd i a) x :=
  funext fun y => (((ha.diff y).hasFDerivAt.sub_const (a x)).sub
    ((fderiv ℝ a x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).pd

end

structure Lip (A : Hy ℝ) (a : HF E) : Prop where
  fine : Ev (Fine a)
  bd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i a x‖ ≲ A

variable {a : HF E} {f : HF F} {A s Λ : Hy ℝ}

lemma Lip.input (ha : Lip A a) (i : Fin 4) : Small s A (fun _ => pd i a) :=
  ⟨filter_all _ => reg_input ((¡ha.fine).pd _),
   fun _ y h => ha.bd i y (filter_all _ => (¡h).2.1)⟩

lemma Lip.small (ha : Lip A a) : Small s (s*A) (drop a) := by
  refine recover (filter_all _ => reg_drop ¡ha.fine) (.of_forall fun _ => sub_self _) ?_
  simp only [d_drop]
  exact fun i => (ha.input i).val

lemma first (hΛ : Ev (0 ≤ Λ)) (hs : Ev (0 < s)) (ha : Lip A a) (hf : Ev (Quiet f))
    (i : Fin 4) :
    mass Λ (piece W L s (drop a) (pd i f)) ≲ A * mass Λ f :=
  once W L hΛ hs hf ha.small (ha.input i) (.of_forall (d_drop i))

lemma twice (hΛ : Ev (0 ≤ Λ)) (hs : Ev (0 < s))
    (ha : Ev (Fine a)) (hd : ∀ i, Lip A (pd i a)) (hf : Ev (Quiet f))
    (i j : Fin 4) :
    mass Λ (piece W L s (rem a) (pd i (pd j f))) ≲ A * mass Λ f := by
  have hr := show Small s (s*(s*A)) (rem a) by
    refine recover (filter_all _ => reg_rem ¡ha) (.of_forall (by simp [rem,drop])) ?_
    intro k x y h
    exact .trans (.of_abs_le (filter_all _ => by rw [d_rem ¡ha])) ((hd k).small.val x y h)
  have e k : Ev (∀ x, pd k (rem a x) = drop (pd k a) x) :=
    filter_all _ => d_rem ¡ha k
  exact step W L hs (filter_all _ => (¡hf).pd j) hr.reg ((hd i).small (s := s)).reg (e i)
    (by simpa only [mul_assoc] using once (W.derived i) L hΛ hs hf hr (hd j).small (e j))
    (first W L hΛ hs (hd i) hf j)

/-! ### Scale integration -/

def cum [UIdx] (R : ℝ) (b : V 4 → Fld E) (f : Fld F) : Fld J :=
  fun x => ∫ s in Set.Icc 0 R, piece W L s b f x

lemma cum_bound {R : Hy ℝ} (hR : Ev (0 ≤ R)) {b : Hy (V 4 → Fld E)}
    (hb : Ev (Reg b)) (hf : Ev (Fine f))
    (h : ∀ s : Hy ℝ, Ev (0 < s) → mass Λ (piece W L s b f) ≲ A) :
    mass Λ (cum W L R b f) ≲ R*A := by
  obtain ⟨D,hd,_,h⟩ := uniform (0 < ·) (fun s => mass Λ (piece W L s b f)) h
  refine .trans (.of_le (.of_forall mass_nonneg) ?_) (.mul (.refl _) hd)
  exact filter_all _ => by
    have ht : Tank (volume.restrict (Set.Icc 0 R)) := .of_cp isCompact_Icc
    have c := piece_cts W L ¡hb ¡hf
    refine (localMass.integral ht c).trans ((integral_mono_ae (ht.int (localMass.cont c))
      (ht.int (continuous_const (y := D))) ?_).trans ?_)
    · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (¡h) s hs.1
    · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ¡hR,sub_zero]

/-! ### Channel sharing

Passing a coefficient through a kernel means precisely the channel compatibility
below; it covers a scalar coefficient or a scalar density.
-/

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (U : Wavelet F H) (M : E →L[ℝ] H →L[ℝ] J)

def Share := ∀ v p y, W.density v (L p y) = M p (U.density v y)

section
variable [UIdx] [CompleteSpace H] [CompleteSpace J]

variable {u : Fld E} {g : Fld F}

lemma share_skim (h : Share W L U M) (hu : Fine u) (hg : Fine g) (s : ℝ) :
    W.skim s (fun x => L (u x) (g x)) - (fun x => M (u x) (U.skim s g x)) =
      piece W L s (drop u) g := by
  funext x
  have cy : Continuous (fun v => x-s•v) :=
    continuous_const.sub ((continuous_const (y := s)).smul continuous_id)
  have c := U.cd.continuous.clm_apply (hg.trim.cont.comp cy)
  simp only [Pi.sub_apply,Wavelet.skim,piece,Wavelet.scale]
  rw [← (M (u x)).integral_comp_comm, ← integral_sub]
  · congr 1
    funext v
    have e y : trim (fun x => L (u x) (g x)) y = L (u y) (trim g y) :=
      (map_smul (L (u y)) _ _).symm
    rw [e,drop,map_sub,sub_apply,map_sub,h v (u x)]
  · exact drum_tank.int (W.cd.continuous.clm_apply ((hu.bilin L hg).trim.cont.comp cy))
  · exact drum_tank.int ((M (u x)).continuous.comp c)
  · exact drum_tank.int c

lemma share_run (h : Share W L U M) (hu : Fine u) (hg : Fine g) (R : ℝ) :
    W.run R (fun x => L (u x) (g x)) - (fun x => M (u x) (U.run R g x)) =
      cum W L R (drop u) g := by
  funext x
  have ht : Tank (volume.restrict (Set.Icc 0 R)) := .of_cp isCompact_Icc
  have c : Continuous (fun s => U.skim s g x) := U.cont_scale hg.trim.cont x
  simp only [Pi.sub_apply,Wavelet.run_integral,cum]
  rw [← (M (u x)).integral_comp_comm (ht.int c), ← integral_sub]
  · exact integral_congr_ae (.of_forall fun _ => congrFun (share_skim W L U M h hu hg _) x)
  · exact ht.int (W.cont_scale (hu.bilin L hg).trim.cont x)
  · exact ht.int ((M (u x)).continuous.comp c)

/-- Leading Taylor term, expressed as an output multiplication. -/
lemma share_piece_rem (h : Share W L U M) (hu : Fine u) (hg : Fine g) (s : ℝ) (x : V 4) :
    piece W L s (drop u) g x = piece W L s (rem u) g x -
      ∑ k, M (pd k u x) (s • (U.coord k).skim s g x) := by
  let y (v : V 4) := x-s•v
  have cy : Continuous y :=
    continuous_const.sub ((continuous_const (y := s)).smul continuous_id)
  have cg := hg.trim.cont.comp cy
  let out k (v : V 4) := (U.coord k).density v (trim g (y v))
  have co k : Continuous (out k) := (U.coord k).cd.continuous.clm_apply cg
  have e k : M (pd k u x) (s • (U.coord k).skim s g x) =
      ∫ v in drum, s • M (pd k u x) (out k v) := by
    rw [map_smul,integral_smul,(M _).integral_comp_comm (drum_tank.int (co k)),
      Wavelet.skim,Wavelet.scale]
  have cv k : Continuous (fun v => s • M (pd k u x) (out k v)) :=
    ((M _).continuous.comp (co k)).const_smul s
  simp only [e]
  rw [← integral_finsetSum _ (fun k _ => drum_tank.int (cv k))]
  simp only [piece,Wavelet.scale]
  rw [← integral_sub]
  · congr 1
    funext v
    have ey : rem u x (x-s•v) = drop u x (x-s•v) + s • ∑ k, v k • pd k u x := by
      rw [rem, sub_right_comm x, sub_self,zero_sub,map_neg,sub_neg_eq_add,map_smul,
        fderiv_apply_eq_sum_pd]
    rw [ey,h v,h v,map_add,add_apply]
    rw [eq_sub_iff_add_eq,add_right_inj]
    simp only [out,Wavelet.coord,y,map_smul,map_sum,smul_apply,sum_apply,Finset.smul_sum]
  · exact drum_tank.int (W.cd.continuous.clm_apply ((L.continuous.comp
      (((reg_rem hu).cd x).continuous.comp cy)).clm_apply cg))
  · exact drum_tank.int (continuous_finsetSum _ (fun k _ => cv k))

lemma share_rem (h : Share W L U M) (hu : Fine u) (hg : Quiet g) (R : ℝ) (i : Fin 4) :
    cum W L R (drop u) (pd i g) = cum W L R (rem u) (pd i g) -
      ∑ k, fun x => M (pd k u x) (((U.coord k).derived i).run R g x) := by
  funext x
  have ht : Tank (volume.restrict (Set.Icc 0 R)) := .of_cp isCompact_Icc
  let D k := (U.coord k).derived i
  have cg k : Continuous (fun s => (D k).skim s g x) :=
    (D k).cont_scale hg.trim.cont x
  have cv k : Continuous (fun s => M (pd k u x) ((D k).skim s g x)) :=
    (M _).continuous.comp (cg k)
  have e k : M (pd k u x) (((U.coord k).derived i).run R g x) =
      ∫ s in Set.Icc 0 R, M (pd k u x) ((D k).skim s g x) := by
    rw [(M _).integral_comp_comm (ht.int (cg k)), Wavelet.run_integral]
  simp only [cum,Pi.sub_apply,Finset.sum_apply,e]
  rw [← integral_finsetSum _ (fun k _ => ht.int (cv k)), ← integral_sub]
  · congr 1
    funext s
    have d k : (D k).skim s g x = s • (U.coord k).skim s (pd i g) x :=
      congrFun ((U.coord k).skim_derived hg s i).symm x
    simp only [d]
    exact share_piece_rem W L U M h hu (hg.pd i).toFine s x
  · exact ht.int ((piece_cts W L (reg_rem hu) (hg.pd i).toFine).comp
      (continuous_id.prodMk continuous_const))
  · exact ht.int (continuous_finsetSum _ fun k _ => cv k)

end

/-! ### Commutator estimates -/

section
variable [FiniteDimensional ℝ H] [CompleteSpace J] {R : Hy ℝ}

lemma skim (h : Share W L U M) (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R))
    (ha : Lip A a) (hf : Ev (Quiet f)) :
    mass Λ (W.skim R (fun x => L (a x) (f x)) -
      (fun x => M (a x) (U.skim R f x))) ≲ R * A * mass Λ f :=
  .trans (.of_abs_le (filter_all _ => by
    rw [share_skim W L U M h ¡ha.fine (¡hf).toFine]))
    (small_piece W L hΛ hR hf ha.small)

lemma run (h : Share W L U M) (hΛ : Ev (0 ≤ Λ)) (hR : Ev (0 ≤ R))
    (ha : Lip A a) (hf : Ev (Quiet f)) (i : Fin 4) :
    mass Λ (W.run R (fun x => L (a x) (pd i f x)) -
      (fun x => M (a x) (U.run R (pd i f) x))) ≲ R * A * mass Λ f := by
  simp only [mul_assoc]
  have cg : Ev (Fine (pd i f)) := filter_all _ => (¡hf).toFine.pd i
  exact .trans (.of_abs_le (filter_all _ => by rw [share_run W L U M h ¡ha.fine ¡cg]))
    (cum_bound W L hR (ha.small (s := R)).reg cg (fun _ hs => first W L hΛ hs ha hf i))

lemma second [FiniteDimensional ℝ F]
    (h : Share W L U M) (ht : Ev Span) (hΛ : Ev (0 ≤ Λ))
    (ha : Lip A a) (hd : ∀ i, Lip A (pd i a)) (hf : Ev (Quiet f)) (i j : Fin 4) :
    mass Λ (W.send (fun x => L (a x) (pd i (pd j f) x)) -
      (fun x => M (a x) (U.send (pd i (pd j f)) x))) ≲ A * mass Λ f := by
  let D k := (U.coord k).derived i
  have cf : Ev (Quiet (pd j f)) := filter_all _ => (¡hf).pd _
  have cg : Ev (Fine (pd i (pd j f))) := filter_all _ => (¡cf).toFine.pd _
  have tail : mass Λ (cum W L reach (rem a) (pd i (pd j f))) ≲ A * mass Λ f :=
    (cum_bound W L (.of_forall reach_pos.le) (filter_all _ => reg_rem ¡ha.fine)
      cg (fun _ hs => twice W L hΛ hs ha.fine hd hf i j)).trans (by vgrow [])
  have lead : Fathom .base slab Λ (A * mass Λ f)
      (∑ k, fun x => M (pd k a x) ((D k).run reach (pd j f) x)) := by
    refine .sum _ fun k _ => .bilin M (hd k).fine
      (fun x hx => Budget.bound_base.mpr (ha.bd k x hx)) (Fathom.base.mpr ⟨?_,?_⟩)
    · exact filter_all _ => (D k).fine_act (.range reach) (¡cf).toFine
    obtain ⟨C,_,hc⟩ := Pulse.smoothing (D k)
    exact le_bound (.of_forall mass_nonneg)
      (filter_all _ => hc ¡ht ¡hΛ reach_pos.le ¡hf j)
  refine .trans (.of_le (.of_forall mass_nonneg) ?_) (tail.add (Fathom.base.mp lead).2)
  exact filter_all _ => by
    simp only [Wavelet.send]
    rw [share_run W L U M h ¡ha.fine ¡cg, share_rem W L U M h ¡ha.fine ¡cf]
    refine localMass.sub ?_ (¡lead.fine).cont
    apply (Tank.of_cp isCompact_Icc).cont
    exact (piece_cts W L (reg_rem ¡ha.fine) ¡cg).comp (continuous_snd.prodMk continuous_fst)

end

lemma comm [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] : SlabComm L := by
  have hm : Share muff L muff L := fun v p y =>
    (map_smul (L p) (beatDensity v) y).symm
  have hb k : Share (brick k) L (brick k) L := fun v p y =>
    (map_smul (L p) (v k * beatDensity v) y).symm
  exact {
    skim := fun _ hΛ hR ha hf hl => skim _ _ _ _ hm hΛ hR ⟨ha,hl⟩ hf
    run := fun _ hΛ hR ha hf hl k => run _ _ _ _ (hb k) hΛ hR ⟨ha,hl⟩ hf
    second := fun ht hΛ ha hf hl hd k => second _ _ _ _ (hb k) ht hΛ ⟨ha,hl⟩
      (fun i => ⟨filter_all _ => (¡ha).pd i,fun j => hd j i⟩) hf }

end Ripple

theorem slabProvider : SlabAPI where
  smoothing W := Pulse.smoothing W
  exclusion _ := Pulse.exclusion
  comm L := Ripple.comm L
  scalar W := fun _ hΛ hR ha hf hl =>
    Ripple.run W (ContinuousLinearMap.lsmul ℝ ℝ) W (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ _ _ => map_smul _ _ _) hΛ hR ⟨ha,hl⟩ hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.slabProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
