module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWGeoPrismLoopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Optical windows

Contract `WindowTheory` gives the integrated ray reading prediction in
the yard gauge when the pre-gauge metric is locally described by a prism.
Past convention for yard and for `Yard.test`. The prism and oscillator
formulas themselves use future convention. See ADS X (window measurement).

Also exact lemmas on real readings, the folding identity and lab test
algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Wave Wave.WStable Ultra
open Matrix Set Filter MeasureTheory
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Ray

/-! ## The window mean-value identity -/

def slit (t : ℝ) : Set ℝ := Icc (t-2*π) (t+2*π)

private lemma slit_le (t : ℝ) : t-2*π ≤ t+2*π :=
  (sub_le_self _ Real.two_pi_pos.le).trans (le_add_of_nonneg_right Real.two_pi_pos.le)

lemma w_zero {u t : ℝ} (h : u ∉ Ioc (t-2*π) (t+2*π)) : w (u-t) = 0 := by
  apply support_w
  by_contra! e
  have ee := abs_lt.mp e
  apply h
  constructor
  · linarith only [ee.1]
  · linarith only [ee.2]

lemma w_integral (f : ℝ → ℝ) (t : ℝ) :
    ∫ u, w (u-t) * f u = ∫ u in t-2*π..t+2*π, w (u-t) * f u := by
  rw [intervalIntegral.integral_of_le (slit_le t)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by rw [w_zero hu, zero_mul])).symm

open intervalIntegral in
private lemma fold_aux {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∃ x ∈ Icc (t-2*π) t,
      ∫ u in t-2*π..t+2*π, w (u-t) * f u = ∫ u in x..x+2*π, f u := by
  let a := t-2*π
  have hat : a ≤ t := sub_le_self _ Real.two_pi_pos.le
  -- W rises across the left half of the window
  let W (x : ℝ) := Real.smoothTransition (x-t+π+1/2)
  have hd : ContDiff ℝ 1 W := Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).add contDiff_const)
  have hW x := (hd.differentiable one_ne_zero x).hasDerivAt
  have hc := hd.continuous_deriv le_rfl
  have hi : IntervalIntegrable (deriv W) volume a t := hc.intervalIntegrable ..
  have ha : W a = 0 :=
    Real.smoothTransition.zero_of_nonpos (by dsimp [a]; linarith only [Real.two_le_pi])
  have ht : W t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [Real.two_le_pi])
  have hm : Monotone W := fun _ _ h => Real.smoothTransition.monotone (by gcongr)
  -- F slides a full cycle integral
  let F x := ∫ u in x..x+2*π, f u
  have hF (x) : HasDerivAt F (f (x+2*π) - f x) x := by
    have h := (integral_hasFDerivAt (hf.intervalIntegrable x (x+2*π))
      (hf.stronglyMeasurableAtFilter ..) (hf.stronglyMeasurableAtFilter ..)
      hf.continuousAt hf.continuousAt).comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk ((hasDerivAt_id' x).add_const (2*π)))
    change HasDerivAt F ((1:ℝ) • _ - (1:ℝ) • _) x at h
    simpa only [one_smul] using h
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    hFc.continuousOn hi (fun _ _ => hm.deriv_nonneg)
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hW y) hi, ht, ha, sub_zero, mul_one] at he
  -- FTC product rule
  have sh (g : ℝ → ℝ) :
      ∫ u in t..t+2*π, g u = ∫ u in a..t, g (u+2*π) := by
    rw [integral_comp_add_right, show a+2*π = t from sub_add_cancel ..]
  let J (u) := (f (u+2*π) - f u) * W u
  have plus : Continuous (fun u => f (u+2*π)) := hf.comp (continuous_id.add continuous_const)
  have iJ : IntervalIntegrable J volume a t :=
    ((plus.sub hf).mul hd.continuous).intervalIntegrable ..
  have iK : IntervalIntegrable (fun u => F u * deriv W u) volume a t :=
    (hFc.mul hc).intervalIntegrable ..
  have eF := integral_eq_sub_of_hasDerivAt
    (fun y _ => (hF y).mul (hW y)) (iJ.add iK)
  dsimp only [Pi.mul_apply] at eF
  rw [ht, ha, mul_zero, mul_one, sub_zero, intervalIntegral.integral_add iJ iK, he] at eF
  -- regather
  let G (u) := w (u-t) * f u
  have cg : Continuous G :=
    (smooth_w.continuous.comp (continuous_id.sub continuous_const)).mul hf
  rw [uIcc_of_le hat] at hx
  refine ⟨x,hx,?_⟩
  change ∫ u in a..t+2*π, G u = F x
  have cg' : Continuous (fun u => G (u+2*π)) := cg.comp (continuous_id.add continuous_const)
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable a t)
    (cg.intervalIntegrable t _), sh G, ← intervalIntegral.integral_add
    (cg.intervalIntegrable ..) (cg'.intervalIntegrable ..),
    eq_sub_of_add_eq' eF, show F t = _ from sh f, ← intervalIntegral.integral_sub
    (plus.intervalIntegrable ..) iJ]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hat]
  intro u hu
  have h : w (u-t) = W u := by
    rw [w, Real.smoothTransition.zero_of_nonpos (show u-t-π+1/2 ≤ 0 by
      linarith only [hu.2, Real.two_le_pi]), sub_zero]
  have h' : w (u+2*π-t) + W u = 1 := by
    have hlu : t-2*π ≤ u := hu.1
    have he := fold_w (t := u+2*π-t) (by
      constructor
      · linarith only [hlu]
      · linarith only [hu.2])
    rwa [show u+2*π-t-2*π = u-t by ring, h] at he
  dsimp only [G, J]
  rw [h, eq_sub_of_add_eq h']
  ring

theorem exists_window_mean {t : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (slit t)) :
    ∃ x ∈ Icc (t-2*π) t, ∫ u, w (u-t) * f u = ∫ u in x..x+2*π, f u := by
  let g u := f (projIcc _ _ (slit_le t) u)
  have hg : Continuous g := hf.domRestrict.comp continuous_projIcc
  have he : EqOn g f (slit t) := fun u hu => by unfold g; rw [projIcc_of_mem _ hu]
  obtain ⟨x,hx,eq⟩ := fold_aux hg t
  refine ⟨x,hx,?_⟩
  rw [w_integral]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (slit_le t)]
    intro u hu
    dsimp
    rw [he hu]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_add_of_nonneg_right Real.two_pi_pos.le)]
    exact he.mono (Icc_subset_Icc hx.1 (by gcongr; exact hx.2))

/-! ## Real readings -/

def ClearWindow (t : ℝ) (j : Metric) : Prop :=
  ∀ x : ESU, x.1 ∈ slit t → ContinuousAt j x

variable {g j k : Metric} {t : ℝ}

namespace Good

variable [FlowTheory] (hg : Good g) (hj : ClearWindow t j)
include hg

lemma continuous_flow {X : Type*} [TopologicalSpace X] {p : X → Point} {a b : X → ℝ}
    (s : Sense) (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hn : ∀ x, (p x).2 ≠ 0) :
    Continuous (fun x => flow g s (a x) (b x) (p x)) := by
  have hc : Continuous (fun x => pack (p x)) := hp.fst.subtype_val.prodMk hp.snd
  have hq : Continuous (fun x => pack (flow g s (a x) (b x) (p x))) := by
    simp only [← liftFlow_pack]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hg.cd_joint s _ _ (pack_valid (hn x))).continuousAt.comp
        (f := fun x => (a x,b x,pack (p x))) (ha.prodMk (hb.prodMk hc)).continuousAt
  have h₁ : Continuous (fun x => (flow g s (a x) (b x) (p x)).1) :=
    continuous_induced_rng.mpr hq.fst
  exact h₁.prodMk hq.snd

include hj

lemma continuousAt_sample (x : S2 × ℝ) (hx : x.2 ∈ slit t) :
    ContinuousAt (Function.uncurry (sample g j)) x := by
  let p (x : S2 × ℝ) : Point := (1,x.1.1)
  let q (x : S2 × ℝ) := flow g .pos 0 x.2 (p x)
  have hn (x) : (p x).2 ≠ 0 := sph.incl_ne_zero x.1
  have cq : Continuous q :=
    hg.continuous_flow .pos continuous_const continuous_snd
      (continuous_const.prodMk continuous_fst.subtype_val) hn
  let B (x : S2 × ℝ) : ESU := (x.2,(q x).1)
  let G (x : S2 × ℝ) := (g (B x),(q x).2,j (B x))
  have cb : Continuous B := continuous_snd.prodMk cq.fst
  have cg : ContinuousAt G x :=
    (hg.regular.continuous.comp cb).continuousAt.prodMk
      (cq.snd.continuousAt.prodMk ((hj _ hx).comp cb.continuousAt))
  exact ((hg.reg (B x)).base.cts_readReal .pos (hg.flow_ne .pos 0 x.2 (hn x))
    (j (B x))).comp (f := G) cg

lemma continuousOn_sample (n : S2) : ContinuousOn (sample g j n) (slit t) :=
  fun u hu => ((hg.continuousAt_sample hj (n,u) hu).comp (f := fun u => (n,u))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma continuous_w_mul_sample :
    Continuous (fun x : S2 × ℝ => w (x.2-t) * sample g j x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.2 ∈ slit t
  · exact (smooth_w.continuous.comp
      (continuous_snd.sub continuous_const)).continuousAt.mul
        (hg.continuousAt_sample hj x hx)
  · apply continuousAt_const (y := 0) |>.congr_of_eventuallyEq
    have hc : IsClosed (slit t) := isClosed_Icc
    filter_upwards [continuousAt_snd (hc.isOpen_compl.mem_nhds hx)] with z (hz : z.2 ∉ slit t)
    rw [w_zero (fun h => hz (Ioc_subset_Icc_self h)), zero_mul]

lemma integrable_w_mul_sample (n : S2) : Integrable (fun u => w (u-t) * sample g j n u) := by
  have h : Continuous (fun u => w (u-t) * sample g j n u) :=
    (hg.continuous_w_mul_sample hj).comp (f := fun u => (n,u)) (continuous_const.prodMk continuous_id)
  refine h.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (K := slit t) isCompact_Icc ?_)
  intro u hu
  by_contra hn
  exact hu (by dsimp; rw [w_zero (fun h => hn (Ioc_subset_Icc_self h)), zero_mul])

lemma continuous_opReal : Continuous (opReal g w j t) := by
  unfold opReal
  simp only [w_integral]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (hg.continuous_w_mul_sample hj) continuous_const

lemma opReal_add (hk : ClearWindow t k) (n : S2) :
    opReal g w (j+k) t n = opReal g w j t n + opReal g w k t n := by
  rw [opReal, opReal, opReal, ← integral_add (hg.integrable_w_mul_sample hj n)
    (hg.integrable_w_mul_sample hk n)]
  simp only [sample_record, record_add, mul_add]

/-- Window reading reduces to a plain reading over *some* translated full cycle. -/
lemma opReal_exists (n : S2) :
    ∃ a ∈ Icc (t-2*π) t, opReal g w j t n =
      reading g j a (a+2*π) (flow g .pos 0 a (1,n.1)) := by
  obtain ⟨a,ha,he⟩ := exists_window_mean (hg.continuousOn_sample hj n)
  refine ⟨a,ha,?_⟩
  rw [hg.reading_rebase j _ _ _ (show ((1,n.1) : Point).2 ≠ 0 from sph.incl_ne_zero n)]
  exact he

end Good

lemma opReal_congr (he : ∀ x : ESU, x.1 ∈ slit t → j x = k x) (n : S2) :
    opReal g w j t n = opReal g w k t n := by
  rw [opReal, opReal, w_integral, w_integral]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (slit_le t)]
  intro u hu
  simp only [sample]
  rw [he (_,_) hu]

lemma opReal_smul (j : Metric) (c : ℝ) (n : S2) :
    opReal g w (c • j) t n = c * opReal g w j t n := by
  rw [opReal, opReal, ← integral_const_mul]
  simp only [sample_record, record_smul, mul_left_comm _ c]

lemma opReal_empty [FlowTheory] (hj : Coeff j) (t : ℝ) (n : S2) :
    opReal empty w j t n = delay1 j 0 (1,n.1) := by
  have hw : ClearWindow t j := fun _ _ => hj.toRegular.continuous.continuousAt
  obtain ⟨a, _, he⟩ := empty_good.opReal_exists hw n
  exact he.trans (delay1_shift hj 0 a (p := (1,n.1)) (sph.incl_ne_zero n))

lemma opReal_inv [FlowTheory] [GaugeTheory] (hg : Good g)
    (he : ∀ x, pull (g (ESU.inversion x)) (ESU.mirrorRot x) = g x)
    {τ : ℝ} (hj : ∀ x : ESU, x.1 ∈ slit t →
      pull (j (ESU.inversion x)) (ESU.mirrorRot x) = τ • j x) (n : S2) :
    opReal g w j t (-n) = τ * opReal g w j t n := by
  classical
  let k : Metric := fun x => if x.1 ∈ slit t then j x else 0
  have eq (x : ESU) (hx : x.1 ∈ slit t) : j x = k x := (ite_eq_left hx).symm
  rw [opReal_congr eq (-n), opReal_congr eq n]
  apply opReal_inversion hg he
  intro x
  simp only [k, show (ESU.inversion x).1 = x.1 from rfl]
  split_ifs with hx
  · exact hj x hx
  · rw [mul_zero, zero_mul, smul_zero]

end Ray

/-! ## Parity -/

namespace DiskChart

lemma stereo_inversion (p : ESU) :
    ESU.stereo (ESU.inversion p) = Yard.flip (ESU.stereo p) := by
  rw [ESU.stereo_apply, ESU.stereo_apply, vecT_tx, vecT_tx, Yard.flip, sp_tx,
    sph.stereo_apply, sph.stereo_apply]
  change tx p.1 ((1+sph.sign true*S3.z p.2⁻¹)⁻¹ • S3.xyz p.2⁻¹) =
    tx p.1 (-((1+sph.sign true*S3.z p.2)⁻¹ • S3.xyz p.2))
  rw [S3.xyz_inv, S3.z_inv, smul_neg]

lemma yard_flip_eq (x : V 4) : Yard.flip x = -eta 4 *ᵥ x := by
  rw [Yard.flip, neg_mulVec]
  conv_rhs => rw [← tx_sp x, ← Canvas.timeFlip, Canvas.timeFlip_tx,
    ← tx_neg, neg_neg]

lemma cd_flip {k : ℕ∞ω} : ContDiff ℝ k Yard.flip := by
  rw [show Yard.flip = _ from funext yard_flip_eq]
  exact (matCL 4 4 (-eta 4)).contDiff

lemma jacmat_flip (x : V 4) : jacmat Yard.flip x = -eta 4 := by
  rw [← jac_flat4, show Yard.flip = _ from funext yard_flip_eq]
  exact (hasJacAt_flat_iff.mpr (matCL 4 4 (-eta 4)).hasFDerivAt).jac

variable {p : ESU}

lemma inversion_source (hp : p ∈ ESU.stereo.source) :
    ESU.inversion p ∈ ESU.stereo.source := by
  rwa [ESU.mem_stereo, ESU.z_inversion, ← ESU.mem_stereo]

lemma diskFrame_inversion (hp : p ∈ ESU.stereo.source) :
    diskFrame (ESU.stereo (ESU.inversion p)) * ESU.mirrorRot p =
      -eta 4 * diskFrame (ESU.stereo p) := by
  have e := jac_comp p (ESU.isChart_stereo.cdAt (inversion_source hp)) (ESU.cd_inversion p)
  rw [show ESU.stereo ∘ ESU.inversion = Yard.flip ∘ ESU.stereo from funext stereo_inversion,
    jac_comp p (cdAt_flat_iff.mpr cd_flip.contDiffAt) (ESU.isChart_stereo.cdAt hp),
    jac_flat4, jacmat_flip] at e
  simp only [diskFrame, ESU.stereo.left_inv hp, ESU.stereo.left_inv (inversion_source hp)]
  rw [Matrix.mul_assoc, ← ESU.jac_inversion, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]

lemma framed_inversion_pull (g : Rep) (hp : p ∈ ESU.stereo.source) :
    pull (framed g (ESU.inversion p)) (ESU.mirrorRot p) =
      pull (pull (g (Yard.flip (ESU.stereo p))) (-eta 4)) (diskFrame (ESU.stereo p)) := by
  rw [framed_eq (inversion_source hp), pull_pull, diskFrame_inversion hp, stereo_inversion,
    pull_pull]

lemma mirror_inversion (p : ESU) : ESU.mirror (ESU.inversion p) = ESU.inversion (ESU.mirror p) := by
  rw [mirror_inv, ← inv_opposite, ESU.inversion_inversion]

lemma foldDisk_inversion (p : ESU) :
    foldDisk (ESU.inversion p) = Yard.flip (foldDisk p) := by
  simp only [foldDisk, ESU.z_inversion, mirror_inversion]
  split_ifs <;> exact stereo_inversion _

lemma foldFrame_inversion (p : ESU) :
    foldFrame (ESU.inversion p) * ESU.mirrorRot p = -eta 4 * foldFrame p := by
  simp only [foldFrame, ESU.z_inversion]
  split_ifs with hp
  · exact diskFrame_inversion (source hp)
  have hm : 0 ≤ ESU.z (ESU.mirror p) := by
    rw [ESU.z_mirror]; exact neg_nonneg.mpr (le_of_not_ge hp)
  rw [mirror_inversion, Matrix.mul_assoc, mirrorRot_inv_mul, mul_one]
  conv_rhs => rw [← Matrix.mul_assoc, ← diskFrame_inversion (source hm),
    Matrix.mul_assoc, ESU.mirrorRot_mirror, ESU.mirrorRot_transpose_mul, mul_one]

lemma pull_const_smul (g A : Mat 4 4) (c : ℝ) : pull (c • g) A = c • pull g A := by
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul]

lemma doubled_parity {g : Rep} {τ : ℝ}
    (he : pull (g (Yard.flip (foldDisk p))) (-eta 4) = τ • g (foldDisk p)) :
    pull (doubled g (ESU.inversion p)) (ESU.mirrorRot p) = τ • doubled g p := by
  rw [doubled_fold, doubled_fold, pull_pull, foldFrame_inversion, ← pull_pull,
    foldDisk_inversion, he, pull_const_smul]

end DiskChart

/-! ## Yard test algebra -/

open DiskChart

variable [Request] [Design]

namespace Yard

section
variable [Moment]

def Audible (t : ℝ) (col : Rep) : Prop :=
  ∀ x, Prism.Open t x →
    ContinuousAt col x ∧ (defZ x = 0 → col x = 0)

variable {t : ℝ} {f g : Rep}

lemma Audible.add (hf : Audible t f) (hg : Audible t g) : Audible t (f+g) :=
  fun x hx => ⟨(hf _ hx).1.add (hg _ hx).1,
    fun hz => by rw [Pi.add_apply, (hf x hx).2 hz, (hg x hx).2 hz, add_zero]⟩

lemma Audible.smul (hf : Audible t f) (c : ℝ) : Audible t (c • f) :=
  fun x hx => ⟨continuousAt_const.smul (hf _ hx).1,
    fun hz => by rw [Pi.smul_apply, (hf x hx).2 hz, smul_zero]⟩

end

variable [Scene] [Yard]

section
open SmoothBranching.Extensions
variable [UIdx]

/-- Real lab column test: window centered at t; ray based at time zero. -/
def test (t : ℝ) (n : S2) (col : Rep) : ℝ :=
  Ray.opReal sky w (doubled (act col)) t n

lemma act_add (f g : Rep) : act (f+g) = act f + act g := by
  funext x
  simp only [act, pull, Pi.add_apply, mul_add, add_mul, smul_add]

lemma act_smul (f : Rep) (c : ℝ) : act (c • f) = c • act f := by
  funext x
  simp only [Pi.smul_apply, act, pull_const_smul]
  rw [smul_comm]

lemma test_smul (t) (n) (c : ℝ) (f) : test t n (c • f) = c * test t n f := by
  rw [test, act_smul, doubled_smul, Ray.opReal_smul, test]

/-- The test uses only the indicated patch of the column. -/
structure Panel : Prop where
  continuous {t : ℝ} {f : Rep} (hf : Audible t f) :
    Continuous (fun n => test t n f)
  add {t : ℝ} {f g : Rep} (hf : Audible t f) (hg : Audible t g) (n : S2) :
    test t n (f+g) = test t n f + test t n g
  congr {t : ℝ} {f g : Rep} (he : ∀ x, Prism.Open t x → f x = g x) (n : S2) :
    test t n f = test t n g
  inversion {t : ℝ} {f : Rep} {τ : ℝ}
    (he : ∀ x, Prism.Open t x → pull (f (flip x)) (-eta 4) = τ • f x) (n : S2) :
    test t (-n) f = τ * test t n f

lemma Gauge.act_parity (h : Gauge) {f : Rep} (x : V 4) {τ : ℝ}
    (he : pull (f (flip (psi x))) (-eta 4) = τ • f (psi x)) :
    pull (act f (flip x)) (-eta 4) = τ • act f x := by
  have eq (y) : jacmat psi (flip y) * (-eta 4) = (-eta 4) * jacmat psi y := by
    have hp := h.smooth.differentiable (by decide)
    have hf := (cd_flip (k := 1)).differentiable one_ne_zero
    have e := jacmat_comp (hp _) (hf y)
    rw [show psi ∘ flip = flip ∘ psi from funext h.flips, jacmat_comp (hf _) (hp y),
      jacmat_flip, jacmat_flip] at e
    exact e.symm
  simp only [act, h.scale_flip, h.flips]
  rw [pull_const_smul, pull_pull, eq, ← pull_pull, he, pull_const_smul, smul_comm]

lemma Gauge.continuousAt_column (h : Gauge) {f : Rep} {p : ESU}
    (hc : ContinuousAt f (psi (foldDisk p)))
    (hw : defZ (psi (foldDisk p)) = 0 → f (psi (foldDisk p)) = 0) :
    ContinuousAt (doubled (act f)) p := by
  apply continuousAt_doubled
  · exact (h.smooth_scale.continuous.continuousAt.pow 2).smul
      (continuousAt_pull (hc.comp h.smooth.continuous.continuousAt)
        (h.smooth.contDiffAt.jacmat (r := ∞) (by simp)).continuousAt)
  · intro hz
    rw [act, hw (h.side.wall _ (by rw [defZ_foldDisk, hz, abs_zero])), pull, mul_zero,
      zero_mul, smul_zero]

private lemma make_panel [Ray.FlowTheory] [Ray.GaugeTheory] (hg : Ray.Good sky)
    (hs : Setup) (hp : Gauge) (hw : ∀ t (p : ESU), p.1 ∈ Ray.slit t →
      Prism.Open t (psi (foldDisk p))) : Panel := by
  have cw {t : ℝ} {f : Rep} (hf : Audible t f) :
      Ray.ClearWindow t (doubled (act f)) := by
    intro p h
    obtain ⟨hc,hz⟩ := hf _ (hw t p h)
    exact hp.continuousAt_column hc hz
  refine ⟨fun hf => hg.continuous_opReal (cw hf), ?_, ?_, ?_⟩
  · intro t f g hf hg' n
    rw [test, act_add, doubled_add]
    exact hg.opReal_add (cw hf) (cw hg') n
  · intro t f g he n
    refine Ray.opReal_congr (fun p h => ?_) n
    rw [doubled_fold, doubled_fold, act, act, he _ (hw _ _ h)]
  · intro t f τ he n
    apply Ray.opReal_inv hg
    · intro p
      have h := hs.long.flip (foldDisk p)
      simpa only [sky, one_smul] using (doubled_parity (p := p) (τ := 1)
        (h.trans (one_smul ℝ _).symm))
    · exact fun p h => doubled_parity (hp.act_parity _ (he _ (hw _ _ h)))

end

theorem panel [Ray.FlowTheory] [Ray.GaugeTheory] [DoubleTheory]
    [Sparse] [YardOK] : Ev Panel := by
  obtain ⟨b, hb⟩ := YardOK.small.bound 0
  have hε : 0 < (1+2*π)⁻¹ := by positivity
  filter_upwards [YardOK.setup, YardOK.gauge, YardOK.ray_sky.good, hb, small_sqrt b 1 zero_lt_one,
    little_one_iff.mpr d_small hε] with i hs hp hg hb hsmall hd
  rw [abs_of_pos d_pos, abs_one, mul_one] at hd
  have hwidth : 1+2*π ≤ d ^ (-3 : ℝ) := by
    have hc := Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one (show (1:ℝ) < 3 by norm_num)
    rw [Real.rpow_one] at hc
    rw [Real.rpow_neg d_pos.le]
    exact (le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos d_pos _)).mpr (hc.le.trans hd)
  apply make_panel hg hs hp
  intro t p h
  have hm := foldDisk_mem p
  refine ⟨?_,tube_iff.mp (hp.side.mem hm)⟩
  refine (abs_sub_le _ (foldDisk p 0) _).trans (le_trans (add_le_add ?_ ?_) hwidth)
  · exact (norm_le_pi_norm _ 0).trans ((norm_le_jnorm ..).trans ((hb _).trans hsmall))
  · rw [foldDisk_time, abs_le]
    constructor
    · linarith only [h.1]
    · linarith only [h.2]

end Yard

/-! ## Prediction in a fitted prism -/

variable [SecMetric] [OptNorm]
  [Scene] [Puffer] [Yard]

/-- Read a real fitted column. Compare with the polarized delay,
evaluating on a twistor of the ray determined at the window center
(reverse momentum there). The estimate is relative to the energy
scale at that time, not to the energy at the original vertex. -/
class WindowTheory : Prop where
  prediction : Ev (∀ t : ℝ, |t| ≤ m ^ (-0.91 : ℝ) →
    ∀ p : Prism, p.Fits Puffer.g (-t) → ∀ v col, p.Caught v col (-t) →
    ∀ (n₀ n : S2) (e : ℝ), 0 < e →
      Ray.flow Yard.sky .pos 0 t (1,n₀.1) = (1,-(e • n.1)) →
      ∀ Z, Delay.OnRay Z (-t) (1,n.1) →
      |Yard.test t n₀ (Canvas.rev col) -
        e * p.a * 4 * qOpt * (Delay.expect Z p.wave v).re| ≤ e * M ^ (0.72 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
