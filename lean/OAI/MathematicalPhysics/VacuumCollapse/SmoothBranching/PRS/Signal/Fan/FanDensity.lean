module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Fan.Fan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSignalFanTest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.TietzeExtension

/-!
# Fan testing: pushing tests, extracting and transforming densities

Implementation of `Fan.API`, for direct transfer as in PRS III.D
(in particular the reading formula). Two main jobs:

* superposition: pass from individual fan densities to the reading of
  the waveform, pointwise in the receiving label, without an atom at zero
  delay;
* covariance: fit the physical density in a zoom chart, allowing a later
  ramp-in there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Fan

set_option autoImplicit false

noncomputable section

section
namespace FanCalc
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg Stab.Port Stab.Port.Control MeasureTheory _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Shard (Test)

sb_fix_matrix

/-! ## Scalar approximation to identity -/

section Delta

variable {n : ℕ} {S T : Set (V n)} {x : V n} {K ψ : V n → ℝ}

lemma integrable_mul (h : Test S ψ) (hc : ContinuousOn K S) :
    Integrable (fun y => K y * ψ y) := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (((hc.mono h.supp).mul h.cd.continuous.continuousOn).integrableOn_compact h.compact)
  intro y hy
  apply subset_tsupport
  exact right_ne_zero_of_mul hy

lemma abs_mean_le (h : Test S ψ) (hn : ∀ y, 0 ≤ ψ y) (hi : (∫ y, ψ y) = 1)
    {C : ℝ} (hb : ∀ y ∈ S, |K y| ≤ C) : |∫ y, K y * ψ y| ≤ C := by
  have ii := h.cd.continuous.integrable_of_hasCompactSupport (μ := volume) h.compact
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ii.const_mul C) (ae_of_all _ ?_)).trans ?_
  · intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn y)]
    by_cases hy : ψ y = 0
    · rw [hy, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hb y (h.supp (subset_tsupport ψ hy))) (hn y)
  · rw [integral_const_mul, hi, mul_one]

structure Delta (x : V n) (S : Set (V n)) (a : ℕ → V n → ℝ) : Prop where
  test i : Test S (a i)
  nn i y : 0 ≤ a i y
  one i : (∫ y, a i y) = 1
  small {U} : U ∈ 𝓝 x → ∀ᶠ i in atTop, Test U (a i)

lemma exists_delta (h : S ∈ 𝓝 x) : ∃ a, Delta x S a := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto' hr
  let b (i : ℕ) : ContDiffBump x :=
    ⟨u i / 2, u i, half_pos (hu i).1, half_lt_self (hu i).1⟩
  have test i : Test (Metric.closedBall x (u i)) ((b i).normed volume) :=
    ⟨(b i).contDiff_normed, (b i).hasCompactSupport_normed, (b i).tsupport_normed_eq.subset⟩
  refine ⟨_, fun i => ?_, fun i => (b i).nonneg_normed, fun i => (b i).integral_normed, ?_⟩
  · exact (test i).mono ((Metric.closedBall_subset_closedBall (hu i).2.le).trans hs)
  · intro U hU
    obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    filter_upwards [ht.eventually (gt_mem_nhds hs)] with i hi
    exact (test i).mono ((Metric.closedBall_subset_closedBall hi.le).trans hsub)

lemma Delta.lim {a : ℕ → V n → ℝ} (ha : Delta x S a)
    (hT : T ∈ 𝓝 x) (hc : ContinuousOn K T) :
    Tendsto (fun i => ∫ y, K y * a i y) atTop (𝓝 (K x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hU : {y | |K y - K x| ≤ ε / 2} ∈ 𝓝 x :=
    (hc.continuousAt hT) (Metric.closedBall_mem_nhds _ (half_pos hε))
  filter_upwards [ha.small hT, ha.small hU] with i ht hu
  have e := abs_mean_le (K := fun y => K y - K x) hu (ha.nn i) (ha.one i)
    (C := ε / 2) (fun _ h => h)
  simp_rw [sub_mul] at e
  rw [integral_sub (integrable_mul ht hc) (integrable_mul ht continuousOn_const),
    integral_const_mul, ha.one, mul_one] at e
  rw [Real.dist_eq]
  exact e.trans_lt (half_lt_self hε)

end Delta

/-! ## Duality against continuous tests -/

section Dual

variable {f g : V 4 → Ten ℝ} {K : Set (V 4)}

lemma eq_off (hf : Continuous f) (hg : Continuous g) (hK : IsClosed K)
    (he : ∀ b : V 4 → Ten ℝ, Continuous b → EqOn b 0 K →
      (∫ x, f x ⬝ᵥ b x) = ∫ x, g x ⬝ᵥ b x) :
    EqOn f g Kᶜ := by
  intro x hx
  obtain ⟨a, ha⟩ := exists_delta (hK.isOpen_compl.mem_nhds hx)
  funext i
  have lim {p : V 4 → Ten ℝ} (hp : Continuous p) :=
    ha.lim univ_mem ((continuous_apply i).comp hp).continuousOn
  refine tendsto_nhds_unique ((lim hf).congr (fun j => ?_)) (lim hg)
  have et := he _ ((continuous_single i).comp (ha.test j).cd.continuous)
    (fun y hy => by
      have : a j y = 0 := of_not_not fun h => (ha.test j).supp (subset_tsupport _ h) hy
      simp only [Function.comp_apply, this, Pi.single_zero, Pi.zero_apply])
  simpa only [Function.comp_apply, dotProduct_single] using et

theorem supp (hf : Continuous f) (hK : IsClosed K)
    (he : ∀ b : V 4 → Ten ℝ, Continuous b → EqOn b 0 K → (∫ x, f x ⬝ᵥ b x) = 0) :
    tsupport f ⊆ K := by
  have e : EqOn f 0 Kᶜ := eq_off hf continuous_const hK fun b c h => by
    simp only [he b c h, Pi.zero_apply, zero_dotProduct, integral_zero]
  exact closure_minimal (fun _ hx => of_not_not fun h => hx (e h)) hK

theorem unique (hf : Continuous f) (hg : Continuous g)
    (he : ∀ b : V 4 → Ten ℝ, Continuous b →
      (∫ x, f x ⬝ᵥ b x) = ∫ x, g x ⬝ᵥ b x) :
    f = g :=
  funext fun _ => eq_off hf hg isClosed_empty (fun b c _ => he b c) (notMem_empty _)

lemma tendsto_pair {α : Type} {a b : α → Ten ℝ} {v w : Ten ℝ} {l : Filter α}
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 w)) :
    Tendsto (fun y => a y ⬝ᵥ b y) l (𝓝 (v ⬝ᵥ w)) :=
  tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp ha i).mul (tendsto_pi_nhds.mp hb i))

lemma integrable_pair (hf : Test K f) (hg : ContinuousOn g K) :
    Integrable (fun y => f y ⬝ᵥ g y) := by
  have hc : ContinuousOn (fun y => f y ⬝ᵥ g y) K := fun y hy =>
    tendsto_pair (hf.cd.continuous.continuousOn y hy) (hg y hy)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    ((hc.mono hf.supp).integrableOn_compact hf.compact)
  intro y hy
  apply subset_tsupport
  exact fun h => hy (by simp only [h, zero_dotProduct])

end Dual

/-! ## Pushing compact tests through local diffeomorphisms -/

def Transfers (X : V 4 → V 4) (a f : V 4 → Ten ℝ) : Prop :=
  ∀ b : V 4 → Ten ℝ, Continuous b →
    (∫ x, f x ⬝ᵥ b x) = ∫ y, a y ⬝ᵥ b (X y)

section Transfers

variable {S : Set (V 4)} {X : V 4 → V 4} {a c f g : V 4 → Ten ℝ}

lemma transfers_zero : Transfers X 0 0 := by
  intro b _
  simp only [Pi.zero_apply, zero_dotProduct]

lemma transfers_add (hX : ContinuousOn X S)
    (ha : Test S a) (hc : Test S c) (hf : Test univ f) (hg : Test univ g)
    (h : Transfers X a f) (k : Transfers X c g) :
    Transfers X (a + c) (f + g) := by
  intro b hb
  simp only [Pi.add_apply, add_dotProduct]
  rw [integral_add (integrable_pair hf hb.continuousOn) (integrable_pair hg hb.continuousOn),
    h b hb, k b hb]
  exact (integral_add (integrable_pair ha (hb.comp_continuousOn hX))
    (integrable_pair hc (hb.comp_continuousOn hX))).symm

lemma transfers_support (hS : IsCompact S) (hX : ContinuousOn X S)
    (ha : Test S a) (hf : Test univ f) (h : Transfers X a f) :
    tsupport f ⊆ X '' S := by
  refine supp hf.cd.continuous (hS.image_of_continuousOn hX).isClosed fun b hb he => ?_
  have : ∀ y, a y ⬝ᵥ b (X y) = 0 := by
    intro y
    by_cases hy : a y = 0
    · rw [hy, zero_dotProduct]
    · rw [he (mem_image_of_mem _ (ha.supp (subset_tsupport a hy))),
        Pi.zero_apply, dotProduct_zero]
  rw [h b hb]
  simp only [this, integral_zero]

lemma det_fderiv (n : ℕ) (X : V n → V n) (y : V n) :
    (fderiv ℝ X y).det = (jacmat X y).det :=
  (LinearMap.det_toMatrix' _).symm

lemma local_equiv {y : V 4} (hc : ContDiffAt ℝ ∞ X y) (hd : (jacmat X y).det ≠ 0) :
    ∃ A : V 4 ≃L[ℝ] V 4, HasFDerivAt X (A : V 4 →L[ℝ] V 4) y := by
  rw [← det_fderiv] at hd
  exact ⟨(fderiv ℝ X y).toContinuousLinearEquivOfDetNeZero hd,
    (hc.differentiableAt (by decide)).hasFDerivAt⟩

lemma test_of_compact (hS : IsCompact S) (hs : ∀ x ∉ S, f x = 0)
    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) : Test S f := by
  have ht : Function.support f ⊆ S := fun _ hx => of_not_not fun h => hx (hs _ h)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    .of_support_subset_isCompact hS ht, closure_minimal ht hS.isClosed⟩
  by_cases hx : x ∈ S
  · exact hc x hx
  refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] using hs

lemma transfers_patch (e : OpenPartialHomeomorph (V 4) (V 4)) (ha : Test e.source a)
    (hc : ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ e y)
    (hd : ∀ y ∈ tsupport a, (jacmat e y).det ≠ 0) :
    ∃ f, Test univ f ∧ Transfers e a f := by
  let u y := |(jacmat e y).det|⁻¹ • a y
  let f := e.target.indicator (u ∘ e.symm)
  have hs x (hx : x ∉ e '' tsupport a) : f x = 0 := by
    by_cases hx' : x ∈ e.target
    · have : a (e.symm x) = 0 := of_not_not fun h =>
        hx ⟨_, subset_tsupport a h, e.right_inv hx'⟩
      simp only [f, indicator_of_mem hx', Function.comp_apply, u, this, smul_zero]
    · exact indicator_of_notMem hx' _
  have cp := ha.compact.image_of_continuousOn (e.continuousOn.mono ha.supp)
  refine ⟨f, (test_of_compact cp hs ?_).univ, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hm := e.map_source (ha.supp hy)
    have hu : ContDiffAt ℝ ∞ u y :=
      ((((hc y hy).jacmat (by decide)).matrix_det.abs (hd y hy)).inv
        (abs_ne_zero.mpr (hd y hy))).smul ha.cd.contDiffAt
    obtain ⟨A, hA⟩ := local_equiv (hc y hy) (hd y hy)
    have hi := e.contDiffAt_symm hm (f₀' := A) (n := ∞)
    rw [e.left_inv (ha.supp hy)] at hi
    rw [← e.left_inv (ha.supp hy)] at hu
    refine (hu.comp _ (hi hA (hc y hy))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hm] with z hz using indicator_of_mem hz _
  · intro b _
    have me := ha.compact.measurableSet
    have cv := integral_image_eq_integral_abs_det_fderiv_smul volume me
      (fun y hy => ((hc y hy).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono ha.supp) (fun x => f x ⬝ᵥ b x)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hs x hx, zero_dotProduct])] at cv
    rw [cv]
    refine (setIntegral_congr_fun me (g := fun y => a y ⬝ᵥ b (e y)) ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_))
    · intro y hy
      simp only [f, det_fderiv, indicator_of_mem (e.map_source (ha.supp hy)),
        Function.comp_apply, e.left_inv (ha.supp hy), u, smul_dotProduct,
        smul_inv_smul₀ (abs_ne_zero.mpr (hd y hy))]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_dotProduct]

/-- Any smooth compact test can be pushed if the map is locally diffeomorphic
at every point of its support. Injectivity not needed. -/
lemma transfers_exists (ha : Test S a)
    (hc : ∀ y ∈ S, ContDiffAt ℝ ∞ X y) (hd : ∀ y ∈ S, (jacmat X y).det ≠ 0) :
    ∃ f, Test univ f ∧ Transfers X a f := by
  refine ha.induction (fun a => ∃ f, Test univ f ∧ Transfers X a f)
    ⟨0, Test.zero, transfers_zero⟩ ?_ ?_
  · rintro a c ha hc' ⟨f, hf, h⟩ ⟨g, hg, k⟩
    exact ⟨_, hf.add hg, transfers_add
      (fun y hy => (hc y hy).continuousAt.continuousWithinAt) ha hc' hf hg h k⟩
  · intro y hy
    obtain ⟨A, hA⟩ := local_equiv (hc y hy) (hd y hy)
    let e := (hc y hy).toOpenPartialHomeomorph X hA (by decide)
    exact ⟨_, e.open_source.mem_nhds
        ((hc y hy).mem_toOpenPartialHomeomorph_source hA (by decide)),
      fun a ha => transfers_patch e (ha.mono inter_subset_right)
        (fun z hz => hc z (ha.supp hz).1) (fun z hz => hd z (ha.supp hz).1)⟩

end Transfers

/-! ## The truncated fan strip -/

section Density

def strip (F : Fan) (δ : ℝ) (L : Set (V 3)) : Set (V 4) :=
  {y | sp y ∈ L ∧ y 0 ∈ Icc F.lo (F.stop (sp y) - δ)}

variable {F : Fan} {δ : ℝ} {L K : Set (V 3)} {D : Set (V 4)} {l : V 3}
  {ψ φ : V 3 → ℝ} {f g : V 4 → Ten ℝ} {y : V 4}

lemma strip_mono (h : K ⊆ L) : strip F δ K ⊆ strip F δ L :=
  fun _ hy => ⟨h hy.1, hy.2⟩

lemma before (hδ : 0 < δ) (hy : y ∈ strip F δ L) : y 0 < F.stop (sp y) :=
  hy.2.2.trans_lt (sub_lt_self _ hδ)

lemma cover_strip (hδ : 0 < δ) (hy : y ∈ strip F δ L) : F.cover y :=
  ⟨hy.2.1, (before hδ hy).le⟩

lemma compact_strip (h : F.Good L) (hK : IsCompact K) (hs : K ⊆ L) :
    IsCompact (strip F δ K) := by
  have hc : ContinuousOn (fun l => F.stop l - δ) K :=
    fun l hl => ((h.cd_stop l (hs hl)).continuousAt.sub continuousAt_const).continuousWithinAt
  obtain ⟨b, hb⟩ := hK.bddAbove_image hc
  have cp := ((isCompact_Icc (a := F.lo) (b := b)).prod hK).image (txCLE 3).continuous
  refine cp.of_isClosed_subset ?_
    (fun y hy => ⟨(y 0, sp y),
      ⟨⟨hy.2.1, hy.2.2.trans (hb (mem_image_of_mem _ hy.1))⟩, hy.1⟩, tx_sp y⟩)
  simp only [strip, mem_Icc, ← and_assoc]
  exact IsClosed.isClosed_le
    ((hK.isClosed.preimage continuous_sp).inter
      (isClosed_le continuous_const (continuous_apply 0)))
    (continuous_apply 0).continuousOn
    (hc.comp continuous_sp.continuousOn (fun _ hy => hy.1))

lemma ramp_cd : ContDiff ℝ ∞ F.ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma ramp_zero (h : F.lo < F.hi) {t : ℝ} (ht : t ≤ F.lo) : F.ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

lemma ramp_one (h : F.lo < F.hi) {t : ℝ} (ht : F.hi ≤ t) : F.ramp t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right ht _))

def factor (F : Fan) (δ : ℝ) (y : V 4) :=
  Real.smoothTransition ((F.stop (sp y) - y 0) / δ - 1) * F.ramp (y 0)

lemma weight_eq : F.weight δ y = factor F δ y • F.amp y :=
  smul_smul ..

lemma strip_of_factor (h : F.lo < F.hi) (hδ : 0 < δ) (hl : sp y ∈ L)
    (hne : factor F δ y ≠ 0) : y ∈ strip F δ L := by
  refine ⟨hl, le_of_not_gt fun ht => hne ?_, le_of_not_gt fun ht => hne ?_⟩
  · rw [factor, ramp_zero h ht.le, mul_zero]
  · have : (F.stop (sp y) - y 0) / δ ≤ 1 :=
      (div_le_one hδ).mpr (sub_le_comm.mpr ht.le)
    rw [factor, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr this), zero_mul]

lemma strip_of_weight (h : F.lo < F.hi) (hδ : 0 < δ) (hl : sp y ∈ L)
    (hne : F.weight δ y ≠ 0) : y ∈ strip F δ L :=
  strip_of_factor h hδ hl (fun he => hne (by rw [weight_eq, he, zero_smul]))

lemma weight_cd (h : F.Good L) (hl : sp y ∈ L) (hy : F.cover y) :
    ContDiffAt ℝ ∞ (F.weight δ) y := by
  have t : ContDiffAt ℝ ∞ (fun y => y 0) y := (contDiff_apply ℝ ℝ _).contDiffAt
  have s := (h.cd_stop _ hl).comp y contDiff_sp.contDiffAt
  exact (Real.smoothTransition.contDiff.contDiffAt.comp y
      (((s.sub t).div_const δ).sub contDiffAt_const)).smul
    ((ramp_cd.contDiffAt.comp y t).smul (h.cd_amp y hl hy))

lemma continuous_strip (h : F.Good L) (hδ : 0 < δ) (hs : K ⊆ L) :
    ContinuousOn F.x (strip F δ K) :=
  fun _ hy =>
    (h.cd_x _ (hs hy.1) (cover_strip hδ hy)).continuousAt.continuousWithinAt

/-! ## The push of a label test -/

def load (F : Fan) (δ : ℝ) (ψ : V 3 → ℝ) (y : V 4) : Ten ℝ :=
  ψ (sp y) • F.weight δ y

lemma test_load (h : F.Good L) (hδ : 0 < δ) (hψ : Test L ψ) :
    Test (strip F δ (tsupport ψ)) (load F δ ψ) := by
  refine test_of_compact (compact_strip h hψ.compact hψ.supp) ?_ ?_
  · intro y hy
    unfold load
    by_cases he : ψ (sp y) = 0
    · rw [he, zero_smul]
    · have : F.weight δ y = 0 := of_not_not fun hne =>
        hy (strip_of_weight h.ramp_lt hδ (subset_tsupport ψ he) hne)
      rw [this, smul_zero]
  · intro y hy
    exact (hψ.cd.comp contDiff_sp).contDiffAt.smul
      (weight_cd h (hψ.supp hy.1) (cover_strip hδ hy))

lemma push_iff : F.Push δ ψ f ↔ Transfers F.x (load F δ ψ) f := by
  simp only [Push, Transfers, load, smul_dotProduct, smul_eq_mul]

lemma integrable_load (h : F.Good L) (hδ : 0 < δ) (hψ : Test L ψ)
    (hg : Continuous g) :
    Integrable (fun y => ψ (sp y) * (F.weight δ y ⬝ᵥ g (F.x y))) := by
  simpa only [load, smul_dotProduct, Function.comp_apply, smul_eq_mul] using
    integrable_pair (test_load h hδ hψ)
      (hg.comp_continuousOn (continuous_strip h hδ hψ.supp))

lemma push_unique (hf : Test univ f) (hg : Test univ g)
    (a : F.Push δ ψ f) (b : F.Push δ ψ g) : f = g :=
  unique hf.cd.continuous hg.cd.continuous fun c hc => (a c hc).trans (b c hc).symm

lemma push_exists (h : F.Good L) (hδ : 0 < δ) (hψ : Test L ψ) :
    ∃ f, Test univ f ∧ F.Push δ ψ f := by
  simp only [push_iff]
  exact transfers_exists ((test_load h hδ hψ).mono (strip_mono hψ.supp))
    (fun y hy => h.cd_x y hy.1 (cover_strip hδ hy))
    (fun y hy => h.det y hy.1 ⟨hy.2.1, before hδ hy⟩)

lemma push_support (h : F.Good L) (hδ : 0 < δ) (hψ : Test L ψ)
    (hf : Test univ f) (a : F.Push δ ψ f) :
    tsupport f ⊆ F.x '' (strip F δ (tsupport ψ)) :=
  transfers_support (compact_strip h hψ.compact hψ.supp)
    (continuous_strip h hδ hψ.supp) (test_load h hδ hψ) hf (push_iff.mp a)

lemma push_window (h : F.Good L) (hw : F.InWindow D L) (hδ : 0 < δ) (hψ : Test L ψ)
    (hf : Test univ f) (a : F.Push δ ψ f) : Test D f := by
  refine ⟨hf.cd, hf.compact, (push_support h hδ hψ hf a).trans ?_⟩
  exact image_subset_iff.mpr fun y hy => hw y (hψ.supp hy.1) (cover_strip hδ hy)

lemma push_zero : F.Push δ 0 0 := by
  intro b _
  simp only [Pi.zero_apply, zero_dotProduct, zero_mul]

lemma push_add (h : F.Good L) (hδ : 0 < δ)
    (hψ : Test L ψ) (hφ : Test L φ) (hf : Test univ f) (hg : Test univ g)
    (a : F.Push δ ψ f) (b : F.Push δ φ g) :
    F.Push δ (ψ + φ) (f + g) := by
  have e : load F δ (ψ + φ) = load F δ ψ + load F δ φ := funext fun _ => add_smul ..
  rw [push_iff, e]
  exact transfers_add (continuous_strip h hδ Subset.rfl)
    ((test_load h hδ hψ).mono (strip_mono hψ.supp))
    ((test_load h hδ hφ).mono (strip_mono hφ.supp))
    hf hg (push_iff.mp a) (push_iff.mp b)

/-! ## Fit and intrinsic value -/

variable {W : Tester} {v w C : ℝ}

def value (F : Fan) (W : Tester) (δ : ℝ) (l : V 3) : ℝ :=
  Classical.epsilon (F.Fit W δ l)

/-- A fitted value is recovered by testing against pushed label delta sequences. -/
lemma fit_lim (hv : F.Fit W δ l v) {p} (hp : Delta l L p) {f : ℕ → V 4 → Ten ℝ}
    (hf : ∀ i, Test univ (f i) ∧ F.Push δ (p i) (f i)) :
    Tendsto (fun i => W (f i)) atTop (𝓝 v) := by
  obtain ⟨U, hU, hl, k, rfl, hc, he⟩ := hv
  refine (hp.lim (hU.mem_nhds hl) hc).congr' ?_
  filter_upwards [hp.small (hU.mem_nhds hl)] with i hi
  exact (he hi (hf i).1 (hf i).2).symm

lemma value_eq (h : F.Good L) (hl : L ∈ 𝓝 l) (hδ : 0 < δ)
    (hv : F.Fit W δ l v) : value F W δ l = v := by
  have hw : F.Fit W δ l (value F W δ l) := Classical.epsilon_spec ⟨_, hv⟩
  obtain ⟨p, hp⟩ := exists_delta hl
  choose f hf using fun i => push_exists h hδ (hp.test i)
  exact tendsto_nhds_unique (fit_lim hw hp hf) (fit_lim hv hp hf)

lemma value_lim (h : F.Good L) (hl : L ∈ 𝓝 l) (hv : F.Probe W l v) :
    Tendsto (fun δ => value F W δ l) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨k, ht, he⟩ := hv
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, he] with δ hδ hv using (value_eq h hl hδ hv).symm

theorem probe_unique (h : F.Good L) (ho : IsOpen L) (hl : l ∈ L)
    (hv : F.Probe W l v) (hw : F.Probe W l w) : v = w :=
  tendsto_nhds_unique (value_lim h (ho.mem_nhds hl) hv) (value_lim h (ho.mem_nhds hl) hw)

lemma value_bound (h : F.Good L) (hl : L ∈ 𝓝 l) (hδ : 0 < δ)
    (hb : F.Bounded W l C) :
    F.Fit W δ l (value F W δ l) ∧ |value F W δ l| ≤ C := by
  obtain ⟨v, hv, hc⟩ := hb δ hδ
  rw [value_eq h hl hδ hv]
  exact ⟨hv, hc⟩

lemma lin_add (h : Linear W) (f g) : W (f + g) = W f + W g := by
  simpa only [one_smul, one_mul] using h 1 f g

lemma lin_zero (h : Linear W) : W 0 = 0 :=
  add_eq_left.mp ((lin_add h 0 0).symm.trans (by rw [add_zero]))

lemma lin_smul (h : Linear W) (a : ℝ) (f) : W (a • f) = a * W f := by
  simpa only [lin_zero h, add_zero] using h a f 0

/-- Where every point admits a fit, a linear response really has the
corresponding global density, by patching tests. -/
lemma global_fit (h : F.Good L) (ho : IsOpen L) (hδ : 0 < δ) (hW : Linear W)
    (hall : ∀ l ∈ L, ∃ v, F.Fit W δ l v) (hψ : Test L ψ) :
    ∀ f, Test univ f → F.Push δ ψ f → W f = ∫ l, value F W δ l * ψ l := by
  let k := value F W δ
  let P ψ := ∀ f, Test univ f → F.Push δ ψ f → W f = ∫ l, k l * ψ l
  have local_fit : ∀ l ∈ L, ContinuousAt k l ∧ ∃ U ∈ 𝓝 l, ∀ ψ, Test (L ∩ U) ψ → P ψ := by
    intro l hl
    obtain ⟨_, U, hU, hl', k', -, hc, he⟩ := hall l hl
    have eq : EqOn k k' (L ∩ U) := fun t ht =>
      value_eq h (ho.mem_nhds ht.1) hδ ⟨U, hU, ht.2, k', rfl, hc, he⟩
    refine ⟨((hc.mono inter_subset_right).congr eq).continuousAt
      (inter_mem (ho.mem_nhds hl) (hU.mem_nhds hl')), U, hU.mem_nhds hl', ?_⟩
    intro ψ hψ f hf a
    rw [he (hψ.mono inter_subset_right) hf a]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : ψ t = 0
    · simp only [ht, mul_zero]
    · simp only [eq (hψ.supp (subset_tsupport ψ ht))]
  have hc : ContinuousOn k L := fun t ht => (local_fit t ht).1.continuousWithinAt
  refine hψ.induction P ?_ ?_ (fun t ht => (local_fit t ht).2)
  · intro f hf a
    rw [push_unique hf Test.zero a push_zero, lin_zero hW]
    simp only [Pi.zero_apply, mul_zero, integral_zero]
  · intro ψ φ hψ hφ ihψ ihφ b hb ab
    obtain ⟨f, hf, af⟩ := push_exists h hδ hψ
    obtain ⟨g, hg, ag⟩ := push_exists h hδ hφ
    rw [push_unique hb (hf.add hg) ab (push_add h hδ hψ hφ hf hg af ag), lin_add hW,
      ihψ f hf af, ihφ g hg ag, ← integral_add (integrable_mul hψ hc) (integrable_mul hφ hc)]
    simp only [Pi.add_apply, mul_add]

lemma bound_mean (h : F.Good L) (ho : IsOpen L) (hδ : 0 < δ) (hW : Linear W)
    (hb : ∀ l ∈ L, F.Bounded W l C) (hψ : Test L ψ) (hn : ∀ t, 0 ≤ ψ t)
    (hi : (∫ t, ψ t) = 1) (hf : Test univ f) (a : F.Push δ ψ f) : |W f| ≤ C := by
  have hv t ht := value_bound h (ho.mem_nhds ht) hδ (hb t ht)
  rw [global_fit h ho hδ hW (fun t ht => ⟨_, (hv t ht).1⟩) hψ f hf a]
  exact abs_mean_le hψ hn hi fun t ht => (hv t ht).2

/-- If the tester sees only times from the stop onwards, fit the zero density
on a label neighborhood depending on the truncation. -/
theorem late (h : F.Good L) (ho : IsOpen L) (hw : F.InWindow D L) (hl : l ∈ L)
    (hz : ∀ f, Test (D ∩ {z | z 0 < F.stop l}) f → W f = 0) :
    F.Probe W l 0 ∧ F.Bounded W l 0 := by
  have fits δ (hδ : 0 < δ) : F.Fit W δ l 0 := by
    have hu : {t | F.stop t - δ < F.stop l} ∈ 𝓝 l :=
      ((h.cd_stop l hl).continuousAt.sub continuousAt_const)
        (gt_mem_nhds (sub_lt_self _ hδ))
    obtain ⟨U, hs, hU, hlU⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hl) hu)
    refine ⟨U, hU, hlU, fun _ => 0, rfl, continuousOn_const, ?_⟩
    intro ψ f hψ hf a
    simp only [zero_mul, integral_zero]
    have t := hψ.mono (hs.trans inter_subset_left)
    refine hz f ((push_window h hw hδ t hf a).inter ?_)
    intro z hz
    obtain ⟨y, hy, rfl⟩ := push_support h hδ t hf a hz
    exact (F.time_x y).trans_lt
      (hy.2.2.trans_lt (hs (hψ.supp hy.1)).2)
  refine ⟨⟨_, tendsto_const_nhds, ?_⟩, fun δ hδ => ⟨0, fits δ hδ, abs_zero.le⟩⟩
  filter_upwards [self_mem_nhdsWithin] using fits

end Density

/-! ## Superposition: abstract propagation of the testing identity -/

section Mix

variable {F : Fan} {W : Tester} {v C : ℝ} {L : Set (V 3)} {D : Set (V 4)} {l : V 3}
variable {Z k : Desk → ℝ}

def Mix (Z : Desk → ℝ) (v : ℝ) (k : Desk → ℝ) : Prop :=
  Integrable (fun m => Z m * k m) ∧ v = ∫ m, Z m * k m

lemma mix_lim (hZ : Integrable Z) {u : ℕ → ℝ} {p : ℕ → Desk → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (hmix : ∀ i, Mix Z (u i) (p i))
    (hp : ∀ m, Z m ≠ 0 →
      Tendsto (fun i => p i m) atTop (𝓝 (k m)) ∧ ∀ i, |p i m| ≤ C) :
    Mix Z v k := by
  have lim m : Tendsto (fun i => Z m * p i m) atTop (𝓝 (Z m * k m)) := by
    by_cases h : Z m = 0
    · simp only [h, zero_mul]; exact tendsto_const_nhds
    · exact tendsto_const_nhds.mul (hp m h).1
  have bd i m : ‖Z m * p i m‖ ≤ |Z m| * C := by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : Z m = 0
    · rw [h, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left ((hp m h).2 i) (abs_nonneg _)
  have me i := (hmix i).1.aestronglyMeasurable
  have ii := hZ.abs.mul_const C
  constructor
  · exact ii.mono' (aestronglyMeasurable_of_tendsto_ae _ me (ae_of_all _ lim))
      (ae_of_all _ fun m => le_of_tendsto' (lim m).norm (fun i => bd i m))
  · exact tendsto_nhds_unique (hu.congr fun i => (hmix i).2)
      (tendsto_integral_of_dominated_convergence _ me ii (fun i => ae_of_all _ (bd i))
        (ae_of_all _ lim))

/-- Transfer an integral identity on spacetime tests to readings at `l`.
Use uniform bounds on fitted values at positive truncations on a neighborhood
`L`; measurability of the weighted readings follows from testing and limits,
with no regularity assumption on fitted values in the mixture variable. -/
lemma mix_probe (h : F.Good L) (ho : IsOpen L) (hw : F.InWindow D L) (hl : l ∈ L)
    (hZ : Integrable Z) {V : Desk → Tester}
    (mix : ∀ f, Test D f → Mix Z (W f) (fun m => V m f))
    (hv : F.Probe W l v) (hk : ∀ m, Z m ≠ 0 →
      Linear (V m) ∧ F.Probe (V m) l (k m) ∧ ∀ t ∈ L, F.Bounded (V m) t C) :
    Mix Z v k := by
  have hn := ho.mem_nhds hl
  -- Pass to pointwise reading at fixed truncation, using label delta tests.
  have fixed {δ u} (hδ : 0 < δ) (hu : F.Fit W δ l u) :
      Mix Z u (fun m => value F (V m) δ l) := by
    obtain ⟨p, hp⟩ := exists_delta hn
    choose f hf using fun i => push_exists h hδ (hp.test i)
    refine mix_lim (C := C) hZ (fit_lim hu hp hf) (fun i => mix _
      (push_window h hw hδ (hp.test i) (hf i).1 (hf i).2)) ?_
    intro m hm
    obtain ⟨hlin, -, hb⟩ := hk m hm
    exact ⟨fit_lim (value_bound h hn hδ (hb l hl)).1 hp hf,
      fun i => bound_mean h ho hδ hlin hb (hp.test i) (hp.nn i) (hp.one i) (hf i).1 (hf i).2⟩
  -- Remove truncation after the delta limit.
  obtain ⟨u, ht, hu⟩ := hv
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨d, hd, hall⟩ := exists_seq_forall_of_frequently (he.and hu).frequently
  refine mix_lim (C := C) hZ (ht.comp hd) (fun i => fixed (hall i).1 (hall i).2) ?_
  intro m hm
  obtain ⟨-, hprobe, hb⟩ := hk m hm
  exact ⟨(value_lim h hn hprobe).comp hd,
    fun i => (value_bound h hn (hall i).1 (hb l hl)).2⟩

end Mix

/-! ## Reading a waveform continuous near the open ray -/

def reading (F : Fan) (u : V 4 → Ten ℝ) (δ : ℝ) (l : V 3) : ℝ :=
  ∫ t, F.weight δ (tx t l) ⬝ᵥ u (F.x (tx t l))

def wave (u : V 4 → Ten ℝ) : Tester :=
  fun f => ∫ x, u x ⬝ᵥ f x

section Reading

variable {F : Fan} {L K : Set (V 3)} {δ : ℝ} {l : V 3} {u : V 4 → Ten ℝ}

lemma reading_cont (h : F.Good L) (hδ : 0 < δ) (hK : IsCompact K) (hs : K ⊆ L)
    (hu : Continuous u) :
    ContinuousOn (reading F u δ) (interior K) := by
  have cp := compact_strip (δ := δ) h hK hs
  have cont : ContinuousOn (fun y => F.weight δ y ⬝ᵥ u (F.x y)) (sp ⁻¹' interior K) := by
    intro y hl
    apply ContinuousAt.continuousWithinAt
    by_cases hy : y ∈ strip F δ K
    · have cw := (weight_cd (δ := δ) h (hs hy.1) (cover_strip hδ hy)).continuousAt
      have cx := (h.cd_x _ (hs hy.1) (cover_strip hδ hy)).continuousAt
      exact tendsto_pair cw (hu.continuousAt.comp cx)
    · refine continuousAt_const (y := 0) |>.congr ?_
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hy,
        continuous_sp.continuousAt (mem_interior_iff_mem_nhds.mp hl)] with z hz hz'
      have : F.weight δ z = 0 :=
        of_not_not fun hne => hz (strip_of_weight h.ramp_lt hδ hz' hne)
      rw [this, zero_dotProduct]
  unfold reading
  refine continuousOn_integral_of_compact_support (cp.image (continuous_apply 0))
    (cont.comp (continuous_snd.tx continuous_fst).continuousOn ?_) ?_
  · intro p hp
    rw [mem_preimage, sp_tx]
    exact hp.1
  · intro p t hp ht
    have : F.weight δ (tx t p) = 0 :=
      of_not_not fun hne => ht ⟨_, strip_of_weight h.ramp_lt hδ
        (by rw [sp_tx]; exact interior_subset hp) hne, tx_zero t p⟩
    rw [this, zero_dotProduct]

lemma reading_extension (h : F.Good L) (ho : IsOpen L) (hl : l ∈ L) (hδ : 0 < δ)
    (hu : ∀ y ∈ strip F δ {l}, ∀ᶠ x in 𝓝 (F.x y), ContinuousAt u x) :
    ∃ K, IsCompact K ∧ l ∈ interior K ∧ K ⊆ L ∧
      ∃ b, Continuous b ∧ EqOn u b (F.x '' strip F δ K) := by
  -- Shrink the label neighborhood to avoid all bad points on truncated rays.
  obtain ⟨J, hJ, hlJ, hJL⟩ := exists_compact_subset ho hl
  let U := interior {y | ContinuousAt u (F.x y)}
  let B := sp '' (strip F δ J ∩ Uᶜ)
  have hc : IsClosed B :=
    (((compact_strip h hJ hJL).inter_right isOpen_interior.isClosed_compl).image
      continuous_sp).isClosed
  have hb : l ∉ B := by
    rintro ⟨y, ⟨hy, hn⟩, he⟩
    exact hn (mem_interior_iff_mem_nhds.mpr ((h.cd_x y (hJL hy.1)
      (cover_strip hδ hy)).continuousAt (hu y ⟨he, hy.2⟩)))
  obtain ⟨K, hK, hlK, hs⟩ :=
    exists_compact_subset (isOpen_interior.inter hc.isOpen_compl) ⟨hlJ, hb⟩
  have hKJ : K ⊆ J := fun _ ht => interior_subset (hs ht).1
  have hKL := hKJ.trans hJL
  refine ⟨K, hK, hlK, hKL, ?_⟩
  have hc := ((compact_strip h hK hKL).image_of_continuousOn
    (continuous_strip h hδ hKL)).isClosed
  have cont : ContinuousOn u (F.x '' strip F δ K) := by
    rintro _ ⟨y, hy, rfl⟩
    have : y ∈ U := of_not_not fun hn =>
      (hs hy.1).2 ⟨y, ⟨strip_mono hKJ hy, hn⟩, rfl⟩
    exact ContinuousAt.continuousWithinAt (interior_subset this)
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq hc ⟨_, cont.domRestrict⟩
  exact ⟨b, b.continuous, fun x hx => (ContinuousMap.congr_fun hb ⟨x, hx⟩).symm⟩

/-- For an actual waveform, fit the continuous density given by ordinary
truncated ray integration on a label neighborhood, using a continuous
extension. No wave regularity needed away from the truncated ray germ. -/
lemma reading_fit (h : F.Good L) (ho : IsOpen L) (hl : l ∈ L) (hδ : 0 < δ)
    (hu : ∀ y ∈ strip F δ {l}, ∀ᶠ x in 𝓝 (F.x y), ContinuousAt u x) :
    F.Fit (wave u) δ l (reading F u δ l) := by
  obtain ⟨K, hK, hlK, hs, b, hb, he⟩ := reading_extension h ho hl hδ hu
  refine ⟨interior K, isOpen_interior, hlK, reading F b δ, ?_, reading_cont h hδ hK hs hb, ?_⟩
  · unfold reading
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : F.weight δ (tx t l) = 0
    · simp only [ht, zero_dotProduct]
    · simp only [he (mem_image_of_mem _ (strip_of_weight h.ramp_lt hδ
        (by rw [sp_tx]; exact interior_subset hlK) ht))]
  · intro ψ f hψ hf a
    have t := hψ.mono (interior_subset.trans hs)
    have eq x : u x ⬝ᵥ f x = f x ⬝ᵥ b x := by
      rw [dotProduct_comm]
      by_cases hx : f x = 0
      · rw [hx, zero_dotProduct, zero_dotProduct]
      · rw [he (image_mono (strip_mono (hψ.supp.trans interior_subset))
          (push_support h hδ t hf a (subset_tsupport f hx)))]
    simp only [wave, eq]
    rw [a b hb, integral_tx_right (integrable_load h hδ t hb)]
    simp only [sp_tx, integral_const_mul, reading]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

/-- Removing the cutoff against an integrable reading on the open ray. -/
lemma cutoff_lim {a b : ℝ} (hab : a < b) {p : ℝ → ℝ} (hp : IntervalIntegrable p volume a b) :
    Tendsto (fun δ => ∫ t in Ioo a b, Real.smoothTransition ((b - t) / δ - 1) * p t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in a..b, p t)) := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hp
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · refine .of_forall fun δ => AEStronglyMeasurable.mul ?_ hi.aestronglyMeasurable
    exact (Real.smoothTransition.continuous.comp
      (((continuous_const.sub continuous_id).div_const δ).sub continuous_const)).aestronglyMeasurable
  · refine .of_forall fun δ => ae_of_all _ fun t => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (sub_pos.mpr ht.2)))] with δ (hδ : 0 < δ) hδ'
    have : 2 ≤ (b - t) / δ := (le_div_iff₀ hδ).mpr (by linarith only [hδ'])
    rw [Real.smoothTransition.one_of_one_le (by linarith only [this]), one_mul]

lemma probe_wave (h : F.Good L) (ho : IsOpen L) (hl : l ∈ L)
    {a : ℝ} (ha : a < F.lo)
    (hu : ∀ t ∈ Ioo a (F.stop l), ∀ᶠ x in 𝓝 (F.x (tx t l)), ContinuousAt u x)
    {p : ℝ → ℝ} (hp : IntervalIntegrable p volume a (F.stop l))
    (he : ∀ t ∈ Ioo a (F.stop l), F.base (tx t l) ⬝ᵥ u (F.x (tx t l)) = p t) :
    F.Probe (wave u) l (∫ t in a..F.stop l, p t) := by
  have hab := (ha.trans h.ramp_lt).trans (h.before_stop l hl)
  refine ⟨_, cutoff_lim hab hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have eq : reading F u δ l =
      ∫ t in Ioo a (F.stop l), Real.smoothTransition ((F.stop l - t) / δ - 1) * p t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm.trans
      (setIntegral_congr_fun measurableSet_Ioo ?_)
    · intro t ht
      have : F.weight δ (tx t l) = 0 := by
        refine of_not_not fun hne => ht ?_
        have hy := strip_of_weight h.ramp_lt hδ (mem_univ _) hne
        simpa only [tx_zero, sp_tx, mem_Ioo] using
          And.intro (ha.trans_le hy.2.1) (before hδ hy)
      rw [this, zero_dotProduct]
    · intro t ht
      simp only [weight, smul_dotProduct, smul_eq_mul, tx_zero, sp_tx, he t ht]
  rw [← eq]
  refine reading_fit h ho hl hδ fun y hy => ?_
  have : sp y = l := hy.1
  subst l
  simpa only [tx_sp] using hu (y 0) ⟨ha.trans_le hy.2.1, before hδ hy⟩

end Reading

/-! ## Superposition for packets -/

lemma ball_tx {l : Desk} {r : ℝ} :
    tx l.1 l.2 ∈ Metric.ball 0 r ↔ l ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, norm_tx, Prod.norm_def]

lemma mix_kernel {v : ℝ} {Z : Desk → ℝ} {K : Desk × Desk → ℝ} {reflex : Bool} {l : Desk}
    (hmix : Mix Z v (fun m => if reflex && decide (l.1 ≤ m.1) then 0 else K (l, m))) :
    v = ∫ s in (if reflex then Iio l.1 else univ), ∫ p, K (l, s, p) * Z (s, p) := by
  let I := if reflex then Iio l.1 else univ
  have hi : MeasurableSet I := by
    dsimp [I]
    split
    · exact measurableSet_Iio
    · exact MeasurableSet.univ
  refine hmix.2.trans ((integral_prod _ hmix.1).trans ?_)
  rw [← integral_indicator hi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have e : (reflex && decide (l.1 ≤ s)) = true ↔ s ∉ I := by
    cases reflex <;> simp [I]
  by_cases hs : s ∈ I
  · simp only [ite_eq_right (mt e.mp (not_not_intro hs)), indicator_of_mem hs]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)
  · simp only [ite_eq_left (e.mpr hs), mul_zero, integral_zero, indicator_of_notMem hs]

theorem sends {g P a b reflex χ r K F D W} {C : ℝ}
    (hk : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ Metric.closedBall 0 1)
    (h : Physical F g b χ r) (hw : InWindow F D (Metric.ball 0 r))
    (ha : Answers g P a r W D) (hwlin : ∀ m ∈ Metric.ball 0 r, Linear (W m))
    (hall : ∀ l : Desk, l ∈ Metric.ball 0 r → ∀ m ∈ Metric.ball 0 r,
      F.Bounded (W m) (tx l.1 l.2) C ∧
      F.Probe (W m) (tx l.1 l.2) (if reflex && decide (l.1 ≤ m.1) then 0 else K (l, m))) :
    Sends g P a b reflex χ r K := by
  refine ⟨hk, hs, ?_⟩
  intro Z u hu hZ l hl kick hkick hrad hstay hc hp
  obtain ⟨hlo, hcol⟩ := h.collar l kick hl hkick hrad hstay
  have hlt := ball_tx.mpr hl
  have stop : F.stop (tx l.1 l.2) = b.stamp g l.1 := by rw [h.stop, tx_zero]
  rw [← stop]
  refine mix_kernel (mix_probe (W := wave u) (V := W) (C := C)
    h.good Metric.isOpen_ball hw hlt
    (hu.cd.continuous.integrable_of_hasCompactSupport hu.compact) (ha hu hZ) ?_ ?_)
  · refine probe_wave h.good Metric.isOpen_ball hlt hlo ?_ ?_ ?_
    · rw [stop]
      intro t ht
      rw [h.x]
      exact hc t (Ioo_subset_Ico_self ht)
    · rw [stop]
      exact hp.continuousOn_mul h.continuous.continuousOn
    · intro t ht
      rw [h.x, base, tx_zero, h.amp, pick]
      rcases le_total F.hi t with ht' | ht'
      · rw [ramp_one h.good.ramp_lt ht', one_smul, smul_dotProduct, smul_eq_mul]
      · have : u (sky g b l t).1 = 0 :=
          of_not_not fun hn => (hcol t ⟨ht.1.le, ht'⟩).not_ge (hu.supp _ hn)
        rw [this, dotProduct_zero, dotProduct_zero, mul_zero]
  · intro m hm
    have hm' := hZ (subset_tsupport Z hm)
    refine ⟨hwlin m hm', (hall l hl m hm').2, fun t ht => ?_⟩
    rw [← tx_sp t]
    exact (hall (t 0, sp t) (ball_tx.mp (by simpa only [tx_sp])) m hm').1

/-! ## Three coordinate changes in the zoom -/

section Changes

variable {n : ℕ}

/-- Smooth homeomorphism scaling volume by a constant factor. -/
structure Change (G : V n → V n) (c : ℝ) : Prop where
  cd : ContDiff ℝ ∞ G
  homeo : ∃ e : V n ≃ₜ V n, (e : V n → V n) = G
  cv (p : V n → ℝ) : (∫ x, p x) = c * ∫ x, p (G x)

variable {G : V n → V n} {c : ℝ}

lemma change_diag (b d : V n) (hc : 0 < c) (hd : (∏ i, d i) = c)
    (he : ∀ x i, G x i = b i + d i * x i) : Change G c := by
  let A := matCL n n (Matrix.diagonal d)
  have det : A.det = c := by
    have e : ((matCL n n).symm A).det = A.det := LinearMap.det_toMatrix' A.toLinearMap
    rw [← e]
    dsimp only [A]
    rw [ContinuousLinearEquiv.symm_apply_apply, Matrix.det_diagonal, hd]
  have eq : G = fun x => b + A x := by
    funext x i
    rw [he, ← Matrix.mulVec_diagonal]
    rfl
  let e := (A.toContinuousLinearEquivOfDetNeZero
      (det.symm ▸ hc.ne')).toHomeomorph.trans (Homeomorph.addLeft b)
  rw [eq]
  refine ⟨contDiff_const.add A.contDiff, ⟨e, rfl⟩, fun p => ?_⟩
  have he' x : HasFDerivAt (e : V n → V n) A x := A.hasFDerivAt.const_add b
  have cv := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (he' x).hasFDerivWithinAt) e.injective.injOn p
  rw [image_univ, e.surjective.range_eq, setIntegral_univ, setIntegral_univ,
    integral_smul, det, abs_of_pos hc] at cv
  exact cv

lemma Change.inj (h : Change G c) : Function.Injective G := by
  obtain ⟨e, rfl⟩ := h.homeo
  exact e.injective

lemma Change.surj (h : Change G c) : Function.Surjective G := by
  obtain ⟨e, rfl⟩ := h.homeo
  exact e.surjective

lemma Change.pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} {S : Set (V n)} (h : Change G c) (hf : Test S f) :
    Test (G ⁻¹' S) (f ∘ G) := by
  obtain ⟨e, rfl⟩ := h.homeo
  exact ⟨hf.cd.comp h.cd, hf.compact.comp_homeomorph e,
    (tsupport_comp_subset_preimage _ e.continuous).trans (preimage_mono hf.supp)⟩

end Changes

def event (σ : ℝ) (x z : V 4) : V 4 := x + σ • z

def param (σ a : ℝ) (x y : V 4) : V 4 :=
  tx (x 0 + σ * y 0) (relabel σ a (sp y))

section Covariance

variable {F : Fan} {δ : ℝ} {L : Set (V 3)} {D : Set (V 4)} {l : V 3}
  {ψ : V 3 → ℝ} {f : V 4 → Ten ℝ} {y : V 4} {W : Tester} {v C : ℝ}
variable {F' : Fan} {W' : Tester} {σ a cost : ℝ} {x : V 4} {L' : Set (V 3)} {D' : Set (V 4)}

lemma change_event (h : 0 < σ) (x : V 4) : Change (event σ x) (σ ^ 4) :=
  change_diag x (fun _ => σ) (pow_pos h _) (by simp) (fun _ _ => rfl)

lemma change_label (h : 0 < σ) (a : ℝ) : Change (relabel σ a) σ := by
  refine change_diag (tx a 0) (tx σ (fun _ => 1)) h ?_ ?_
  · rw [Fin.prod_univ_succ]
    simp
  · intro l i
    cases i using Fin.cases <;> simp [relabel, sp]

lemma change_param (h : 0 < σ) (a : ℝ) (x : V 4) :
    Change (param σ a x) (σ ^ 2) := by
  refine change_diag (tx (x 0) (tx a 0)) (tx σ (tx σ (fun _ => 1))) (pow_pos h _) ?_ ?_
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [tx_zero, tx_succ, Finset.prod_const_one, mul_one, sq]
  · intro y i
    cases i using Fin.cases with
    | zero => simp [param]
    | succ i =>
      cases i using Fin.cases <;>
        simp only [param, relabel, tx_succ, tx_zero, Pi.zero_apply, one_mul, zero_add] <;> rfl

/-! ## Mask in time

Zoom comparison may begin later in time than the physical fan. Mask physical
tests with a time cutoff, without changing the testing functional; this
modifies the physical ramp precisely into the zoomed one.
-/

def mask (θ : ℝ → ℝ) (f : V 4 → Ten ℝ) : V 4 → Ten ℝ :=
  (fun z : V 4 => θ (z 0)) • f

variable {θ : ℝ → ℝ}

lemma mask_apply {z : V 4} : mask θ f z = θ (z 0) • f z := rfl

lemma mask_support :
    tsupport (mask θ f) ⊆ tsupport f ∩ (fun z : V 4 => z 0) ⁻¹' tsupport θ := by
  refine closure_minimal ?_ ((isClosed_tsupport f).inter
    ((isClosed_tsupport θ).preimage (continuous_apply 0)))
  intro z hz
  exact ⟨subset_tsupport f (fun e => hz (by rw [mask_apply, e, smul_zero])),
    subset_tsupport θ (fun e => hz (by rw [mask_apply, e, zero_smul]))⟩

lemma test_mask (h : ContDiff ℝ ∞ θ) (hf : Test D f) : Test D (mask θ f) :=
  hf.smul_left (h.comp (contDiff_apply ℝ ℝ _))

structure Lid (F : Fan) (W : Tester) (F' : Fan) (σ s : ℝ) (D : Set (V 4))
    (θ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ θ
  ramp (t) : θ (s + σ * t) * F.ramp (s + σ * t) = F'.ramp t
  lower (t) : F.lo ≤ t → t ∈ tsupport θ → s + σ * F'.lo ≤ t
  acts (f : V 4 → Ten ℝ) : Test D f → W (mask θ f) = W f

variable (h : Match F W F' W' σ a x D D' L L' cost)
include h

lemma lid : ∃ θ, Lid F W F' σ (x 0) D θ := by
  have hσ := h.positive
  rcases h.ramp with ⟨hl, hu⟩ | ⟨hh, hz⟩
  · refine ⟨fun _ => 1, contDiff_const, ?_, fun _ ht _ => hl ▸ ht, ?_⟩
    · intro t
      rw [one_mul, ramp, ramp, hl, hu, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
        ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hσ.ne']
    · exact fun f _ => congrArg W (funext fun z => one_smul ℝ (f z))
  · let θ t := F'.ramp ((t - x 0) / σ)
    have hc : ContDiff ℝ ∞ θ := ramp_cd.comp ((contDiff_id.sub contDiff_const).div_const _)
    refine ⟨θ, hc, ?_, ?_, ?_⟩
    · intro t
      dsimp only [θ]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne']
      rcases le_total t F'.lo with ht | ht
      · rw [ramp_zero h.lo_lt ht, zero_mul]
      · rw [ramp_one h.good.ramp_lt (hh.trans (by gcongr)), mul_one]
    · suffices tsupport θ ⊆ Ici (x 0 + σ * F'.lo) from fun _ _ ht => this ht
      refine closure_minimal (fun t ht => mem_Ici.mpr (le_of_not_gt fun hn => ht ?_)) isClosed_Ici
      exact ramp_zero h.lo_lt ((div_le_iff₀ hσ).mpr (by linarith only [hn]))
    · intro f hf
      have ts : tsupport (mask θ f - f) ⊆ {z | z 0 ≤ x 0 + σ * F'.hi} := by
        refine closure_minimal (fun z hne => mem_ofPred.mpr (le_of_not_gt fun hn => hne ?_))
          (isClosed_le (continuous_apply 0) continuous_const)
        change F'.ramp _ • f z - f z = 0
        rw [ramp_one h.lo_lt ((le_div_iff₀ hσ).mpr (by linarith only [hn])),
          one_smul, sub_self]
      have e := lin_add h.linear (mask θ f - f) f
      rwa [sub_add_cancel, hz _ (((test_mask hc hf).sub hf).inter ts), zero_add] at e

/-! ## Carrying along the fan -/

lemma factor_param (ht : Lid F W F' σ (x 0) D θ) (hl : sp y ∈ L') :
    θ (param σ a x y 0) * factor F δ (param σ a x y) = factor F' (δ / σ) y := by
  rw [factor, factor, param, tx_zero, sp_tx, mul_left_comm, ht.ramp, h.on_stop _ hl,
    add_sub_add_left_eq_sub, ← mul_sub, div_div_eq_mul_div, mul_comm σ]

lemma pair_param (ht : Lid F W F' σ (x 0) D θ) (hδ : 0 < δ)
    (hl : sp y ∈ L') (b : V 4 → Ten ℝ) :
    F.weight δ (param σ a x y) ⬝ᵥ mask θ b (F.x (param σ a x y)) =
      F'.weight (δ / σ) y ⬝ᵥ b (event σ x (F'.x y)) := by
  rw [mask_apply, dotProduct_smul, F.time_x, weight_eq, smul_dotProduct,
    smul_smul, factor_param h ht hl, weight_eq, smul_dotProduct]
  by_cases he : factor F' (δ / σ) y = 0
  · rw [he, zero_smul, zero_smul]
  · have hp := div_pos hδ h.positive
    obtain ⟨hx, ha⟩ := h.on_curve y hl
      (cover_strip hp (strip_of_factor h.lo_lt hp hl he))
    rw [param, hx, ha, event]

lemma pull_push (ht : Lid F W F' σ (x 0) D θ) (hδ : 0 < δ)
    (hs : relabel σ a ⁻¹' tsupport ψ ⊆ L') (hf : F.Push δ ψ f) :
    F'.Push (δ / σ) (ψ ∘ relabel σ a) (σ ^ 2 • (mask θ f ∘ event σ x)) := by
  intro b' hb'
  have B := change_event h.positive x
  obtain ⟨e, he⟩ := B.homeo
  let b := b' ∘ e.symm
  have eb z : b (event σ x z) = b' z := by rw [← he]; exact congrArg b' (e.symm_apply_apply z)
  have hb : Continuous (mask θ b) :=
    (ht.cd.continuous.comp (continuous_apply _)).smul (hb'.comp e.symm.continuous)
  have cv := (B.cv _).symm.trans ((hf _ hb).trans ((change_param h.positive a x).cv _))
  -- LHS carries spacetime Jacobian σ^4; RHS parameter Jacobian σ^2.
  refine mul_left_cancel₀ (pow_ne_zero 2 h.positive.ne') (Eq.trans ?_ (cv.trans ?_))
  · simp only [Pi.smul_apply, Function.comp_apply, mask_apply, dotProduct_smul,
      smul_dotProduct, eb, smul_eq_mul, integral_const_mul]
    rw [← mul_assoc, ← pow_add]
  · refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
    have esp : sp (param σ a x y) = relabel σ a (sp y) := sp_tx ..
    simp only [esp, Function.comp_apply]
    by_cases hy : ψ (relabel σ a (sp y)) = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [pair_param h ht hδ (hs (subset_tsupport ψ hy)), eb]

lemma pull_test (ht : Lid F W F' σ (x 0) D θ) (hδ : 0 < δ)
    (hs : relabel σ a ⁻¹' tsupport ψ ⊆ L') (hψ : Test L ψ)
    (hf : Test univ f) (hp : F.Push δ ψ f) :
    Test D' (mask θ f ∘ event σ x) := by
  have B := change_event h.positive x
  have t := B.pull (test_mask ht.cd hf)
  refine ⟨t.cd, t.compact, (tsupport_comp_subset_preimage _ B.cd.continuous).trans ?_⟩
  -- Locate a physical-ray parameter witnessing membership in the support strip.
  intro z hz
  have hm : event σ x z ∈ tsupport (mask θ f) := hz
  obtain ⟨u, hu, he⟩ := push_support h.good hδ hψ hf hp (mask_support hm).1
  have ht' : u 0 ∈ tsupport θ := by
    rw [← F.time_x u, he]
    exact (mask_support hm).2
  have lo := ht.lower _ hu.2.1 ht'
  have up := (cover_strip hδ hu).2
  -- This parameter is itself covered in zoom coordinates thanks to the mask.
  obtain ⟨y, rfl⟩ := (change_param h.positive a x).surj u
  have hl := hu.1
  rw [param, sp_tx] at hl
  have hmem : sp y ∈ L' := hs hl
  rw [param, tx_zero] at lo up
  rw [sp_tx, h.on_stop _ hmem] at up
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ h.positive] at lo up
  have hy : F'.cover y := ⟨lo, up⟩
  have : z = F'.x y := B.inj (he.symm.trans (h.on_curve y hmem hy).1)
  rw [this]
  exact h.window' y hmem hy

/-- Given a label test and its spacetime push, make the corresponding pair
of tests in the zoom. The physical response is `cost` times the zoom response,
up to label Jacobian `σ`. -/
lemma pull_response (hδ : 0 < δ) (hs : relabel σ a ⁻¹' tsupport ψ ⊆ L')
    (hψ : Test L ψ) (hf : Test univ f) (hp : F.Push δ ψ f) :
    ∃ g, Test univ g ∧ F'.Push (δ / σ) (ψ ∘ relabel σ a) g ∧
      W f = σ * (cost * W' g) := by
  obtain ⟨θ, ht⟩ := lid h
  have t := push_window h.good h.window hδ hψ hf hp
  have u := pull_test h ht hδ hs hψ hf hp
  refine ⟨_, ?_, pull_push h ht hδ hs hp, ?_⟩
  · exact (u.smul_left (contDiff_const (c := σ ^ 2))).univ
  rw [← ht.acts _ t, h.acts _ _ (test_mask ht.cd t) u (fun _ => rfl),
    lin_smul h.linear']
  ring

/-! ## Covariance of fitted values -/

theorem match_fit (hδ : 0 < δ) (hl : l ∈ L') (hv : F'.Fit W' (δ / σ) l v) :
    F.Fit W δ (relabel σ a l) (cost * v) := by
  obtain ⟨U, hU, hlU, k, rfl, hc, hk⟩ := hv
  have A := change_label h.positive a
  obtain ⟨e, he⟩ := A.homeo
  have left u : e.symm (relabel σ a u) = u := by rw [← he, e.symm_apply_apply]
  let T := L ∩ e.symm ⁻¹' (L' ∩ U)
  have mem : relabel σ a l ∈ T := by
    refine ⟨h.relabel_mem hl, ?_⟩
    rw [mem_preimage, left]
    exact ⟨hl, hlU⟩
  refine ⟨T, h.open_L.inter ((h.open_L'.inter hU).preimage e.symm.continuous), mem,
    fun u => cost * k (e.symm u), by simp only [left],
    continuousOn_const.mul (hc.comp e.symm.continuous.continuousOn (fun _ hu => hu.2.2)), ?_⟩
  intro ψ f hψ hf hp
  have pre : relabel σ a ⁻¹' T ⊆ L' ∩ U := by
    intro u hu
    have hu' := hu.2
    rwa [mem_preimage, left] at hu'
  obtain ⟨g, hg, hp', hw⟩ := pull_response h hδ
    ((preimage_mono hψ.supp).trans (pre.trans inter_subset_left)) (hψ.mono inter_subset_left) hf hp
  rw [A.cv, hw, hk ((A.pull hψ).mono (pre.trans inter_subset_right)) hg hp']
  simp only [left, mul_assoc, integral_const_mul, Function.comp_apply]

theorem match_probe (hl : l ∈ L') (hv : F'.Probe W' l v) :
    F.Probe W (relabel σ a l) (cost * v) := by
  obtain ⟨k, ht, he⟩ := hv
  have t : Tendsto (fun δ => δ / σ) (𝓝[>] 0) (𝓝[>] 0) := by
    have hs := (continuous_id.div_const σ).continuousAt (x := 0)
    rw [ContinuousAt, id_eq, zero_div] at hs
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hδ using div_pos hδ h.positive
  refine ⟨_, tendsto_const_nhds.mul (ht.comp t), ?_⟩
  filter_upwards [self_mem_nhdsWithin, t.eventually he] with δ hδ hv using match_fit h hδ hl hv

theorem match_bounded (hl : l ∈ L') (hc : 0 ≤ cost) (hb : F'.Bounded W' l C) :
    F.Bounded W (relabel σ a l) (cost * C) := by
  intro δ hδ
  obtain ⟨v, hv, he⟩ := hb _ (div_pos hδ h.positive)
  refine ⟨_, match_fit h hδ hl hv, ?_⟩
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left he hc

end Covariance

end FanCalc
end

public theorem buildAPI : API where
  supp := FanCalc.supp
  unique := FanCalc.unique
  probe_unique := FanCalc.probe_unique
  match_fit := FanCalc.match_fit
  match_probe := FanCalc.match_probe
  match_bounded := FanCalc.match_bounded
  late := FanCalc.late
  sends := FanCalc.sends

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Signal.Fan.buildAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Fan
