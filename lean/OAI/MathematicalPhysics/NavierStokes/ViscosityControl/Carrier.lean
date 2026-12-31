module

public import OAI.Analysis.Fourier.WeightedSobolev.Density
public import OAI.Analysis.Fourier.WeightedSobolev.Product
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ViscosityControl

open _root_.MeasureTheory Filter Set
open scoped FastNormed FastVector FastLp FastSob Real

/-!
## Generating velocity increments from diagonal stresses

A variant of the density argument in Paper V §4, Lemma on stress
representation. We use only three polarizations: each axial derivative
has dense range (the exceptional frequency plane is negligible). We
also use band-limited amplitudes. This lets us handle shells very simply
in the wave estimates; compact physical support will be imposed *after*
the waves have done their work.
-/

section

/-- Space of vector fields, not necessarily solenoidal. -/
abbrev Vel (k : ℕ) := Sobolev k R3

/-- Scalar amplitudes: one more derivative. -/
abbrev Amp (k : ℕ) := Sobolev (k + 1) ℝ

section Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}

export HartleySpace.Product (Band)

theorem band_mono {R S : ℝ} {f : HartleySpace w E} (h : Band R f) (hs : R ≤ S) : Band S f :=
  Eventually.mono h fun _ hξ hx => hξ (hs.trans_lt hx)

private theorem dense_of_cut {A : Set (HartleySpace w E)}
    (s : ℕ → Set R3)
    (hs : ∀ᵐ ξ ∂volume, ∀ᶠ n in atTop, ξ ∈ s n)
    (cut : ∀ (f : HartleySpace w E) n, ∃ u ∈ A,
      HartleySpace.HasHartleyTransform u ((s n).indicator f.hartleyTransform)) :
    Dense A := by
  intro f
  choose u hu e using cut f
  refine mem_closure_of_tendsto (f := u) (b := atTop) ?_ (Eventually.of_forall hu)
  refine HartleySpace.tendsto_of_hartleyTransform _ (fun ξ => ‖f.hartleyTransform ξ‖)
    (Eventually.of_forall fun n => (e n).ae)
    ?_ (Eventually.of_forall fun n => Eventually.of_forall fun ξ =>
      norm_indicator_le_norm_self ..) ?_
  · simpa only [HartleySpace.norm_weight] using f.hasHart.memLp.norm
  · refine hs.mono fun _ h => tendsto_const_nhds.congr' ?_
    exact h.mono fun _ hn => (indicator_of_mem hn _).symm

private theorem dense_band : Dense {f : HartleySpace w E | ∃ R, Band R f} := by
  refine dense_of_cut (fun n => {ξ | ‖ξ‖ ≤ n})
    (Eventually.of_forall fun ξ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖)) ?_
  intro f n
  let s := {ξ : R3 | ‖ξ‖ ≤ n}
  let φ := s.indicator f.hartleyTransform
  have e : HartleySpace.HasHartleyTransform (HartleySpace.ofHart w φ) φ := by
    have m : MeasurableSet s := measurableSet_le (by fun_prop) (by fun_prop)
    refine .ofHart ((f.hasHart.memLp.indicator m).ae_eq (Eventually.of_forall fun ξ => ?_))
    by_cases h : ξ ∈ s <;> simp [φ, h]
  exact ⟨_, ⟨n, HartleySpace.Product.Band.of_hart e (.of_forall fun ξ hx => indicator_of_notMem
    (show ξ ∉ s from not_le_of_gt hx) _)⟩, e⟩

end Band

private theorem ae_coord (i : Fin 3) : ∀ᵐ ξ : R3 ∂volume, ξ i ≠ 0 := by
  let s : Submodule ℝ R3 := LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  rw [ae_iff]
  simp only [not_not]
  refine Measure.addHaar_submodule _ s fun h => ?_
  have : (unitVec i : R3) i = 0 := show unitVec i ∈ s from h.symm ▸ Submodule.mem_top
  simp at this

/-- Invert the derivative away from an exceptional frequency plane. -/
private theorem denseRange_pd (w : Weight) (i : Fin 3) :
    DenseRange (HartleySpace.partialDeriv w i : HartleySpace (w.up 1) ℝ →L[ℝ] HartleySpace w ℝ) := by
  let q := HartleySpace.Derivative.q i
  have cq : Continuous q := by unfold q HartleySpace.Derivative.q; fun_prop
  have hq : ∀ᵐ ξ ∂volume, q ξ ≠ 0 :=
    (ae_coord i).mono fun _ h => mul_ne_zero (neg_ne_zero.mpr (by positivity)) h
  let v := w.up 1
  let s (n : ℕ) := {ξ | v ξ ≤ n * w ξ * |q ξ|}
  apply dense_of_cut s
  · filter_upwards [hq] with ξ h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (v ξ / |q ξ| / w ξ))] with n hn
    exact (div_le_iff₀ (abs_pos.mpr h)).mp ((div_le_iff₀ (w.pos ξ)).mp hn)
  · intro f n
    let m := (s n).indicator (fun ξ => (q ξ)⁻¹)
    have g : HartleySpace.HasHartleyTransform (HartleySpace.scalar v m f)
      (fun ξ => m ξ • f.hartleyTransform ξ) := by
      have hs : MeasurableSet (s n) := measurableSet_le (by fun_prop) (by fun_prop)
      refine f.hasHart.scalar (cq.measurable.inv.indicator hs).aestronglyMeasurable
        (C := n) ?_
      filter_upwards [hq] with ξ h
      unfold m
      by_cases hx : ξ ∈ s n
      · rw [indicator_of_mem hx, abs_inv, ← div_eq_mul_inv]
        exact (div_le_iff₀ (abs_pos.mpr h)).mpr hx
      · rw [indicator_of_notMem hx, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (w.pos ξ).le
    refine ⟨_, ⟨_, rfl⟩, (g.reflect.partialDeriv le_rfl i).congr_ae ?_⟩
    filter_upwards [hq] with ξ h
    rw [neg_neg]
    change q ξ • m ξ • _ = _
    unfold m
    by_cases hx : ξ ∈ s n
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_inv_smul₀ h]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_smul, smul_zero]

/-- Axial polarization. -/
abbrev axis (i : Fin 3) : ℝ →L[ℝ] R3 := gradCoeff i

/-- Same axis, diagonal polarization of a stress matrix. -/
def diag (i : Fin 3) : ℝ →L[ℝ] Mat 3 3 :=
  (ContinuousLinearMap.id ℝ _).smulRight (outer (unitVec i) (unitVec i))

theorem diag_apply (i : Fin 3) (s : ℝ) :
    diag i s = s • outer (unitVec i) (unitVec i) := rfl

variable {k : ℕ}

/-- Multiply amplitudes (at the orders in use). -/
def times : Amp k →L[ℝ] Amp k →L[ℝ] Amp k :=
  HartleySpace.bilinear (ContinuousLinearMap.mul ℝ ℝ)

/-- Response in one polarization to a scalar stress. Normalization is
such that `stress i (times d d)` is the limiting velocity increment in
the wave lemma with amplitude d and convection coefficient 1. -/
def stress (i : Fin 3) : Amp k →L[ℝ] Vel k :=
  (-1 / 4 : ℝ) • HartleySpace.leray.comp
    ((HartleySpace.map (axis i)).comp (HartleySpace.partialDeriv (.polynomial k) i))

theorem stress_apply (i : Fin 3) (f : Amp k) :
    stress i f =
      (-1 / 4 : ℝ) • HartleySpace.leray (HartleySpace.map (axis i)
        (HartleySpace.partialDeriv (.polynomial k) i f)) := rfl

theorem amp_order (hk : 2 ≤ k) : 2 ≤ (Weight.polynomial (k + 1)).order := Nat.le_succ_of_le hk

theorem times_apply (hk : 2 ≤ k) (f g : Amp k) (x) :
    times f g x = f x * g x :=
  HartleySpace.bilinear_apply (amp_order hk) (ContinuousLinearMap.mul ℝ ℝ) f g x

theorem band_times (hk : 2 ≤ k) {R S : ℝ} {f g : Amp k} (hf : Band R f) (hg : Band S g) :
    Band (R + S) (times f g) :=
  HartleySpace.hart_bilinear_ball _ (amp_order hk) hf hg

/-- The diagonal matrix divergence is the partial derivative along i. -/
theorem matDiv_diag (i : Fin 3) (f : Amp k) :
    HartleySpace.matrixDivergence (.polynomial k) (HartleySpace.map (diag i) f) =
    HartleySpace.map (axis i) (HartleySpace.partialDeriv (.polynomial k) i f) := by
  have hv : (Weight.polynomial k).up 1 ≤ Weight.polynomial (k + 1) := le_rfl
  refine ((f.hasHart.map (diag i)).matrixDivergence hv).eq
    ((f.hasHart.partialDeriv hv i).map (axis i)) ?_
  intro ξ
  change (-(2 * π)) • diag i (f.hartleyTransform (-ξ)) (ofRealVec ℝ ξ) = _
  rw [diag_apply, smul_apply, outer_apply, dot_unitVec_left, gradCoeff_apply]
  change _ • _ • ξ i • _ = _
  rw [smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

/-- Trace stress is killed by pressure. -/
private theorem trace_stress (f : Amp k) : ∑ i, stress i f = 0 := by
  have hv : (Weight.polynomial k).up 1 ≤ Weight.polynomial (k + 1) := le_rfl
  have e : (∑ i, HartleySpace.map (axis i) (HartleySpace.partialDeriv (.polynomial k) i f)) =
    HartleySpace.grad (.polynomial k) f :=
    by rw [HartleySpace.grad, HartleySpace.pdSum, _root_.sum_apply]; rfl
  simp_rw [stress_apply]
  rw [← Finset.smul_sum, ← map_sum, e, HartleySpace.leray_grad hv, smul_zero]

/-- Three polarizations give a signed product. -/
theorem three_stress (hk : 2 ≤ k) (i : Fin 3) (a b : ℝ) (f g : Amp k) :
    let r := (2 : ℝ)⁻¹
    let p := a • (r • f) + b • (r • g)
    let m := a • (r • f) + b • ((-r) • g)
    stress i (times p p) +
      ∑ j ∈ Finset.univ.erase i, stress j (times m m) = (a * b) • stress i (times f g) := by
  intro r p m
  have e : (a * b) • times f g = times p p - times m m := by
    refine HartleySpace.ext fun x => ?_
    simp only [p, m, r, HartleySpace.sub_apply (amp_order hk),
      times_apply hk, HartleySpace.smul_apply (amp_order hk),
      HartleySpace.add_apply (amp_order hk), smul_eq_mul]
    ring
  rw [← map_smul, e, map_sub, sub_eq_add_neg, add_right_inj, eq_neg_iff_add_eq_zero,
    Finset.sum_erase_add _ _ (Finset.mem_univ i), trace_stress]

private theorem dense_products (hk : 2 ≤ k) :
    Dense {d | ∃ (f g : Amp k) (r : ℝ), Band r f ∧ Band r g ∧ d = times f g} := by
  intro d
  refine (HartleySpace.dense_compact _).induction ?_ isClosed_closure d
  rintro f ⟨-, hf⟩
  -- Any compactly supported f is a product; now approximate both factors.
  obtain ⟨r, hr, hr'⟩ := (IsCompact.isBounded hf).subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : R3) := ⟨r, r + 1, hr, by simp⟩
  obtain ⟨g, hg⟩ := HartleySpace.Test.exists_sob ⟨b.contDiff, b.hasCompactSupport⟩ (k + 1)
  have e : times f g = f := HartleySpace.ext fun x => by
    rw [times_apply hk, hg]
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    · rw [b.one_of_mem_closedBall (hr' (subset_tsupport _ hx)), mul_one]
  rw [← e]
  refine MapsTo.closure (f := fun p => times p.1 p.2) ?_ (by fun_prop)
    ((dense_band.prod dense_band) (f, g))
  rintro ⟨_, _⟩ ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨_, _, _, band_mono hs (le_max_left _ _), band_mono ht (le_max_right _ _), rfl⟩

/-- Responses to signed products of band-limited amplitudes generate
a dense subspace of solenoidal velocities. -/
theorem stress_density (hk : 2 ≤ k) (S : AddSubmonoid (Vel k)) (hS : IsClosed (S : Set (Vel k)))
    (h : ∀ i (f g : Amp k) (R : ℝ), Band R f → Band R g → stress i (times f g) ∈ S)
    (u : Vel k) : HartleySpace.leray u ∈ S := by
  have all (i) (a : Amp k) : stress i a ∈ S := by
    refine (dense_products hk).induction ?_ (hS.preimage (stress i).continuous) a
    rintro _ ⟨x, y, r, hx, hy, rfl⟩
    exact h i x y r hx hy
  have axis_mem (i : Fin 3) (f : Sobolev k ℝ) :
    HartleySpace.leray (HartleySpace.map (axis i) f) ∈ S := by
    -- Axial derivatives are dense; the constant in the stress normalization doesn't matter.
    refine (denseRange_pd _ i).induction_on f ?_ ?_
    · exact hS.preimage (HartleySpace.leray.continuous.comp (HartleySpace.map (axis i)).continuous)
    · intro d
      change Amp k at d
      have hm := all i ((-4 : ℝ) • d)
      rw [map_smul, stress_apply, smul_smul, show (-4 : ℝ) * (-1 / 4) = 1 by norm_num,
        one_smul] at hm
      exact hm
  let c (i : Fin 3) := HartleySpace.map (EuclideanSpace.proj i) u
  have e : ∑ i, HartleySpace.map (axis i) (c i) = u :=
    (HartleySpace.HasHartleyTransform.sum (fun i _ =>
      (u.hasHart.map (EuclideanSpace.proj i)).map (axis i))).eq u.hasHart
        (fun ξ => sum_unitVec (u.hartleyTransform ξ))
  rw [← e, map_sum]
  exact S.sum_mem fun i _ => axis_mem i _

end

/-!
## A weaker norm for the single-wave estimate

We need to allow a bounded amount of high-frequency velocity during
the main decay of a wave, after subtracting its leading oscillation.
For this we use both L¹ and L² of the Hartley transform. This is
convenient because

* the linear estimates are pointwise frequency estimates,
* we still have a multiplication estimate,
* it controls speed and L².

After the wave dies down we'll wait arbitrarily briefly and use
smoothing back into the strong norm.
-/

namespace Wave

variable {v w : Weight}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Both L¹ and L² of the Hartley transform (when order ≥ 2). -/
def W : Seminorm ℝ (HartleySpace w E) :=
  if hw : 2 ≤ w.order then
    Seminorm.of HartleySpace.hartL1 (HartleySpace.Product.L1_add hw) HartleySpace.Product.L1_smul ⊔
      (normSeminorm ℝ _).comp HartleySpace.hartleyTransform.toLinearMap
  else 0

theorem W_nonneg (f : HartleySpace w E) : 0 ≤ W f :=
  apply_nonneg _ _

theorem W_smul {a : ℝ} (ha : 0 ≤ a) (f : HartleySpace w E) : W (a • f) = a * W f := by
  rw [map_smul_eq_mul, Real.norm_of_nonneg ha]

theorem W_add (f g : HartleySpace w E) : W (f + g) ≤ W f + W g :=
  map_add_le_add ..

variable (hw : 2 ≤ w.order)
include hw

theorem W_eq (f : HartleySpace w E) : W f = max f.hartL1 ‖f.hartleyTransform‖ := by
  rw [W, dite_eq_left hw]; rfl

private theorem hartL1_le (f : HartleySpace w E) : f.hartL1 ≤ W f := by
  rw [W_eq hw]; exact le_max_left ..

private theorem hartleyTransform_le (f : HartleySpace w E) : ‖f.hartleyTransform‖ ≤ W f := by
  rw [W_eq hw]; exact le_max_right ..

theorem W_bound : ∃ C > 0, ∀ f : HartleySpace w E, W f ≤ C * ‖f‖ := by
  obtain ⟨C, h⟩ := HartleySpace.hartL1_bound
  refine ⟨max C 1, by positivity, fun f => ?_⟩
  rw [W_eq hw]
  exact max_le
    ((h hw f).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    ((HartleySpace.norm_hartleyTransform_le f).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right ..)))

theorem continuous_W : Continuous (W : HartleySpace w E → ℝ) := by
  obtain ⟨C, -, h⟩ := W_bound (E := E) hw
  apply Seminorm.continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply squeeze_zero W_nonneg h
  simpa using (tendsto_const_nhds (x := C)).mul (continuous_norm.tendsto (0 : HartleySpace w E))

theorem pointwise [FiniteDimensional ℝ E] (f : HartleySpace w E) (x) : ‖f x‖ ≤ 2 * W f :=
  (HartleySpace.norm_apply_le_L1 hw f x).trans
    (mul_le_mul_of_nonneg_left (hartL1_le hw f) (by norm_num))

/-- Frequency-space domination, allowing measure-preserving change of variable on
the right (e.g., frequency flip for derivatives). -/
theorem W_dom (hv : 2 ≤ v.order) {f : HartleySpace w E} {g : HartleySpace v F}
    {C : ℝ} (hC : 0 ≤ C) {φ : R3 → E} (hf : HartleySpace.HasHartleyTransform f φ)
    {T : R3 → R3} (mp : MeasurePreserving T)
    (h : ∀ᵐ ξ ∂volume, ‖φ ξ‖ ≤ C * ‖g.hartleyTransform (T ξ)‖) :
    W f ≤ C * W g := by
  rw [W_eq hw, W_eq hv, mul_max_of_nonneg _ _ hC]
  apply max_le_max
  · have e := integral_map mp.measurable.aemeasurable
      (f := fun ξ => ‖g.hartleyTransform ξ‖)
        (by rw [mp.map_eq]; exact (Lp.aestronglyMeasurable _).norm)
    rw [mp.map_eq] at e
    rw [HartleySpace.hartL1, HartleySpace.hartL1, e, ← integral_const_mul]
    refine integral_mono_ae (HartleySpace.integrable_hartleyTransform hw f).norm
      ((mp.integrable_comp_of_integrable
        (HartleySpace.integrable_hartleyTransform hv g).norm).const_mul C) ?_
    filter_upwards [hf.ae, h] with ξ he h
    rwa [he]
  · rw [← Lp.norm_compMeasurePreserving g.hartleyTransform mp]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf.ae, Lp.coeFn_compMeasurePreserving g.hartleyTransform mp, h] with ξ e e' h
    rwa [e, e']

theorem W_mono (hv : 2 ≤ v.order) {f : HartleySpace w E} {g : HartleySpace v F}
    {φ : R3 → E} (hf : HartleySpace.HasHartleyTransform f φ)
    (h : ∀ ξ, ‖φ ξ‖ ≤ ‖g.hartleyTransform ξ‖) :
    W f ≤ W g := by
  refine (W_dom hw hv zero_le_one hf (.id _) ?_).trans_eq (one_mul _)
  exact .of_forall fun ξ => (h ξ).trans_eq (one_mul _).symm

theorem W_modCos (a) (f : HartleySpace w ℝ) : W (HartleySpace.modCos a f) ≤ W f := by
  have h (b) : W (HartleySpace.Modulation.T b f) ≤ W f :=
    (W_dom hw hw zero_le_one (HartleySpace.Modulation.has_T b f)
      (measurePreserving_add_right volume b)
      (.of_forall fun _ => (one_mul _).ge)).trans_eq (one_mul _)
  rw [HartleySpace.Modulation.mod_eq, W_smul (by norm_num),
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2), two_mul]
  exact (W_add ..).trans (add_le_add (h _) (h _))

theorem W_leray (f : HartleySpace w R3) : W (HartleySpace.leray f) ≤ W f :=
  W_mono hw hw f.hasHart.leray (fun _ => HartleySpace.Leray.le_apply ..)

theorem W_stokes {t : ℝ} (ht : 0 < t) (f : HartleySpace w (Mat 3 3)) :
    W (HartleySpace.stokes t f) ≤ (√t)⁻¹ * W f :=
  W_dom hw hw (by positivity) (f.hasHart.stokes ht) HartleySpace.mpNeg
    (.of_forall fun _ => HartleySpace.Stokes.bound ht ..)

/-- A constant in the product estimate. The norm of `hartley` here
is just to allow for the use of operator norm on matrices. -/
def K : ℝ := (max 1 ‖hartley (E := Mat 3 3)‖) * 2

omit hw in
theorem K_pos : 0 < K := by unfold K; positivity

private theorem outer_L2 (f g : HartleySpace w R3) :
    ‖(HartleySpace.outer f g).toL2‖ ≤ 2 * W f * W g := by
  have h : ‖g.toL2‖ ≤ W g := (HartleySpace.norm_toL2 g).trans_le (hartleyTransform_le hw g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (W_nonneg _)))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [HartleySpace.toL2_ae (HartleySpace.outer f g), HartleySpace.toL2_ae g] with x e e'
  rw [e, e', HartleySpace.outer_apply hw]
  exact (norm_outer_le ..).trans
    (mul_le_mul_of_nonneg_right (pointwise hw f x) (norm_nonneg _))

/-- Wiener-plus-energy norm product estimate. -/
theorem W_outer (f g : HartleySpace w R3) :
    W (HartleySpace.outer f g) ≤ K * W f * W g := by
  rw [W_eq hw, K]
  apply max_le
  · rw [mul_comm (max _ _) 2, HartleySpace.outer_eq ℝ]
    have hf := HartleySpace.Product.L1_nn f
    have hg := HartleySpace.Product.L1_nn g
    have hf' := W_nonneg f
    refine (HartleySpace.hartL1_bilinear hw _ f g).trans ?_
    gcongr
    · exact norm_outerCLM_le.trans (le_max_left ..)
    · exact hartL1_le hw f
    · exact hartL1_le hw g
  · rw [← HartleySpace.hartley_toL2, mul_assoc (max _ _) 2, mul_assoc (max _ _)]
    exact (hartley.le_opNorm _).trans (mul_le_mul
      (le_max_right ..) (outer_L2 hw f g) (norm_nonneg _) (by positivity))

open SobolevSolution

theorem x8_le (f : HartleySpace w R3) : maxL2L8Norm f ≤ 2 * W f := by
  apply maxL2L8Norm_bound hw
  · rw [HartleySpace.norm_toL2]
    exact (hartleyTransform_le hw f).trans (le_mul_of_one_le_left (W_nonneg f) (by norm_num))
  · rw [eLpNorm_exponent_top f.memLp.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall (pointwise hw f))

end Wave

/-! ## The pulse in time

Scalar profiles for a carrier with angular frequency of modulus R. -/

namespace Pulse

variable {R t a b : ℝ}

/-- Heat decay (a is squared angular frequency). -/
def decay (a t : ℝ) := Real.exp (-(t * a))

/-- Density with total integral one on the half-line (for positive rate). -/
def density (a t : ℝ) := a * decay a t

/-- Time profile of the velocity wave. -/
def amp (R t : ℝ) := R * decay (R ^ 2) t

/-- Normalized time profile of the self-stress. -/
def mass (R : ℝ) := density (2 * R ^ 2)

/-- More slowly decaying envelope, for estimates. -/
def tail (R : ℝ) := decay (R ^ 2 / 8)

theorem decay_double (a t) : decay (2 * a) t = decay a t * decay a t := by
  unfold decay
  rw [← Real.exp_add]
  ring_nf

theorem mass_eq (R s) : mass R s = 2 * amp R s ^ 2 := by
  rw [mass, density, amp, decay_double]
  ring

theorem decay_nonneg (a t) : 0 ≤ decay a t := Real.exp_nonneg _

theorem decay_le (ha : 0 ≤ a) (ht : 0 ≤ t) : decay a t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht ha))

theorem decay_anti (h : a ≤ b) (ht : 0 ≤ t) : decay b t ≤ decay a t := by
  unfold decay; gcongr

theorem tail_nonneg (R t) : 0 ≤ tail R t := decay_nonneg ..

theorem tail_le (R) (ht : 0 ≤ t) : tail R t ≤ 1 := decay_le (by positivity) ht

theorem decay_le_tail (R) (ht : 0 ≤ t) : decay (R ^ 2) t ≤ tail R t :=
  decay_anti (div_le_self (sq_nonneg _) (by norm_num)) ht

theorem amp_nonneg (hR : 0 ≤ R) (s) : 0 ≤ amp R s :=
  mul_nonneg hR (decay_nonneg ..)

theorem amp_cont (R) : Continuous (amp R) := by unfold amp decay; fun_prop

theorem moment (a t) : t * density a t ≤ 1 := by
  rw [density, ← mul_assoc]
  exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))

/-- Error freezing the heat symbol on an annulus, by MVT. -/
theorem freeze {k : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hk : R / 2 ≤ k) :
    |R * decay (k ^ 2) t - amp R t| ≤ 8 * tail R t * |k - R| := by
  refine (convex_Ici (R / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => R * decay (r ^ 2) t)
    (f' := fun r => -(R * (decay (r ^ 2) t * (t * (2 * r)))))
    ?_ ?_ (div_le_self hR (by norm_num)) hk
  · intro r _
    apply HasDerivAt.hasDerivWithinAt
    unfold decay
    simpa using! (((hasDerivAt_id' r).pow 2).const_mul t).neg.exp.const_mul R
  intro r hr
  change R / 2 ≤ r at hr
  have hr₀ := (div_nonneg hR (by norm_num)).trans hr
  have hd := decay_nonneg (r ^ 2) t
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * r) * (decay (r ^ 2) t * (t * (2 * r))) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' (by norm_num)).mp hr) (by positivity)
    _ = 8 * (t * density (r ^ 2 / 2) t) * decay (r ^ 2 / 2) t := by
      have e := decay_double (r ^ 2 / 2) t
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at e
      rw [density, e]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_of_le_one_right (by norm_num) (moment ..))
      (decay_anti (by linarith only [pow_le_pow_left₀ (by positivity) hr 2]) ht)
      (decay_nonneg ..) (by norm_num)

end Pulse

/-!
## The carrier and its self-stress

For a frequency `a` (cycles) and transverse polarization `i`, the
leading term during decay is

`model = R exp(-R²t) * cos(2π a·x) * d * e_i`,

where `R = 2π|a|` and d is the (band-limited) scalar amplitude.

Two key calculations:

* At linear level this is accurate, with O(1) error rapidly decaying
  (`linear_est`); we use Leray projection to make the initial wave
  exactly solenoidal.
* When inserted into the Picard integrand, we have an exact formula
  (`self_stress`). In addition to the expected low-frequency response,
  there is a second harmonic; because of transversality this also has
  size O(1) (after time integration) and decays away with the wave
  (`fast_est`).

All these estimates are in the weaker norm `W`.
-/

namespace Wave

open Pulse
open scoped RealInnerProductSpace

/-- A transverse carrier, with frequency `a` (cycles) and polarization along `i`. -/
structure Mode where
  i : Fin 3
  a : R3
  perp : a i = 0

namespace Mode

variable (m : Mode) {k : ℕ}

/-- Magnitude of angular frequency. -/
def R : ℝ := 2 * π * ‖m.a‖

theorem R_nonneg : 0 ≤ m.R := by unfold R; positivity

def double : Mode :=
  ⟨m.i, m.a + m.a, by simp [m.perp]⟩

/-- Leading spatial profile, without frequency prefactor. -/
def profile : Amp k →L[ℝ] Vel k :=
  (HartleySpace.toWeight (.polynomial k)).comp
    ((HartleySpace.map (axis m.i)).comp (HartleySpace.modCos m.a))

/-- The initial wave. -/
def seed : Amp k →L[ℝ] Vel k :=
  m.R • HartleySpace.leray.comp m.profile

/-- Velocity to leading order during decay. -/
def model (d : Amp k) (t : ℝ) : Vel k :=
  amp m.R t • m.profile d

/-- Second harmonic arising from the self-stress. -/
def fast (d : Amp k) : Vel k :=
  stress m.i (HartleySpace.modCos m.double.a (times d d))

theorem continuous_model (d : Amp k) : Continuous (m.model d) :=
  (amp_cont _).smul continuous_const

theorem seed_eq (d : Amp k) :
    m.seed d = m.R • HartleySpace.leray (m.profile d) := rfl

private theorem weights : Weight.polynomial k ≤ Weight.polynomial (k + 1) :=
  Weight.polynomial_mono k.le_succ

private theorem weights' : (Weight.polynomial k).up 1 ≤ Weight.polynomial (k + 1) := le_rfl

private theorem norm_axis (i : Fin 3) (s : ℝ) : ‖axis i s‖ = ‖s‖ := by
  rw [gradCoeff_apply, norm_smul, norm_unitVec, mul_one]

variable {L : ℝ}

private theorem projection_error {ξ : R3}
    (hξ : 0 < ‖ξ‖) (hn : ‖m.a‖ ≤ 2 * ‖ξ‖) (hi : |ξ m.i| ≤ L) (s : ℝ) :
    m.R * ‖leraySymbol ℝ ξ (axis m.i s) - axis m.i s‖ ≤ 2 * (2 * π * L) * ‖s‖ := by
  let e := (unitVec m.i : R3)
  have hm : ‖leraySymbol ℝ ξ e - e‖ = |ξ m.i| / ‖ξ‖ := by
    rw [leraySymbol_apply, sub_sub_cancel_left, norm_neg]
    change ‖(‖ξ‖ ^ 2)⁻¹ • (dot ξ (unitVec m.i) • ξ)‖ = _
    rw [norm_smul, norm_smul, dot_unitVec_right, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    field_simp
  rw [gradCoeff_apply, map_smul, ← smul_sub, norm_smul, hm, mul_comm ‖s‖, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ hξ]
  calc
    _ ≤ (2 * π * (2 * ‖ξ‖)) * L := by unfold R; gcongr
    _ = _ := by ring

private theorem heatSymbol_eq (t) (ξ) :
    heatSymbol t ξ = decay ((2 * π * ‖ξ‖) ^ 2) t :=
  HartleySpace.Diffusion.symbol ..

private theorem linear_symbol (hL : 0 < L) (hm : 2 * L ≤ ‖m.a‖) {t : ℝ} (ht : 0 ≤ t)
    {ξ : R3} (hξ : |‖ξ‖ - ‖m.a‖| ≤ L) (hi : |ξ m.i| ≤ L) (s : ℝ) :
    ‖heatSymbol t ξ • m.R • leraySymbol ℝ ξ (axis m.i s) -
        amp m.R t • axis m.i s‖ ≤
      10 * (2 * π * L) * tail m.R t * ‖s‖ := by
  have hR := m.R_nonneg
  have hp : 0 ≤ 2 * π := by positivity
  have hn : ‖m.a‖ ≤ 2 * ‖ξ‖ := by linarith [(abs_le.mp hξ).1]
  have hk : m.R / 2 ≤ 2 * π * ‖ξ‖ := by
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hn hp
  have hk' : |2 * π * ‖ξ‖ - m.R| ≤ 2 * π * L := by
    rw [R, ← mul_sub, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hξ hp
  have htail := tail_nonneg m.R t
  let p := leraySymbol ℝ ξ (axis m.i s)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (amp m.R t • p) _).trans ?_
  rw [heatSymbol_eq, smul_smul, mul_comm _ m.R, ← sub_smul, ← smul_sub,
    norm_smul, norm_smul, Real.norm_of_nonneg (amp_nonneg hR t)]
  rw [amp, mul_assoc m.R, mul_left_comm m.R]
  calc
    _ ≤ (8 * tail m.R t * (2 * π * L)) * ‖s‖ +
        tail m.R t * (2 * (2 * π * L) * ‖s‖) :=
      add_le_add
        (mul_le_mul ((freeze ht hR hk).trans (mul_le_mul_of_nonneg_left hk' (by positivity)))
          ((HartleySpace.Leray.le_apply ..).trans_eq (norm_axis ..)) (norm_nonneg _) (by positivity))
        (mul_le_mul (decay_le_tail _ ht) (m.projection_error (by linarith) hn hi s)
          (mul_nonneg hR (norm_nonneg _)) htail)
    _ = _ := by ring

private theorem support {d : Amp k} (hd : Band L d) :
    ∀ᵐ ξ ∂volume, (HartleySpace.modCos m.a d).hartleyTransform ξ ≠ 0 →
      |‖ξ‖ - ‖m.a‖| ≤ L ∧ |ξ m.i| ≤ L := by
  filter_upwards [(d.hasHart.modCos m.a).ae,
    HartleySpace.aeShift m.a hd, HartleySpace.aeShift (-m.a) hd]
    with ξ e hp hn h
  have aux (ζ : R3) (hz : ‖ζ - m.a‖ ≤ L) : |‖ζ‖ - ‖m.a‖| ≤ L ∧ |ζ m.i| ≤ L := by
    refine ⟨(abs_norm_sub_norm_le ..).trans hz, ?_⟩
    simpa [m.perp] using (PiLp.norm_apply_le (ζ - m.a) m.i).trans hz
  rcases le_or_gt ‖ξ - m.a‖ L with hn' | hn'
  · exact aux _ hn'
  rcases le_or_gt ‖ξ + m.a‖ L with hp' | hp'
  · have : ‖-ξ - m.a‖ ≤ L := by rwa [show -ξ - m.a = -(ξ + m.a) by abel, norm_neg]
    simpa using aux _ this
  rw [e, sub_eq_add_neg, hn hn', hp hp', add_zero, smul_zero] at h
  exact (h rfl).elim

private theorem profile_hartleyTransform (d : Amp k) :
    HartleySpace.HasHartleyTransform (m.profile d)
      (fun ξ => axis m.i ((HartleySpace.modCos m.a d).hartleyTransform ξ)) :=
  ((HartleySpace.modCos m.a d).hasHart.map _).toWeight weights

private theorem seed_hartleyTransform (d : Amp k) :
    HartleySpace.HasHartleyTransform (m.seed d)
      (fun ξ => m.R • leraySymbol ℝ ξ (axis m.i ((HartleySpace.modCos m.a d).hartleyTransform ξ))) :=
  (m.profile_hartleyTransform d).leray.smul _

theorem seed_band {d : Amp k} (hd : Band L d) :
    ∀ᵐ ξ ∂volume, (m.seed d).hartleyTransform ξ ≠ 0 → |‖ξ‖ - ‖m.a‖| ≤ L := by
  filter_upwards [(m.seed_hartleyTransform d).ae, m.support hd] with ξ e h hn
  exact (h (fun hz => hn (by rw [e, hz, map_zero, map_zero, smul_zero]))).1

theorem leray_seed (d : Amp k) : HartleySpace.leray (m.seed d) = m.seed d := by
  rw [seed_eq, map_smul, HartleySpace.leray_leray]

variable (hk : 2 ≤ k)
include hk

private theorem profile_bound (d : Amp k) :
    W (m.profile d) ≤ W d := by
  refine le_trans ?_ (W_modCos (amp_order hk) m.a d)
  exact W_mono (polynomial_order hk) (amp_order hk)
    (m.profile_hartleyTransform d) fun _ => (norm_axis ..).le

theorem seed_pointwise (d : Amp k) (x) : ‖m.seed d x‖ ≤ 2 * (m.R * W d) := by
  refine (pointwise (polynomial_order hk) _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [seed_eq, W_smul m.R_nonneg]
  exact mul_le_mul_of_nonneg_left ((W_leray (polynomial_order hk) _).trans (m.profile_bound hk d))
    m.R_nonneg

theorem model_bound (d : Amp k) (t) : W (m.model d t) ≤ amp m.R t * W d := by
  have h := amp_nonneg m.R_nonneg t
  rw [model, W_smul h]
  exact mul_le_mul_of_nonneg_left (m.profile_bound hk d) h

/-- The error in the linear approximation. -/
theorem linear_est (hL : 0 < L) (hm : 2 * L ≤ ‖m.a‖)
    {d : Amp k} (hd : Band L d) {t : ℝ} (ht : 0 ≤ t) :
    W (HartleySpace.heat t (m.seed d) - m.model d t) ≤
      10 * (2 * π * L) * tail m.R t * W d := by
  have h : 0 ≤ 10 * (2 * π * L) * tail m.R t :=
    mul_nonneg (by positivity) (tail_nonneg ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W_modCos (amp_order hk) m.a d) h)
  refine W_dom (polynomial_order hk) (amp_order hk) h
    (((m.seed_hartleyTransform d).heat ht).sub ((m.profile_hartleyTransform d).smul _)) (.id _) ?_
  filter_upwards [m.support hd] with ξ support
  by_cases hz : (HartleySpace.modCos m.a d).hartleyTransform ξ = 0
  · simp [hz]
  · exact m.linear_symbol hL hm ht (support hz).1 (support hz).2 _

/-- Heat kills the second harmonic. Crucially, because of
transversality even the prefactor here costs *no* power of the
carrier frequency. -/
theorem fast_est (hL : 0 < L) (hm : 2 * L ≤ ‖m.a‖)
    {d : Amp k} (hd : Band L d) {t : ℝ} (ht : 0 ≤ t) :
    W (HartleySpace.heat t (m.fast d)) ≤
      decay (m.R ^ 2) t * (2 * π * (L + L)) * W (times d d) := by
  let f := HartleySpace.modCos m.double.a (times d d)
  have h : 0 ≤ decay (m.R ^ 2) t * (2 * π * (L + L)) := mul_nonneg (decay_nonneg ..) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W_modCos (amp_order hk) m.double.a _) h)
  change W (HartleySpace.heat t (stress m.i f)) ≤ _ * W f
  rw [stress_apply]
  refine W_dom (polynomial_order hk) (amp_order hk) h
    ((((f.hasHart.partialDeriv weights' _).map _).leray.smul _).heat ht) HartleySpace.mpNeg ?_
  filter_upwards [HartleySpace.aeNeg (m.double.support (band_times hk hd hd))] with ξ supp
  rw [norm_smul, heatSymbol_eq, Real.norm_of_nonneg (decay_nonneg ..), norm_smul]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (HartleySpace.Leray.le_apply ..))
    (decay_nonneg ..)).trans ?_
  rw [norm_axis, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * π)]
  by_cases hz : f.hartleyTransform (-ξ) = 0
  · rw [hz, norm_zero, mul_zero, mul_zero, mul_zero]
  obtain ⟨hn, hi⟩ := supp hz
  have hi' : |ξ m.i| ≤ L + L := by simpa [double] using hi
  have ha : ‖m.double.a‖ = 2 * ‖m.a‖ := by
    change ‖m.a + m.a‖ = _
    rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [ha, norm_neg] at hn
  have hn' : ‖m.a‖ ≤ ‖ξ‖ := by linarith [(abs_le.mp hn).1]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (decay_anti (by unfold R; gcongr) ht)
      (mul_le_mul_of_nonneg_left hi' (by positivity)) (by positivity) (decay_nonneg ..))
    (norm_nonneg _)

omit hk in
private theorem outer_smul (s : ℝ) (x : R3) :
    outer (s • x) (s • x) = (s * s) • outer x x := by
  change outerCLM ℝ (s • x) (s • x) = _
  rw [map_smul, map_smul, smul_apply, smul_smul]
  rfl

private theorem square (d : Amp k) (s : ℝ) :
    HartleySpace.outer (m.model d s) (m.model d s) =
      (mass m.R s / 4) • HartleySpace.toWeight (.polynomial k)
        (HartleySpace.map (diag m.i) (times d d + HartleySpace.modCos m.double.a (times d d))) := by
  apply HartleySpace.ext; intro x
  rw [HartleySpace.outer_apply (polynomial_order hk), HartleySpace.smul_apply
    (polynomial_order hk), HartleySpace.coe_toWeight weights,
    model, HartleySpace.smul_apply (polynomial_order hk), profile, ContinuousLinearMap.comp_apply,
    HartleySpace.coe_toWeight weights, ContinuousLinearMap.comp_apply,
    HartleySpace.map_apply (amp_order hk), HartleySpace.map_apply
      (amp_order hk), HartleySpace.add_apply (amp_order hk),
    HartleySpace.modCos_apply (amp_order hk),
      HartleySpace.modCos_apply (amp_order hk), times_apply hk]
  have h : 2 * π * ⟪m.double.a, x⟫ = 2 * (2 * π * ⟪m.a, x⟫) := by
    change 2 * π * ⟪m.a + m.a, x⟫ = _
    rw [inner_add_left]; ring
  rw [gradCoeff_apply, diag_apply, smul_eq_mul, smul_eq_mul, smul_smul, smul_smul,
    outer_smul, h, Real.cos_two_mul, mass_eq]
  congr 1
  ring

omit hk in
private theorem change_weight {t : ℝ} (ht : 0 < t) (f : Sobolev (k + 1) (Mat 3 3)) :
    HartleySpace.stokes t (HartleySpace.toWeight (.polynomial k) f) =
      HartleySpace.stokesTo (.polynomial k) t f := by
  exact ((f.hasHart.toWeight weights).stokes ht).eq
    (f.hasHart.stokesTo ht.le (fun _ => weights')) fun _ => rfl

/-- Exact self-interaction integrand. -/
theorem self_stress (d : Amp k) (s) {t : ℝ} (ht : 0 < t) :
    -HartleySpace.stokes t (HartleySpace.outer (m.model d s) (m.model d s)) =
      mass m.R s • (HartleySpace.heat t (stress m.i (times d d)) +
        HartleySpace.heat t (m.fast d)) := by
  rw [m.square hk, map_smul, change_weight ht,
    HartleySpace.stokesTo_eq_heat ht.le weights', matDiv_diag,
    fast, ← map_add (HartleySpace.heat t), ← map_add (stress _), stress_apply, map_smul,
    smul_smul, ← neg_smul]
  rw [show mass m.R s * (-1 / 4) = -(mass m.R s / 4) by ring]

end Mode

/-- Dyadic schedule. The actual frequencies used in the
construction can form a very sparse subsequence. -/
def mode (i : Fin 3) (n : ℕ) : Mode where
  i := i
  a := (2 * 2 ^ n : ℝ) • unitVec (i + 1)
  perp := by
    have h : i + 1 ≠ i := by simp
    simp [Ne.symm h]

theorem mode_norm (i n) : ‖(mode i n).a‖ = 2 * 2 ^ n := by
  change ‖(2 * 2 ^ n : ℝ) • (unitVec (i + 1) : R3)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVec, mul_one]

theorem mode_tendsto (i) : Tendsto (fun n => (mode i n).R) atTop atTop := by
  simp_rw [Mode.R, mode_norm]
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop
    (by norm_num)).const_mul_atTop (by positivity)

theorem annulus {i : Fin 3} {n k : ℕ} {L : ℝ} (h : L ≤ 2 ^ n)
    {d : Amp k} (hd : Band L d) :
    ∀ᵐ ξ ∂volume, ((mode i n).seed d).hartleyTransform ξ ≠ 0 → 2 ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4 * 2 ^ n := by
  filter_upwards [(mode i n).seed_band hd] with ξ hband hξ
  have hb := abs_le.mp (hband hξ)
  rw [mode_norm] at hb
  constructor <;> linarith [show (0 : ℝ) ≤ 2 ^ n by positivity]

end Wave
end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
