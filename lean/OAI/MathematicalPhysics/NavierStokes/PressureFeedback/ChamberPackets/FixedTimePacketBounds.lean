module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Probe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.TransferringQCEstimates
import OAI.Analysis.Calculus.JetBounds.Integral

/-!
# Fixed-time packet bounds

Estimates for `Ultra` (QC strings) and `Priced` (probe-weighted
piece). These don't need time regularity or numerical separation.

For both pieces:

* glue strip estimates to ordinary sharp bounds;
* stability under spatial differentiation and probe truncation;
* bilinear operation. On the priced side, use finite bandwidth
  and the weight laws. See `Priced.bilin_modes`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket
open _root_.MeasureTheory

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {p : CostBounds} {k : ℕ} {A B : ℝ} {c : Camera p} {w : Weight}
variable {f : World → E} {g : World → F}

/-! ## Strip estimates -/

theorem mem_strip_center (hV : 0 < p.V) (x : R3) : x ∈ strip p (x 2) := by
  simp [strip]; positivity

theorem ball_subset_strip (hV : 0 < p.V) (x : R3) :
    Metric.closedBall x p.V⁻¹ ⊆ strip p (x 2) := by
  intro y hy
  have h : dist (y 2) (x 2) ≤ p.V⁻¹ :=
    (PiLp.dist_apply_le y x 2).trans (Metric.mem_closedBall.mp hy)
  exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- Glue local estimates at base scale. -/
theorem sharp_of_strips (hV : 0 < p.V) {f : R3 → E}
    (hf : ∀ z, EOn p k f (strip p z) A) :
    Sharp p k f (2 * A) :=
  HolderJetOn.glue (by norm_num) (by positivity) fun x _ =>
    (hf _).subset (fun _ hy => ball_subset_strip hV x (Metric.ball_subset_closedBall hy.2))

/-- Glue QC estimates (fixed generators across all strips). -/
theorem QC.of_strips {ι D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {g : ι → R3 × D} {f : R3 × D → E} {d : Set D}
    (hV : 0 < p.V) (h : ∀ z, QC p k n g f (strip p z) d A) :
    QC p k n g f univ d (2 * A) := by
  refine ⟨mul_nonneg (by norm_num) (h 0).nonneg, (h 0).smooth, fun l hl b hb => ?_⟩
  rw [mul_left_comm]
  exact sharp_of_strips hV (fun z => (h z).bound l hl b hb)

theorem Ultra.nonneg (hf : Ultra c k f A) : 0 ≤ A := (hf 0).nonneg

theorem Ultra.smooth (hf : Ultra c k f A) : ContDiff ℝ ∞ f := (hf 0).smooth

theorem Ultra.eOn (hf : Ultra c k f A) (z b) : EOn p k (slice f b) (strip p z) A :=
  (hf z).eOn (mem_univ b)

theorem Ultra.sharp (hf : Ultra c k f A) (hV : 0 < p.V) (b) :
    Sharp p k (slice f b) (2 * A) :=
  sharp_of_strips hV (fun z => hf.eOn z b)

theorem Ultra.weaken (hf : Ultra c k f A) (ha : A ≤ B) : Ultra c k f B :=
  fun z => (hf z).weaken ha

theorem Ultra.order (hf : Ultra c k f A) {j : ℕ} (hj : j ≤ k) :
    Ultra c j f A :=
  fun z => (hf z).order hj

theorem Ultra.const (x : E) : Ultra c k (fun _ => x) ‖x‖ :=
  fun _ => QC.const _

theorem Ultra.add (hf : Ultra c k f A) {u : World → E} (hu : Ultra c k u B) :
    Ultra c k (fun v => f v + u v) (A + B) :=
  fun z => (hf z).add (hu z)

theorem Ultra.sum {ι : Type*} {s : Finset ι} {f : ι → World → E} {A : ι → ℝ}
    (hf : ∀ i ∈ s, Ultra c k (f i) (A i)) :
    Ultra c k (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, A i) :=
  fun z => QC.sum (fun i hi => hf i hi z)

theorem Ultra.map (L : E →L[ℝ] F) (hf : Ultra c k f A) :
    Ultra c k (fun v => L (f v)) (‖L‖ * A) :=
  fun z => (hf z).map L

theorem Ultra.bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Ultra c k f A) (hg : Ultra c k g B) :
    Ultra c k (fun v => L (f v) (g v)) ((p.T + 1 : ℝ) * (2 * (‖L‖ * (A * B)))) :=
  fun z => (hf z).bilin L (hg z)

theorem Ultra.deriv_spatial (hf : Ultra c (k + 1) f A) (hV : 0 < p.V) :
    Ultra c k (jac f) ((k + 1 : ℝ) * p.V * A) :=
  fun z => (hf z).deriv_spatial hV

theorem Ultra.integral {T : Type*} [MeasurableSpace T] {μ : Measure T} [CompleteSpace E]
    {f : T → World → E} {A : T → ℝ}
    (h : SmoothIntegrand ∞ f μ univ) (ha : Integrable A μ)
    (hq : ∀ᵐ t ∂μ, Ultra c k (f t) (A t)) :
    Ultra c k (fun v => ∫ t, f t v ∂μ) (∫ t, A t ∂μ) :=
  fun z => QC.integral h ha (hq.mono fun _ ht => ht z)

/-! ## Integrating against probe kernels

We record some reusable forms with jointly smooth data.
-/

section

open Function

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (m : ℕ) {g : ℝ → X → E}

private theorem kernel_cx (sg : ContDiff ℝ ∞ (uncurry g)) :
    SpatialContDiffOn ∞ (fun s y => probeKernel m s • g s y) (uIcc (0 : ℝ) 1 ×ˢ univ) :=
  cxOn_of_contDiff (((kernel_smooth m).comp contDiff_fst).smul sg)

theorem kernel_smooth_integral (sg : ContDiff ℝ ∞ (uncurry g)) :
    ContDiff ℝ ∞ (fun y => ∫ s in (0 : ℝ)..1, probeKernel m s • g s y) :=
  contDiff_iff_contDiffAt.mpr fun _ => SpatialContDiffOn.interval_contDiffAt
    (kernel_cx m sg) le_rfl univ_mem

/-- Kernel integration doesn't require estimating probe derivatives. -/
theorem kernel_jet {k σ r x A}
    (sg : ContDiff ℝ ∞ (uncurry g))
    (j : ∀ s ∈ Icc (0 : ℝ) 1, JetBoundAt k σ r (g s) x A) :
    JetBoundAt k σ r (fun y => ∫ s in (0 : ℝ)..1, probeKernel m s • g s y) x (2 * A) := by
  apply (SpatialContDiffOn.jetAt_interval_const ((kernel_cx m sg).of_le (nat_le_infty k)) univ_mem
    (A := 2 * A) ?_).weaken (by simp)
  rw [uIcc_of_le zero_le_one]
  intro s hs
  exact ((j s hs).const_smul _).weaken
    (mul_le_mul_of_nonneg_right (kernel_abs_le m s) (j s hs).nonneg)

theorem kernel_fderiv (sg : ContDiff ℝ ∞ (uncurry g)) (x) :
    fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, probeKernel m s • g s y) x =
      ∫ s in (0 : ℝ)..1, probeKernel m s • fderiv ℝ (g s) x := by
  rw [(SpatialContDiffOn.hasFDerivAt_interval (kernel_cx m sg) (by simp) univ_mem).fderiv]
  exact intervalIntegral.integral_congr fun s _ => fderiv_fun_const_smul
    ((sg.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp) x) _

end

/-! ## Mode bounds -/

theorem smooth_mode (hf : ContDiff ℝ ∞ f) (m) : ContDiff ℝ ∞ (mode m f) :=
  kernel_smooth_integral m (hf.comp probeShift_smooth)

/-- Differentiate on the spatial slice. -/
theorem mode_jac (hf : ContDiff ℝ ∞ f) (m) :
    mode m (jac f) = jac (mode m f) := by
  funext v
  exact (kernel_fderiv m (g := fun s y => f (probeShift s (y, v.2)))
    ((hf.comp probeShift_smooth).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    v.1).symm

section

variable [CompleteSpace E]

/-- Project all QC strings at once. Each integrand uses a
fixed offset shift, so we just shift the QC estimate. -/
theorem QC.mode {ι : Type*} {g : ι → World} {n : ℕ} {s : Set R3}
    (hf : QC p k n g f s univ A) (m) :
    QC p k n g (mode m f) s univ (2 * A) := by
  have h := (kernel_cx m (g := fun s v => f (probeShift s v))
    (hf.smooth.comp probeShift_smooth)).smoothIntegrand_interval
      (ν := volume) le_rfl isOpen_univ
  rw [uIoc_of_le zero_le_one] at h
  unfold ChamberPackets.mode
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply (QC.integral h (integrable_const (2 * A)) _).weaken (by simp)
  refine .of_forall fun t => ?_
  simp only [probeShift_offset]
  exact ((hf.shift _ (by simp [MapsTo]) (mapsTo_univ ..)).const_smul _).weaken
    (mul_le_mul_of_nonneg_right (kernel_abs_le m t) hf.nonneg)

theorem Ultra.mode (hf : Ultra c k f A) (m) :
    Ultra c k (mode m f) (2 * A) :=
  fun z => (hf z).mode m

theorem Ultra.lowPass (hf : Ultra c k f A) (N) :
    Ultra c k (lowPass N f) ((N + 1 : ℝ) * (2 * A)) := by
  unfold ChamberPackets.lowPass
  exact (Ultra.sum (fun m _ => hf.mode m)).weaken (by simp)

theorem eOn_mode {s : Set R3} (sf : ContDiff ℝ ∞ f)
    (hf : ∀ b, EOn p k (slice f b) s A) (m b) :
    EOn p k (slice (mode m f) b) s (2 * A) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact HolderJetOn.empty
  -- Use the QC mode bound at depth zero.
  have q : QC p k 0 (fun _ : Unit => 0) f s univ A := by
    refine ⟨(hf b).nonneg hs, sf, ?_⟩
    simpa
  exact (q.mode m).eOn (mem_univ b)

theorem mode_diflat (sf : ContDiff ℝ ∞ f) (m u) :
    mode m (diflat u f) = diflat u (mode m f) :=
  (mode_map (ContinuousLinearMap.apply ℝ E u) m (smooth_jac sf).continuous).trans
    (by rw [mode_jac sf]; rfl)

end

theorem lowPass_jac (hf : ContDiff ℝ ∞ f) (N) :
    lowPass N (jac f) = jac (lowPass N f) := by
  funext v
  unfold lowPass jac slice
  refine Eq.trans ?_ (fderiv_fun_sum (fun i _ =>
    (smooth_slice (smooth_mode hf i) v.2).differentiable (by simp) v.1)).symm
  exact Finset.sum_congr rfl (fun i _ => congrFun (mode_jac hf i) v)

theorem Through.deriv_spatial {N} (hf : ContDiff ℝ ∞ f) (h : Through N f) :
    Through N (jac f) := by
  unfold Through at *
  rw [lowPass_jac hf, h]

/-! ## Priced bounds -/

theorem Subrate.pos (h : Subrate w) (t z m) : 0 < w t z m :=
  zero_lt_one.trans_le (h.one_le ..)

theorem Subrate.dist (h : Subrate w) (t z m n) :
    w t z (m - n + (n - m)) ≤ w t z m * w t z n := by
  rcases le_total n m with h' | h'
  · rw [Nat.sub_eq_zero_of_le h', add_zero]; exact h.sub ..
  · rw [Nat.sub_eq_zero_of_le h', zero_add, mul_comm]; exact h.sub ..

theorem subrate_one : Subrate (fun _ _ _ => 1) where
  one_le _ _ _ := le_rfl
  zero _ _ := rfl
  add _ _ _ _ := by simp
  sub _ _ _ _ := by simp
  time _ _ _ := le_rfl

variable {t : ℝ} {w₀ : ℝ → ℕ → ℝ}

theorem Priced.order (hf : Priced p k w₀ f A) {j} (hj : j ≤ k) : Priced p j w₀ f A :=
  fun z m b => (hf z m b).order hj

theorem Priced.weaken (hf : Priced p k (w t) f A) (hw : Subrate w) (ha : A ≤ B) :
    Priced p k (w t) f B :=
  fun z m b => (hf z m b).weaken
    (div_le_div_of_nonneg_right ha (hw.pos ..).le)

theorem Priced.add {u : World → E}
    (hf : Priced p k w₀ f A) (hu : Priced p k w₀ u B) (cf : Continuous f) (cu : Continuous u) :
    Priced p k w₀ (fun v => f v + u v) (A + B) := by
  intro z m b
  rw [mode_add m cf cu, add_div]
  exact (hf z m b).add (hu z m b)

theorem Priced.sum {ι : Type*} {s : Finset ι} {f : ι → World → E} {A : ι → ℝ}
    (hf : ∀ i ∈ s, Priced p k w₀ (f i) (A i)) (cf : ∀ i ∈ s, Continuous (f i)) :
    Priced p k w₀ (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, A i) := by
  intro z m b
  rw [mode_sum m _ cf, Finset.sum_div]
  exact HolderJetOn.sum (fun i hi => hf i hi z m b)

theorem Priced.sharp (hV : 0 < p.V) (hw : Subrate w) (hf : Priced p k (w t) f A)
    {N} (ht : Through N f) (ha : 0 ≤ A) (b) :
    Sharp p k (slice f b) (2 * ((N + 1 : ℝ) * A)) := by
  unfold Through at ht
  rw [← ht]
  apply sharp_of_strips hV
  intro z
  unfold slice lowPass
  apply (HolderJetOn.sum (fun m (_ : m ∈ Finset.range (N + 1)) =>
    (hf z m b).weaken (div_le_self ha (hw.one_le ..)))).weaken
  simp

section

variable [CompleteSpace E]

theorem Priced.map [CompleteSpace F] (L : E →L[ℝ] F) (hf : Priced p k w₀ f A) (cf : Continuous f) :
    Priced p k w₀ (fun v => L (f v)) (‖L‖ * A) := by
  intro z m b
  rw [mode_map L m cf, mul_div_assoc]
  exact (hf z m b).map L

theorem Priced.lowPass (hf : Priced p k (w t) f A) (cf : Continuous f) (yf : Cyclic f)
    (ha : 0 ≤ A) (hw : Subrate w) (N) :
    Priced p k (w t) (lowPass N f) A := by
  intro z m b
  rw [mode_lowPass cf yf]
  split_ifs
  · exact hf z m b
  · exact HolderJetOn.zero.weaken (div_nonneg ha (hw.pos ..).le)

/-- Only charge modes through the bandwidth. -/
theorem priced_range (hw : Subrate w) (ha : 0 ≤ A)
    (cf : Continuous f) (yf : Cyclic f) {N} (ht : Through N f)
    (h : ∀ z m, m ≤ N → ∀ b, EOn p k (slice (mode m f) b) (strip p z) (A / w t z m)) :
    Priced p k (w t) f A := by
  intro z m b
  rcases le_or_gt m N with hm | hm
  · exact h z m hm b
  · rw [ht.high cf yf hm]
    exact HolderJetOn.zero.weaken (div_nonneg ha (hw.pos ..).le)

end

theorem Priced.deriv_spatial (hV : 0 < p.V)
    (hf : Priced p (k + 1) w₀ f A) (sf : ContDiff ℝ ∞ f) :
    Priced p k w₀ (jac f) ((k + 1 : ℝ) * p.V * A) := by
  intro z m b
  rw [mode_jac sf, mul_div_assoc]
  exact ((hf z m b).fderiv (by positivity)).weaken (by rw [div_inv_eq_mul])

variable [CompleteSpace G]

/-- A single product of two modes, billed in the same weight.
This step uses both sum and difference laws. -/
theorem Priced.bilin_modes (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Priced p k (w t) f A) (hg : Priced p k (w t) g B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : Subrate w)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (yf : Cyclic f) (yg : Cyclic g) (m n) :
    Priced p k (w t) (fun v => L (ChamberPackets.mode m f v)
      (ChamberPackets.mode n g v)) (4 * ‖L‖ * (A * B)) := by
  intro z j b
  by_cases hj : j ≠ m + n ∧ j ≠ m - n + (n - m)
  · rw [mode_bilin_modes_of_ne L sf.continuous sg.continuous yf yg hj.1 hj.2]
    exact HolderJetOn.zero.weaken (div_nonneg (by positivity) (hw.pos ..).le)
  have hj' : w t z j ≤ w t z m * w t z n := by
    rcases not_and_or.mp hj with h | h
    · rw [not_ne_iff.mp h]; exact hw.add ..
    · rw [not_ne_iff.mp h]; exact hw.dist ..
  apply (eOn_mode (smooth_bilin L (smooth_mode sf m) (smooth_mode sg n))
    (fun b => (hf z m b).bilin L (hg z n b)) j b).weaken
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (hw.pos ..) hj')
  exact le_of_eq (by ring)

theorem Priced.bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Priced p k (w t) f A) (hg : Priced p k (w t) g B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : Subrate w)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (yf : Cyclic f) (yg : Cyclic g) {M N} (tf : Through M f) (tg : Through N g) :
    Priced p k (w t) (fun v => L (f v) (g v))
      ((M + 1 : ℝ) * ((N + 1 : ℝ) * (4 * ‖L‖ * (A * B)))) := by
  rw [tf.bilin_sum L tg]
  have c m n := cont_bilin L (cont_mode sf.continuous m) (cont_mode sg.continuous n)
  apply (Priced.sum
    (fun m _ => Priced.sum
      (fun n _ => hf.bilin_modes L hg ha hb hw sf sg yf yg m n) (fun n _ => c m n))
    (fun m _ => continuous_finsetSum _ (fun n _ => c m n))).weaken hw
  simp

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
