module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real projection in the probe offset

`mode` is defined by a convolution with `probeKernel m` (constant
one for `m = 0`, otherwise `2 * cosine m`). For continuous cyclic
fields, compute it here and derive the `Through` algebra rules.
No complexification is needed; even-shift identities suffice.

* `Waveform`: pure mode. We can characterize this by knowing
  the field's values at a point and at quarter phase, and asking
  for a cosine-sine formula generating every value as we vary
  the probe offset. (Use constancy for frequency zero.)
* `mode_mode`: projecting twice.
* `mode_lowPass`: projecting a low-pass field.
* `Waveform.bilin`: calculate the output harmonic components
  of a pair product.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open _root_.MeasureTheory

/-! ## Trigonometry -/

def sine (m : ℕ) (s : ℝ) := Real.sin (Real.pi * 2 * m * s)

/-- Positive quarter cycle, or zero for frequency zero. -/
def quarter (m : ℕ) : ℝ := (4 * (m : ℝ))⁻¹

@[simp] theorem sine_zero (s) : sine 0 s = 0 := by simp [sine]
@[simp] theorem cosine_zero (s) : cosine 0 s = 1 := by simp [cosine]

theorem cosine_neg (m) (s) : cosine m (-s) = cosine m s := by simp [cosine]

theorem sine_neg (m) (s) : sine m (-s) = -sine m s := by simp [sine]

theorem cosine_add (m n) (s) :
    cosine (m + n) s = cosine m s * cosine n s - sine m s * sine n s := by
  rw [cosine, Nat.cast_add, mul_add, add_mul, Real.cos_add]
  rfl

private theorem cosine_sub {m n : ℕ} (h : n ≤ m) (s) :
    cosine (m - n) s = cosine m s * cosine n s + sine m s * sine n s := by
  rw [cosine, Nat.cast_sub h, mul_sub, sub_mul, Real.cos_sub]
  rfl

theorem cosine_dist (m n) (s) :
    cosine (m - n + (n - m)) s = cosine m s * cosine n s + sine m s * sine n s := by
  rcases le_total n m with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, cosine_sub h]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, cosine_sub h, mul_comm (cosine n _), mul_comm (sine n _)]

/-- Shift kernel using the value and the quarter-phase value.
Used below to exhibit the waveform law for a mode. -/
theorem kernel_shift (m) (s t) :
    probeKernel m (t - s) = cosine m s * probeKernel m t
      + sine m s * probeKernel m (t - quarter m) := by
  by_cases hm : m = 0
  · subst m; simp [probeKernel]
  have hp : Real.pi * 2 * m * quarter m = Real.pi / 2 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [quarter]; field_simp; norm_num
  simp only [probeKernel, hm, ↓reduceIte, cosine, sine]
  rw [mul_sub, mul_sub _ t (quarter m), hp, Real.cos_sub, Real.cos_sub_pi_div_two]
  ring

theorem cosine_periodic (m) : Function.Periodic (cosine m) 1 := by
  intro s
  unfold cosine
  rw [mul_add, mul_one, show Real.pi * 2 * (m : ℝ) = m * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

theorem kernel_periodic (m) : Function.Periodic (probeKernel m) 1 := by
  intro s
  simp only [probeKernel, cosine_periodic m s]

theorem cosine_cont (m) : Continuous (cosine m) := by unfold cosine; fun_prop

theorem kernel_smooth (m) : ContDiff ℝ ∞ (probeKernel m) := by
  unfold probeKernel cosine
  split_ifs <;> fun_prop

theorem kernel_cont (m) : Continuous (probeKernel m) :=
  (kernel_smooth m).continuous

theorem kernel_abs_le (m) (s) : |probeKernel m s| ≤ 2 := by
  unfold probeKernel cosine
  split_ifs
  · norm_num
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

private theorem period_shift {f : ℝ → E} (hf : Function.Periodic f 1) (t) :
    (∫ s in (0 : ℝ)..1, f (s + t)) = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1]
  simpa using hf.intervalIntegral_add_eq t 0

private theorem period_neg {f : ℝ → E} (hf : Function.Periodic f 1) :
    (∫ s in (0 : ℝ)..1, f (-s)) = ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_comp_neg]
  simpa using hf.intervalIntegral_add_eq (-1) 0

private theorem int_cosine (m) :
    (∫ s in (0 : ℝ)..1, cosine m s) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst m; simp
  have hs (s) : cosine m (s + (2 * m : ℝ)⁻¹) = -cosine m s := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [cosine, mul_add, show Real.pi * 2 * m * (2 * m : ℝ)⁻¹ = Real.pi by field_simp,
      Real.cos_add_pi]
    rfl
  have h := period_shift (cosine_periodic m) (2 * m : ℝ)⁻¹
  simp_rw [hs, intervalIntegral.integral_neg] at h
  linarith

/-- Biorthogonality, sufficient testing family for the symmetric part. -/
theorem kernel_cosine (j m) :
    (∫ s in (0 : ℝ)..1, probeKernel j s * cosine m s) = if j = m then 1 else 0 := by
  by_cases h : j = 0
  · subst j
    simp [probeKernel, int_cosine, eq_comm]
  have e (s) : probeKernel j s * cosine m s =
      cosine (j + m) s + cosine (j - m + (m - j)) s := by
    rw [probeKernel, ite_eq_right h, cosine_add, cosine_dist]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((cosine_cont _).intervalIntegrable ..)
    ((cosine_cont _).intervalIntegrable ..), int_cosine, int_cosine]
  rw [ite_eq_right (show j + m ≠ 0 by omega), zero_add]
  simp only [show j - m + (m - j) = 0 ↔ j = m by omega]

/-! ## Shifts and linearity -/

theorem probeShift_add (s t) (v) :
    probeShift (s + t) v = probeShift t (probeShift s v) := by
  simp [probeShift, Pi.single_add, add_assoc]

@[simp] theorem probeShift_zero (v) : probeShift 0 v = v := by simp [probeShift]

theorem probeShift_offset (s) (v) :
    probeShift s v = (0, Pi.single probe s) + v := by
  rw [add_comm]; ext <;> simp [probeShift]

theorem probeShift_smooth :
    ContDiff ℝ ∞ (Function.uncurry probeShift) := by
  unfold Function.uncurry probeShift
  exact contDiff_snd.fst.prodMk (contDiff_snd.snd.add
    ((ContinuousLinearMap.single ℝ (fun _ : AngIdx => ℝ) probe).contDiff.comp contDiff_fst))

theorem probeShift_cont (v) : Continuous (fun s => probeShift s v) :=
  probeShift_smooth.continuous.comp (continuous_id.prodMk continuous_const)

variable {f g : World → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Cyclic.probe_periodic (hf : Cyclic f) (v) :
    Function.Periodic (fun s => f (probeShift s v)) 1 := by
  intro s
  apply hf
  intro i
  by_cases h : probe = i
  · subst i; exact ⟨1, by simp [← add_assoc]⟩
  · exact ⟨0, by simp [Ne.symm h]⟩

theorem cont_mode (hf : Continuous f) (m) : Continuous (mode m f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (((kernel_cont m).comp continuous_snd).smul
      ((hf.comp probeShift_smooth.continuous).comp continuous_swap)) continuous_const

private theorem mode_integrand_cont (hf : Continuous f) (m) (v) :
    Continuous (fun s => probeKernel m s • f (probeShift s v)) :=
  (kernel_cont m).smul (hf.comp (probeShift_cont v))

theorem Cyclic.mode (hf : Cyclic f) (m) : Cyclic (mode m f) := by
  intro x b b' he
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (probeKernel m s • ·)
  apply hf
  intro i
  obtain ⟨n, hn⟩ := he i
  exact ⟨n, by simp only [Pi.add_apply, hn]; abel⟩

theorem mode_add (m) (hf : Continuous f) (hg : Continuous g) :
    mode m (fun v => f v + g v) = fun v => mode m f v + mode m g v := by
  ext v
  simp only [mode, smul_add]
  exact intervalIntegral.integral_add ((mode_integrand_cont hf m v).intervalIntegrable ..)
    ((mode_integrand_cont hg m v).intervalIntegrable ..)

@[simp] theorem mode_zero_fun (m) : mode m (fun _ => (0 : E)) = fun _ => 0 := by
  ext v
  simp [mode]

theorem mode_neg (m) (f : World → E) :
    mode m (fun v => -f v) = fun v => -mode m f v := by
  ext v; simp [mode]

theorem mode_sub (m) (hf : Continuous f) (hg : Continuous g) :
    mode m (fun v => f v - g v) = fun v => mode m f v - mode m g v := by
  simp only [sub_eq_add_neg]
  rw [mode_add (g := fun v => -g v) m hf hg.neg, mode_neg]

theorem mode_sum {ι : Type*} (m) (s : Finset ι) {f : ι → World → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    mode m (fun v => ∑ i ∈ s, f i v) = fun v => ∑ i ∈ s, mode m (f i) v := by
  ext v
  simp only [mode, Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum
    (fun i hi => (mode_integrand_cont (hf i hi) m v).intervalIntegrable ..)

theorem mode_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) (m)
    (hf : Continuous f) :
    mode m (fun v => L (f v)) = fun v => L (mode m f v) := by
  ext v
  rw [mode, mode,
    ← L.intervalIntegral_comp_comm ((mode_integrand_cont hf m v).intervalIntegrable ..)]
  simp_rw [map_smul]

/-! ## Projection and exact one-mode laws -/

theorem lowPass_zero (f : World → E) : lowPass 0 f = mode 0 f :=
  funext fun _ => by simp [lowPass]

/-- Bring the offset shift onto the kernel. -/
theorem mode_shift (m) (hf : Cyclic f) (s) (v) :
    mode m f (probeShift s v) =
      ∫ t in (0 : ℝ)..1, probeKernel m (t - s) • f (probeShift t v) := by
  rw [mode, ← period_shift (f := fun t => probeKernel m (t - s) • f (probeShift t v)) ?_ s]
  · exact intervalIntegral.integral_congr fun t _ => by
      rw [add_sub_cancel_right, add_comm t s, probeShift_add]
  · intro t
    dsimp only
    rw [show t + 1 - s = t - s + 1 by ring, kernel_periodic m _]
    exact congrArg _ (hf.probe_periodic v t)

/-- Pure probe frequency (real pair). -/
def Waveform (m : ℕ) (f : World → E) : Prop :=
  ∀ s v, f (probeShift s v) =
    cosine m s • f v + sine m s • f (probeShift (quarter m) v)

theorem wave_zero_iff (u : World → E) :
    Waveform 0 u ↔ ∀ s z, u (probeShift s z) = u z := by
  simp [Waveform]

theorem Waveform.mask {m} (h : Waveform m f) (θ : R3 → ℝ) :
    Waveform m (blank θ • f) := by
  intro s v
  simp only [Pi.smul_apply', blank, h s v]
  unfold probeShift
  dsimp only
  module

theorem waveform_mode (m) (hf : Continuous f) (hc : Cyclic f) :
    Waveform m (mode m f) := by
  intro s v
  rw [mode_shift m hc s, mode_shift m hc (quarter m), mode]
  simp_rw [kernel_shift m s, add_smul, mul_smul]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  · exact (continuous_const.smul (mode_integrand_cont hf m v)).intervalIntegrable ..
  · exact (continuous_const.smul
      (((kernel_cont m).comp (continuous_id.sub continuous_const)).smul
        (hf.comp (probeShift_cont v)))).intervalIntegrable ..

/-- Symmetric-shift formula. -/
theorem mode_even (m) (hf : Continuous f) (hc : Cyclic f) (v) :
    mode m f v = ∫ s in (0 : ℝ)..1, probeKernel m s •
      ((2 : ℝ)⁻¹ • (f (probeShift s v) + f (probeShift (-s) v))) := by
  let u s := probeKernel m s • f (probeShift s v)
  have hu : Function.Periodic u 1 := fun s => by
    unfold u
    rw [kernel_periodic m s]
    exact congrArg _ (hc.probe_periodic v s)
  have uh := mode_integrand_cont hf m v
  change Continuous u at uh
  have eq s : probeKernel m s • ((2 : ℝ)⁻¹ • (f (probeShift s v) + f (probeShift (-s) v))) =
      (2 : ℝ)⁻¹ • (u s + u (-s)) := by
    rw [smul_comm, smul_add (probeKernel m s)]
    simp [u, probeKernel, cosine_neg]
  simp_rw [eq]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_add (g := fun x => u (-x)) (uh.intervalIntegrable ..)
      ((uh.comp continuous_neg).intervalIntegrable ..),
    period_neg hu, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

section
variable [CompleteSpace E]

theorem mode_of_const (m) {v} (eq : ∀ s, f (probeShift s v) = f v) :
    mode m f v = if m = 0 then f v else 0 := by
  simp only [mode, eq, intervalIntegral.integral_smul_const]
  have h : (∫ t in (0 : ℝ)..1, probeKernel m t) = if m = 0 then 1 else 0 := by
    simpa using kernel_cosine m 0
  simp [h, ite_smul]

/-- Compute a mode from a symmetric-shift law. -/
theorem mode_eq_of_even {m} (j) (hf : Continuous f) (hc : Cyclic f)
    (eq : ∀ s v, f (probeShift s v) + f (probeShift (-s) v) = (2 * cosine m s) • f v) :
    mode j f = if j = m then f else fun _ => 0 := by
  ext v
  rw [mode_even j hf hc]
  simp_rw [eq, ← mul_smul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
  rw [intervalIntegral.integral_smul_const, kernel_cosine]
  split_ifs <;> simp

theorem Waveform.mode_eq {m} (j) (h : Waveform m f) (hf : Continuous f) (hc : Cyclic f) :
    mode j f = if j = m then f else fun _ => 0 :=
  mode_eq_of_even j hf hc fun s v => by
    rw [h s v, h (-s) v, cosine_neg, sine_neg]
    module

theorem mode_self_iff (m) (hf : Continuous f) (hc : Cyclic f) :
    mode m f = f ↔ Waveform m f :=
  ⟨fun h => h ▸ waveform_mode m hf hc, fun h => by simpa using h.mode_eq m hf hc⟩

theorem mode_mode (j m) (hf : Continuous f) (hc : Cyclic f) :
    mode j (mode m f) = if j = m then mode m f else fun _ => 0 :=
  (waveform_mode m hf hc).mode_eq j (cont_mode hf _) (hc.mode _)

end

/-! ## Multiplying modes -/

variable {g' : World → F}

theorem Cyclic.bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Cyclic f) (hg : Cyclic g') :
    Cyclic (fun v => L (f v) (g' v)) := by
  intro x b b' he
  dsimp only
  rw [hf x b b' he, hg x b b' he]

theorem cont_bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Continuous f) (hg : Continuous g') :
    Continuous (fun v => L (f v) (g' v)) :=
  (L.continuous.comp hf).clm_apply hg

/-- At most two output frequencies. At any `v`,
split the value of the product into two output contributions.
The same values `a` and `b` give all the modes of the product at `v`:
one at sum frequency, one at absolute-difference frequency. The two
can coincide (when one input frequency vanishes).

Proof: first write the **symmetrized** product as a function of
the probe displacement. The cross terms with just one sine cancel.
Feed the two remaining cosines to `kernel_cosine`. -/
theorem Waveform.bilin [CompleteSpace G] (L : E →L[ℝ] F →L[ℝ] G) {m n : ℕ}
    (hf : Waveform m f) (hg : Waveform n g') (cf : Continuous f) (cg : Continuous g')
    (yf : Cyclic f) (yg : Cyclic g') (v) :
    ∃ a b, L (f v) (g' v) = a + b ∧
      ∀ j, mode j (fun z => L (f z) (g' z)) v =
        (if j = m + n then a else 0) + (if j = m - n + (n - m) then b else 0) := by
  let h z := L (f z) (g' z)
  let w := L (f (probeShift (quarter m) v)) (g' (probeShift (quarter n) v))
  let a := (2 : ℝ)⁻¹ • (h v - w)
  let b := (2 : ℝ)⁻¹ • (h v + w)
  refine ⟨a, b, by dsimp [a, b, h]; module, fun j => ?_⟩
  have eq s : (2 : ℝ)⁻¹ • (h (probeShift s v) + h (probeShift (-s) v)) =
      cosine (m + n) s • a + cosine (m - n + (n - m)) s • b := by
    unfold a b w h
    rw [hf s v, hf (-s) v, hg s v, hg (-s) v, cosine_add, cosine_dist]
    simp only [map_add, map_smul, add_apply, smul_apply, cosine_neg, sine_neg]
    module
  have int k (x : G) : IntervalIntegrable
      (fun s => (probeKernel j s * cosine k s) • x) volume 0 1 :=
    (((kernel_cont j).mul (cosine_cont k)).smul continuous_const).intervalIntegrable ..
  rw [mode_even j (cont_bilin L cf cg) (yf.bilin L yg)]
  unfold h at eq
  simp_rw [eq, smul_add, ← mul_smul]
  rw [intervalIntegral.integral_add (int _ _) (int _ _),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    kernel_cosine, kernel_cosine]
  simp only [ite_smul, one_smul, zero_smul]

/-! ## Low-pass and band limits -/

variable {M N : ℕ}

theorem Cyclic.lowPass (hf : Cyclic f) (N) : Cyclic (lowPass N f) :=
  fun x b b' he => Finset.sum_congr rfl (fun m _ => hf.mode m x b b' he)

theorem cont_lowPass (hf : Continuous f) (N) : Continuous (lowPass N f) :=
  continuous_finsetSum _ (fun m _ => cont_mode hf m)

section
variable [CompleteSpace E]

/-- Modes through the cutoff are preserved exactly. -/
theorem mode_lowPass (hf : Continuous f) (hc : Cyclic f) (N m) :
    mode m (lowPass N f) = if m ≤ N then mode m f else fun _ => 0 := by
  unfold lowPass
  rw [mode_sum m _ (fun j _ => cont_mode hf j)]
  ext v
  simp [mode_mode m _ hf hc, ite_apply]

/-- Truncation is a projection. -/
theorem through_lowPass (hf : Continuous f) (hc : Cyclic f) (N) :
    Through N (lowPass N f) := by
  unfold Through
  ext v
  apply Finset.sum_congr rfl
  intro m hm
  rw [mode_lowPass hf hc, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]

/-- Out-of-band vanishing. -/
theorem Through.high (h : Through N f) (hf : Continuous f) (hc : Cyclic f)
    {j} (hj : N < j) :
    mode j f = fun _ => 0 := by
  simpa [show lowPass N f = f from h, not_le.mpr hj] using mode_lowPass hf hc N j

theorem Through.weaken (h : Through M f) (hf : Continuous f) (hc : Cyclic f)
    (hm : M ≤ N) :
    Through N f := by
  change lowPass N f = f
  refine Eq.trans ?_ h
  ext v
  refine (Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1)) ?_).symm
  intro j _ hj
  rw [h.high hf hc (by simpa using hj)]

theorem Waveform.through {m} (h : Waveform m f) (hf : Continuous f) (hc : Cyclic f)
    (hm : m ≤ N) :
    Through N f := by
  unfold Through lowPass
  ext v
  simp [h.mode_eq _ hf hc, ite_apply, hm]

theorem Through.map [CompleteSpace F] (L : E →L[ℝ] F) (h : Through N f) (hf : Continuous f) :
    Through N (fun v => L (f v)) := by
  unfold Through lowPass
  ext v
  simp_rw [mode_map L _ hf, ← map_sum]
  exact congrArg L (congrFun h v)

end

theorem Through.add (hf : Through N f) (hg : Through N g)
    (cf : Continuous f) (cg : Continuous g) :
    Through N (fun v => f v + g v) := by
  unfold Through lowPass
  ext v
  simp_rw [mode_add _ cf cg, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (congrFun hf v) (congrFun hg v)

theorem Through.sum {ι : Type*} {s : Finset ι} {f : ι → World → E}
    (hf : ∀ i ∈ s, Through N (f i)) (cf : ∀ i ∈ s, Continuous (f i)) :
    Through N (fun v => ∑ i ∈ s, f i v) := by
  unfold Through lowPass
  ext v
  simp_rw [mode_sum _ _ cf]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i hi => congrFun (hf i hi) v)

theorem Through.bilin_sum (L : E →L[ℝ] F →L[ℝ] G) (hf : Through M f) (hg : Through N g') :
    (fun v => L (f v) (g' v)) = fun v =>
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        L (mode m f v) (mode n g' v) := by
  ext v
  have e := congrArg₂ (fun x y => L x y) (congrFun hf v) (congrFun hg v)
  rw [Finset.sum_comm]
  simpa only [lowPass, map_sum, sum_apply] using e.symm

variable [CompleteSpace G]

theorem mode_bilin_modes_of_ne (L : E →L[ℝ] F →L[ℝ] G)
    (cf : Continuous f) (cg : Continuous g') (yf : Cyclic f) (yg : Cyclic g')
    {m n j : ℕ} (hj : j ≠ m + n) (hj' : j ≠ m - n + (n - m)) :
    mode j (fun v => L (mode m f v) (mode n g' v)) = fun _ => 0 := by
  ext v
  obtain ⟨a, b, _, he⟩ := (waveform_mode m cf yf).bilin L (waveform_mode n cg yg)
    (cont_mode cf _) (cont_mode cg _) (yf.mode _) (yg.mode _) v
  rw [he, ite_eq_right hj, ite_eq_right hj', add_zero]

/-- Multiply probe polynomials. Add the cutoffs. -/
theorem Through.bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Through M f) (hg : Through N g') (cf : Continuous f) (cg : Continuous g')
    (yf : Cyclic f) (yg : Cyclic g') :
    Through (M + N) (fun v => L (f v) (g' v)) := by
  have c m n := cont_bilin L (cont_mode cf m) (cont_mode cg n)
  rw [hf.bilin_sum L hg]
  refine Through.sum (fun m hm => Through.sum (fun n hn => ?_) (fun n _ => c m n))
    (fun m _ => continuous_finsetSum _ (fun n _ => c m n))
  unfold Through lowPass
  ext v
  obtain ⟨a, b, hv, he⟩ := (waveform_mode m cf yf).bilin L (waveform_mode n cg yg)
    (cont_mode cf _) (cont_mode cg _) (yf.mode _) (yg.mode _) v
  simp only [Finset.mem_range] at hm hn
  rw [hv]
  simp [he, Finset.sum_add_distrib, show m + n < M + N + 1 by omega,
    show m - n + (n - m) < M + N + 1 by omega]

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
