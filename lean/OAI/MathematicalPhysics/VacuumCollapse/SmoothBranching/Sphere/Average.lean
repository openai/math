module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Compact averages and approximation

Parameter-continuous families in the local `C^m` topology; differentiation
and convergence of weighted averages for power kernels. Used for finite-mode
reductions in C6 in both time and angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped FastInstances Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {m : WithTop ℕ∞} {s : Set E} {K : Set G} {x : E}
  {f : G → E → F}

/-- A continuously-varying family of fields. In uses, `K` compact and
`s` open. Variation is tested against full parameter neighborhoods,
even at the edge of `K`. -/
def Fam (m : WithTop ℕ∞) (K : Set G) (s : Set E) (f : G → E → F) : Prop :=
  ∀ x ∈ s, ∀ g ∈ K, TendsCAt m (𝓝 g) f (f g) x

namespace Fam

theorem of_le (hf : Fam m K s f) {n} (h : n ≤ m) : Fam n K s f :=
  fun _ hx _ hg => (hf _ hx _ hg).of_le h

theorem D (hf : Fam m K s f) {n} (h : n + 1 ≤ m) :
    Fam n K s (fun g => fderiv ℝ (f g)) :=
  fun _ hx _ hg => (hf _ hx _ hg).fderiv_right h

theorem cont (hf : Fam m K s f) (hx : x ∈ s) :
    ContinuousOn (fun g => f g x) K :=
  fun _ hg => (hf _ hx _ hg).tendsto_apply tendsto_const_nhds |>.mono_left nhdsWithin_le_nhds

theorem contDiffAt (hf : Fam m K s f) (hx : x ∈ s) {g} (hg : g ∈ K) :
    ContDiffAt ℝ m (f g) x :=
  (hf _ hx _ hg).contDiffAt

theorem osc (hf : Fam m K s f) (hK : IsCompact K) (hx : x ∈ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ g ∈ K, dist (f g y) (f g x) ≤ ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro g hg
  have h := hf _ hx _ hg
  have hs : Tendsto (fun z => (z.2, z.1)) (𝓝 (x, g)) (𝓝 g ×ˢ 𝓝 x) := by
    rw [nhds_prod_eq]
    exact tendsto_snd.prodMk tendsto_fst
  have a : Tendsto (fun z : E × G => f z.2 z.1) (𝓝 (x, g)) (𝓝 (f g x)) :=
    h.tendsto.comp hs
  have b : Tendsto (fun z : E × G => f z.2 x) (𝓝 (x, g)) (𝓝 (f g x)) :=
    (h.tendsto_apply tendsto_const_nhds).comp continuousAt_snd
  exact (a.dist b) (ge_mem_nhds (by simpa using he))

theorem bound (hf : Fam m K s f) (hK : IsCompact K) (hx : x ∈ s) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ g ∈ K, ‖f g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.cont hx)
  refine ⟨1 + M, ?_⟩
  filter_upwards [hf.osc hK hx one_pos] with y hy g hg
  rw [← dist_zero_right]
  exact (dist_triangle ..).trans (add_le_add (hy g hg) (by simpa using hM g hg))

theorem of_joint {m : ℕ} (hK : IsCompact K)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {z : G → Z} (hz : Continuous z)
    {u : E × Z → F} (hu : ∀ g ∈ K, ContDiffAt ℝ m u (x, z g)) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ Fam m K s (fun g y => u (y, z g)) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ g ∈ K, ContDiffAt ℝ m u (y, z g) := by
    apply hK.eventually_forall_of_forall_eventually
    intro g hg
    exact (continuousAt_fst.prodMk (hz.continuousAt.comp continuousAt_snd)).eventually
      ((hu g hg).eventually (by simp))
  obtain ⟨s, hs, hso, hx⟩ := mem_nhds_iff.mp he
  refine ⟨s, hso, hx, fun y hy g hg => ?_⟩
  have hz' : TendsCAt m (𝓝 g) (fun g (_ : E) => z g) (fun _ => z g) y :=
    tendsCAt_const hz.continuousAt
  exact (tendsCAt_id.prodMk hz').post (hs hy g hg)

end Fam

variable [MeasurableSpace G] {μ : Measure G} {w : G → ℝ}

/-- Weighted compact average. -/
def avg (μ : Measure G) (K : Set G) (w : G → ℝ) (v : G → F) : F :=
  ∫ g in K, w g • v g ∂μ

def avField (μ : Measure G) (K : Set G) (w : G → ℝ) (f : G → E → F) (x : E) : F :=
  avg μ K w (fun g => f g x)

section
variable [T2Space G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

namespace Fam

theorem continuousAt_av (hf : Fam m K s f)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hs : IsOpen s) (hx : x ∈ s) :
    ContinuousAt (avField μ K w f) x := by
  obtain ⟨M, hM⟩ := hf.bound hK hx
  have hmem := ae_restrict_mem (μ := μ) hK.measurableSet
  apply continuousAt_of_dominated
    ((hs.eventually_mem hx).mono fun y hy =>
      ((hw.smul (hf.cont hy)).integrableOn_compact hK).aestronglyMeasurable)
    _ ((hw.norm.mul (continuousOn_const (c := M))).integrableOn_compact hK)
  · exact hmem.mono fun g hg => continuousAt_const.smul (hf.contDiffAt hx hg).continuousAt
  · exact hM.mono fun y hy => hmem.mono fun g hg =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hy g hg) (norm_nonneg _))

theorem hasFDerivAt_av (hf : Fam 1 K s f)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hs : IsOpen s) (hx : x ∈ s) :
    HasFDerivAt (avField μ K w f)
      (avField μ K w (fun g => fderiv ℝ (f g)) x) x := by
  have hd := hf.D (n := 0) (by simp)
  obtain ⟨M, hM⟩ := hd.bound hK hx
  have hi {y} (hy : y ∈ s) : IntegrableOn (fun g => w g • f g y) K μ :=
    (hw.smul (hf.cont hy)).integrableOn_compact hK
  have hmem := ae_restrict_mem (μ := μ) hK.measurableSet
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y g => w g • fderiv ℝ (f g) y)
    ((hs.eventually_mem hx).and hM)
    ((hs.eventually_mem hx).mono fun _ hy => (hi hy).aestronglyMeasurable)
    (hi hx) ((hw.smul (hd.cont hx)).integrableOn_compact hK).aestronglyMeasurable
    _ ((hw.norm.mul (continuousOn_const (c := M))).integrableOn_compact hK)
  · exact hmem.mono fun g hg y hy =>
      ((hf.contDiffAt hy.1 hg).differentiableAt one_ne_zero).hasFDerivAt.const_smul _
  · exact hmem.mono fun g hg y hy =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hy.2 g hg) (norm_nonneg _))

theorem contDiffAt_av {n : ℕ} (hf : Fam n K s f)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hs : IsOpen s) (hx : x ∈ s) :
    ContDiffAt ℝ n (avField μ K w f) x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨s, hs.mem_nhds hx,
      fun y hy => (hf.continuousAt_av hK hw hs hy).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ] at *
    exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,
      ⟨s, hs.mem_nhds hx, fun _ hy => (hf.of_le le_add_self).hasFDerivAt_av hK hw hs hy⟩,
      ih (hf.D le_rfl)⟩

end Fam

theorem avg_clm [CompleteSpace E] [CompleteSpace F]
    (hK : IsCompact K) (hw : ContinuousOn w K)
    {a : G → E} (ha : ContinuousOn a K) (L : E →L[ℝ] F) :
    L (avg μ K w a) = avg μ K w (fun g => L (a g)) := by
  unfold avg
  rw [← L.integral_comp_comm]
  · simp only [map_smul]
  · exact (hw.smul ha).integrableOn_compact hK

theorem avg_pair [CompleteSpace E] [CompleteSpace F]
    (hK : IsCompact K) (hw : ContinuousOn w K)
    {a : G → E} {b : G → F} (ha : ContinuousOn a K) (hb : ContinuousOn b K) :
    avg μ K w (fun g => (a g, b g)) = (avg μ K w a, avg μ K w b) :=
  Prod.ext (avg_clm hK hw (ha.prodMk hb) (ContinuousLinearMap.fst ℝ E F))
    (avg_clm hK hw (ha.prodMk hb) (ContinuousLinearMap.snd ℝ E F))

theorem Fam.jet_av [CompleteSpace F] (hf : Fam 1 K s f)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hs : IsOpen s) (hx : x ∈ s)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : F × (E →L[ℝ] F) →L[ℝ] Z) :
    L (avField μ K w f x, fderiv ℝ (avField μ K w f) x) =
      avg μ K w (fun g => L (f g x, fderiv ℝ (f g) x)) := by
  rw [(hf.hasFDerivAt_av hK hw hs hx).fderiv]
  have hd := (hf.D (n := 0) (by simp)).cont hx
  unfold avField
  rw [← avg_pair hK hw (hf.cont hx) hd]
  exact avg_clm hK hw ((hf.cont hx).prodMk hd) _

theorem dist_avg_le (hK : IsCompact K) (hw : ContinuousOn w K) (hw0 : ∀ g ∈ K, 0 ≤ w g)
    {a b : G → F} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    {c : ℝ} (h : ∀ g ∈ K, dist (a g) (b g) ≤ c) :
    dist (avg μ K w a) (avg μ K w b) ≤ avg μ K w (fun _ => c) := by
  unfold avg
  rw [dist_eq_norm_sub, ← integral_sub]
  swap; exact (hw.smul ha).integrableOn_compact hK
  swap; exact (hw.smul hb).integrableOn_compact hK
  apply norm_integral_le_of_norm_le
  · exact (hw.smul continuousOn_const).integrableOn_compact hK
  filter_upwards [ae_restrict_mem hK.measurableSet] with g hg
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 _ hg), ← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_left (h _ hg) (hw0 _ hg)

end

/-- A continuous peak on `K`, maximizing at `p`. -/
structure Peak (K : Set G) (p : G) where
  base : G → ℝ
  compact : IsCompact K
  interior_pt : p ∈ interior K
  cont : ContinuousOn base K
  nonneg : ∀ g ∈ K, 0 ≤ base g
  pos : 0 < base p
  max : ∀ g ∈ K, g ≠ p → base g < base p

namespace Peak

variable {p : G} (P : Peak K p)

/-- Normalized power kernel. -/
def kernel (μ : Measure G) (n : ℕ) (g : G) : ℝ :=
  (∫ g in K, P.base g ^ n ∂μ)⁻¹ * P.base g ^ n

theorem kernel_cont (μ : Measure G) (n : ℕ) : ContinuousOn (P.kernel μ n) K :=
  continuousOn_const.mul (P.cont.pow n)

variable [TopologicalSpace.MetrizableSpace G] [BorelSpace G]

theorem kernel_nonneg (μ : Measure G) (n : ℕ) (g) (hg : g ∈ K) :
    0 ≤ P.kernel μ n g :=
  mul_nonneg (inv_nonneg.mpr (setIntegral_nonneg P.compact.measurableSet
    fun _ h => pow_nonneg (P.nonneg _ h) _)) (pow_nonneg (P.nonneg _ hg) _)

variable [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] [CompleteSpace F]

theorem pointwise {a : G → F} (ha : ContinuousOn a K) :
    Tendsto (fun n => avg μ K (P.kernel μ n) a) atTop (𝓝 (a p)) := by
  simp_rw [avg, kernel, mul_smul, integral_smul]
  exact tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    P.compact P.cont P.max P.nonneg P.pos (subset_closure P.interior_pt) ha

theorem joint (hf : Fam m K s f) (hs : IsOpen s) (hx : x ∈ s) :
    Tendsto (fun z => avField μ K (P.kernel μ z.1) f z.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (f p x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho := hf.osc P.compact hx (half_pos (half_pos hε))
  have ht := Metric.tendsto_nhds.mp (P.pointwise (μ := μ) (hf.cont hx)) _ (half_pos hε)
  have hc := (P.pointwise (μ := μ) (a := fun _ => ε / 2 / 2) continuousOn_const).eventually
    (gt_mem_nhds (half_lt_self (half_pos hε)))
  filter_upwards [tendsto_snd.eventually ho, tendsto_snd.eventually (hs.eventually_mem hx),
    tendsto_fst.eventually ht, tendsto_fst.eventually hc] with z hz hy ht hc
  have h := dist_avg_le (μ := μ) P.compact (P.kernel_cont μ z.1) (P.kernel_nonneg _ _)
    (hf.cont hy) (hf.cont hx) hz
  exact (dist_triangle ..).trans_lt ((add_lt_add (h.trans_lt hc) ht).trans_eq (add_halves _))

theorem tendsto_av {m : ℕ} (hf : Fam m K s f) (hs : IsOpen s) (hx : x ∈ s) :
    TendsCAt m atTop (fun n => avField μ K (P.kernel μ n) f) (f p) x := by
  have hp := interior_subset P.interior_pt
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero]
    exact TendsCAt.zero (P.joint hf hs hx)
      ((tendsto_snd.eventually (hs.eventually_mem hx)).mono fun _ hy =>
        hf.continuousAt_av P.compact (P.kernel_cont _ _) hs hy)
      ((hs.eventually_mem hx).mono fun _ hy => (hf.contDiffAt hy hp).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ] at *
    have h1 : Fam 1 K s f := hf.of_le le_add_self
    refine TendsCAt.succ_of_hasFDerivAt (P.joint hf hs hx) ?_ ?_ (ih (hf.D le_rfl))
    · exact (tendsto_snd.eventually (hs.eventually_mem hx)).mono fun _ hy =>
        h1.hasFDerivAt_av P.compact (P.kernel_cont _ _) hs hy
    · exact (hs.eventually_mem hx).mono fun _ hy =>
        ((h1.contDiffAt hy hp).differentiableAt one_ne_zero).hasFDerivAt

end Peak

/-! ## Angular convolution -/

section Angular
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

theorem exists_rotPeak :
    Nonempty {P : Peak univ (1 : SO) // APoly 2 P.base} := by
  let d (g : SO) := ∑ i, (rotCoord g i - rotCoord 1 i) ^ 2
  have hd : APoly 2 d := IsPoly.sum fun i _ =>
    ((IsPoly.coord rotCoord i).sub (IsPoly.const _)).pow 2
  have d1 : d 1 = 0 := by simp [d]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hd.continuous rotCoord_continuous).continuousOn
  let c (g : SO) := M + 1 - d g
  have hc : APoly 2 c := (IsPoly.const _).sub hd
  have pos (g) : 0 < c g :=
    sub_pos.mpr (((le_abs_self _).trans (hM g trivial)).trans_lt (lt_add_one _))
  refine ⟨⟨⟨c, isCompact_univ, by simp, (hc.continuous rotCoord_continuous).continuousOn,
    fun g _ => (pos g).le, pos 1, ?_⟩, hc⟩⟩
  intro g _ h
  apply sub_lt_sub_left
  rw [d1]
  refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne ?_
  intro he
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he.symm
  exact h (Subtype.ext (Matrix.ext fun i j =>
    sub_eq_zero.mp (sq_eq_zero_iff.mp (this (i, j) (Finset.mem_univ _)))))

/-- Quadratic peak for the rotation action. -/
def rotPeak : Peak univ (1 : SO) :=
  (Classical.choice exists_rotPeak).1

theorem rotPeak_poly : APoly 2 rotPeak.base :=
  (Classical.choice exists_rotPeak).2

namespace FrameHaar

/-- Local scope for Borel measure on rotations. -/
scoped instance (priority := 1200) : MeasurableSpace SO := borel _

scoped instance : BorelSpace SO := ⟨rfl⟩

end FrameHaar

open scoped FrameHaar

/-- A convolution sample with angular momentum cutoff `2 * n`. For instance,
to approximate a function `f` on rotation frames use
`rotAvg n (fun g => f (g⁻¹ * h))` (`rotAvg_poly`). -/
def rotAvg (n : ℕ) (a : SO → F) : F :=
  avg haar univ (rotPeak.kernel haar n) a

theorem rotAvg_poly (n : ℕ) {a : SO → F} (ha : Continuous a) :
    APoly (n * 2) (fun h => rotAvg n (fun g => a (g⁻¹ * h))) := by
  let w := rotPeak.kernel haar n
  have hw : APoly (n * 2) w := (rotPeak_poly.pow n).const_mul _
  suffices hp : APoly (n * 2) (fun h => ∫ g, w (h * g) • a g⁻¹ ∂haar) by
    apply hp.congr
    intro h
    unfold rotAvg avg
    rw [setIntegral_univ]
    simpa [w] using
      integral_mul_left_eq_self (μ := haar) (fun g => w g • a (g⁻¹ * h)) h
  apply IsPoly.integral (a := fun g h => w (h * g) • a g⁻¹)
  · exact .of_forall fun g => (hw.rot_right g).smul_const _
  · exact fun h => (((hw.continuous rotCoord_continuous).comp
      (continuous_const.mul continuous_id)).smul (ha.comp continuous_inv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

section
variable [CompleteSpace F]

theorem rotAvg_tendsto {a : SO → F} (ha : Continuous a) :
    Tendsto (fun n => rotAvg n a) atTop (𝓝 (a 1)) :=
  rotPeak.pointwise ha.continuousOn

theorem Fam.tends_rotAvg {m : ℕ} {a : SO → E → F} (ha : Fam m univ s a)
    (hs : IsOpen s) (hx : x ∈ s) :
    TendsCAt m atTop (fun n y => rotAvg n (fun g => a g y)) (a 1) x :=
  rotPeak.tendsto_av ha hs hx

end

open Matrix

/-- Angular approximation in a Cartesian variable (no unit-length condition). -/
def cartAvg (n : ℕ) (a : E × V 3 → F) (p : E × V 3) : F :=
  rotAvg n (fun g => a (p.1, g⁻¹.val *ᵥ p.2))

variable {a : E × V 3 → F} {p : E × V 3}

theorem cartAvg_reg [CompleteSpace F] {m : ℕ}
    (ha : ∀ g : SO, ContDiffAt ℝ m a (p.1, g.val *ᵥ p.2)) :
    (∀ n, ContDiffAt ℝ m (cartAvg n a) p) ∧
      TendsCAt m atTop (fun n => cartAvg n a) a p := by
  have hz : Continuous (fun g : SO => g⁻¹.val) :=
    continuous_subtype_val.comp continuous_inv
  let u : (E × V 3) × Mat 3 3 → F := fun q => a (q.1.1, q.2 *ᵥ q.1.2)
  obtain ⟨s, hs, hp, hf⟩ := Fam.of_joint (u := u) (x := p) (m := m)
    isCompact_univ hz fun g _ =>
      (ha g⁻¹).comp (f := fun q : (E × V 3) × Mat 3 3 => (q.1.1, q.2 *ᵥ q.1.2)) _
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.matrix_mulVec contDiffAt_fst.snd))
  refine ⟨fun n => hf.contDiffAt_av isCompact_univ (rotPeak.kernel_cont _ n) hs hp, ?_⟩
  have eq : (fun y => u (y, (1:SO)⁻¹.val)) = a := by
    simp [u]
  have := hf.tends_rotAvg hs hp
  rw [eq] at this
  exact this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cartAvg_poly (n : ℕ)
    (ha : Continuous (fun g : SO => a (p.1, g.val *ᵥ p.2))) :
    APoly (n * 2) (fun g => cartAvg n a (p.1, g.val *ᵥ p.2)) := by
  simpa only [cartAvg, SO.val_mul, mulVec_mulVec] using rotAvg_poly n ha

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cartAvg_ang (n : ℕ) {x : E}
    (ha : Continuous (fun g => a (x, SO.ang g))) :
    APoly (n * 2) (fun g => cartAvg n a (x, SO.ang g)) := by
  simpa only [cartAvg, SO.ang_mul] using rotAvg_poly n ha

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cartAvg_zero (n : ℕ) (ha : ∀ g : SO, a (p.1, g.val *ᵥ p.2) = 0) :
    cartAvg n a p = 0 := by
  simp [cartAvg, rotAvg, avg, ha]

end Angular

/-! ## Temporal Fourier approximation

Apply to a twisted pair `u` at shift length `2π` (rescale the flow as
needed): set `f t x = R(-a * t) (u (shift t x))`, periodic in `t`.
Mode decomposition then uses the frequencies `a + k`.
-/

section Temporal

open Real

local notation "T" => Set.Icc (-π) π

/-- Identities of real-pair rotation. -/
structure Phase (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  R : ℝ → F →L[ℝ] F
  cont : Continuous R
  zero x : R 0 x = x
  add t s x : R (t + s) x = R t (R s x)
  period : Function.Periodic R (2 * π)
  cos t x : (2 * Real.cos t) • x = R (-t) x + R t x

/-- Time cutoff kernel generator. -/
def timePeak : Peak T 0 where
  base t := 2 + 2 * Real.cos t
  compact := isCompact_Icc
  interior_pt := by rw [interior_Icc]; exact ⟨neg_lt_zero.mpr pi_pos, pi_pos⟩
  cont := (continuous_const.add (continuous_const.mul continuous_cos)).continuousOn
  nonneg t _ := by linarith [neg_one_le_cos t]
  pos := by norm_num
  max t ht ht0 := by
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    rw [← Real.cos_abs t]
    exact Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨abs_nonneg _, abs_le.mpr ht⟩ (abs_pos.mpr ht0)

namespace Phase

variable (A : Phase F)

/-- Unnormalized projection. -/
def mode (k : ℤ) (a : ℝ → F) : F :=
  ∫ t in T, A.R (-k * t) (a t)

private theorem expand (n : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (k : α → ℤ), ∀ t x,
      (timePeak.base t ^ n) • x = ∑ i, A.R (-k i * t) x := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, fun _ => 0, by simp [A.zero]⟩
  | succ n ih =>
    obtain ⟨α, fin, k, h⟩ := ih
    refine ⟨(α ⊕ α) ⊕ (α ⊕ α), inferInstance, Sum.elim (Sum.elim k k)
      (Sum.elim (fun i => k i + 1) (fun i => k i - 1)), fun t x => ?_⟩
    rw [pow_succ', mul_smul, h]
    change (2 + 2 * Real.cos t) • _ = _
    rw [add_smul, two_smul, A.cos, _root_.map_sum, _root_.map_sum]
    simp only [← A.add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Int.cast_add, Int.cast_one, Int.cast_sub]
    simp_rw [show ∀ r : ℝ, -(r + 1) * t = -t + -r * t by intro; ring,
      show ∀ r : ℝ, -(r-1) * t = t + -r * t by intro; ring]

theorem avg_sum_mode (n : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (k : α → ℤ) (c : ℝ), ∀ a : ℝ → F, Continuous a →
      avg volume T (timePeak.kernel volume n) a = c • ∑ i, A.mode (k i) a := by
  obtain ⟨α, fin, k, h⟩ := A.expand n
  refine ⟨α, fin, k, (∫ t in T, timePeak.base t ^ n)⁻¹, fun a ha => ?_⟩
  simp_rw [avg, Peak.kernel, mul_smul, integral_smul, h]
  rw [integral_finsetSum]
  · rfl
  · intro i _
    exact ((A.cont.comp (continuous_const.mul continuous_id)).clm_apply ha).continuousOn.integrableOn_compact
      isCompact_Icc

private theorem shift_integral {u : ℝ → F} (hu : Function.Periodic u (2 * π)) (s : ℝ) :
    (∫ t in T, u (t + s)) = ∫ t in T, u t := by
  have hp : -π ≤ π := (neg_nonpos.mpr pi_pos.le).trans pi_pos.le
  have h := hu.intervalIntegral_add_eq (-π + s) (-π)
  rw [show -π + s + 2 * π = π + s by ring, show -π + 2 * π = π by ring] at h
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_comp_add_right] using h

theorem mode_shift [CompleteSpace F] (k : ℤ) (s ω : ℝ) {a b : ℝ → F} (ha : Continuous a)
    (hp : Function.Periodic a (2 * π)) (hb : ∀ t, b t = A.R (ω * s) (a (t + s))) :
    A.mode k b = A.R ((ω + k) * s) (A.mode k a) := by
  let u t := A.R (-k * t) (a t)
  have hu : Function.Periodic u (2 * π) := by
    intro t
    have hR := A.period.zsmul (-k)
    rw [zsmul_eq_mul, Int.cast_neg] at hR
    unfold u
    rw [hp, mul_add, hR]
  have hc : Continuous u := (A.cont.comp (continuous_const.mul continuous_id)).clm_apply ha
  change (∫ t in T, A.R (-k * t) (b t)) = A.R ((ω + k) * s) (∫ t in T, u t)
  rw [← shift_integral hu s, ← ContinuousLinearMap.integral_comp_comm]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only [u]
    rw [hb, ← A.add, ← A.add,
      show -(k:ℝ) * t + ω * s = (ω + k) * s + -k * (t + s) by ring]
  · exact (hc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc

end Phase

end Temporal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
