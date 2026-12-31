module

public import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Mode
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds
import OAI.Analysis.VectorCalculus.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Anchoring by velocity readings

The analytical centerpiece of the readings interface.

* Angular moments: orthogonality and how they scale for any potential velocity.
* Building the ball and shell readings.
* Normal equations, projection and consistency at different radii.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
open scoped NormEstimates.FastNormed FastVector SolidHarmonic.FastRealJet

/-! ## Angular moments of potential fields

The weighted reading against a homogeneous potential mode of velocity degree
`k` scales exactly by `t^k` for any potential field. This is a version of spherical
harmonic projection, but phrased entirely with smooth ball or shell weights,
so there is no surface measure or normalization of spherical harmonics.

Key observation: on potential fields, `v ↦ ∇(v(x)·x)` is symmetric for **any**
radial volume weight (just integrate by parts). This is a shifted Euler
operator, diagonalized by our homogeneous modes; we get both orthogonality
and a first-order ODE for the moments.
-/

namespace SolidHarmonic.HarmProof
open VJet

/-! ### Euler ODE -/

namespace Region

variable (r : Region)

theorem ode1 (k : ℤ) (f : ℝ → ℝ)
    (hf : ∀ t ∈ r.T, HasDerivAt (fun s => s * f s) ((k + 1) * f t) t)
    {t} (ht : t ∈ r.T) :
    f t = t ^ k * f 1 := by
  let g s := s ^ (-k - 1) * (s * f s)
  have hg (s) (hs : s ∈ r.T) : HasDerivAt g 0 s := by
    have h := (r.pos hs).ne'
    refine ((hasDerivAt_zpow (-k - 1) s (.inl h)).mul (hf s hs)).congr_deriv ?_
    rw [zpow_sub₀ h, zpow_one]
    push_cast
    field_simp
    ring
  have hz := r.convex_T.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun s hs => (hg s hs).hasDerivWithinAt)
    (fun _ _ => by simp) r.one_T ht
  have h := (r.pos ht).ne'
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hz
  simp only [g, one_zpow, one_mul, zpow_sub₀ h, zpow_neg, zpow_one] at hz
  rw [← hz]
  field_simp

theorem weighted_congr {f g : R3 → ℝ} (h : ∀ x ∈ r.K, f x = g x) :
    (∫ x, r.weight x * f x) = ∫ x, r.weight x * g x := by
  congr 1
  funext x
  by_cases hx : r.weight x = 0
  · simp [hx]
  · rw [h x (r.subset_K hx)]

variable {v w : R3 → R3}

/-- Euler + 1 on potential fields. -/
def Q (v : R3 → R3) := grad (radialOf v)

theorem green (hv : IsPotentialOn v r.K) (hw : IsPotentialOn w r.K) :
    -r.pair (Q v) w = ∫ x, dot (grad r.weight x) (radialOf v x • w x) := by
  have hc x hx : ContDiffAt ℝ 1 (radialOf v) x :=
    contDiffAt_dot ((hv x hx).cd2.of_le (by decide)) contDiffAt_id
  rw [integral_grad_dot (r.smooth.of_le (by simp)) r.compact
    (fun x hx => (hc x hx).fun_smul ((hw x hx).cd2.of_le (by decide))), neg_inj]
  apply r.weighted_congr
  intro x hx
  rw [coordDivergence_smul ((hc x hx).differentiableAt one_ne_zero)
    ((hw x hx).cd2.differentiableAt (by decide)), (hw x hx).coordDivergence_zero,
    mul_zero, advect_eq_dot, dot_eq_inner]
  simp [Q, real_inner_comm]

theorem symmetric (hv : IsPotentialOn v r.K) (hw : IsPotentialOn w r.K) :
    r.pair (Q v) w = r.pair (Q w) v := by
  rw [← neg_inj, r.green hv hw, r.green hw hv]
  obtain ⟨u, hu, he⟩ := r.radial
  rw [he]
  congr 1
  funext x
  rw [grad_radial_sq (hu.differentiable (by simp) _).hasDerivAt]
  simp [dot_smul_left, dot_smul_right, radialOf, dot_comm x]
  ring

variable [HarmTheory] {i : ℕ}

theorem eigen (m : Solid (i + 1)) (v) :
    r.pair (Q (r.wave m)) v = (r.deg i + 1 : ℝ) * r.pair (r.wave m) v := by
  rw [← pair_smul]
  apply r.weighted_congr
  intro x hx
  rw [Q, Pi.smul_apply, r.radial_wave m (r.wave_pot m x hx)]

theorem orthogonal {l} (m : Solid (i + 1)) (n : Solid (l + 1)) (h : i ≠ l) :
    r.pair (r.wave m) (r.wave n) = 0 := by
  have he := r.symmetric (r.wave_pot m) (r.wave_pot n)
  rw [eigen, eigen, r.pair_comm (r.wave n)] at he
  by_contra hz
  exact h (r.deg_injective (by exact_mod_cast add_right_cancel (mul_right_cancel₀ hz he)))

variable {t : ℝ}

theorem Q_dilate {x} (hv : IsPotentialAt v (t • x)) :
    Q (fun x => v (t • x)) x = Q v (t • x) := by
  rw [Q, Q, radial_grad hv.comp_smul, radial_grad hv, fderiv_comp_smul, map_smul]
  rfl

omit [HarmTheory] in
theorem pair_K (v w) : r.pair v w = ∫ x in r.K, r.weight x * ⟪v x, w x⟫ :=
  (r.supp_smul _).integral_eq

theorem pair_deriv (hv : ∀ x ∈ r.K, IsPotentialAt v (t • x)) (hw : IsPotentialOn w r.K) :
    HasDerivAt (fun s => s * r.pair (fun x => v (s • x)) w)
      (r.pair (Q (fun x => v (t • x))) w) t := by
  simp only [← pair_smul]
  simp only [pair_K]
  apply JointC.integral_hasDerivAt volume _ r.compact
  · intro x hx
    have hd := (radial_ray (hv x hx)).inner ℝ (hasDerivAt_const t (w x))
    rw [Q_dilate (hv x hx)]
    simpa using! hd.const_mul (r.weight x)
  · intro x hx
    exact ((r.smooth.of_le (by simp)).comp contDiff_fst).contDiffAt.mul
      ((contDiffAt_snd.smul ((hv x hx).contDiffAt.comp (x, t)
        (contDiffAt_snd.smul contDiffAt_fst))).inner ℝ
        ((hw x hx).contDiffAt.comp (x, t) contDiffAt_fst))

theorem pair_scale (hv : ∀ t ∈ r.T, ∀ x ∈ r.K, IsPotentialAt v (t • x))
    (m : Solid (i + 1)) (ht : t ∈ r.T) :
    r.pair (fun x => v (t • x)) (r.wave m) = t ^ r.deg i * r.pair v (r.wave m) := by
  conv_rhs => arg 2; rw [show v = fun x => v ((1 : ℝ) • x) by simp]
  refine r.ode1 _ (fun t => r.pair (fun x => v (t • x)) (r.wave m)) ?_ ht
  intro s hs
  have hw := r.wave_pot m
  refine (r.pair_deriv (hv s hs) hw).congr_deriv ?_
  rw [r.symmetric (fun _ hx => (hv s hs _ hx).comp_smul) hw, eigen, pair_comm]

end Region
end SolidHarmonic.HarmProof

/-! ## The readings and their basic properties -/

/-! ### The point tests in the central reading -/

namespace SolidHarmonic.VJet

local notation "D" => (R3 →L[ℝ] R3)

def lowRaw : (i : ℕ) → (R3 × D) →L[ℝ] (R3 [×i]→L[ℝ] R3)
  | 0 => (continuousMultilinearCurryFin0 ℝ R3
    R3).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (.fst ℝ _ _)
  | 1 => (continuousMultilinearCurryFin1 ℝ R3
    R3).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (.snd ℝ _ _)
  | _ => 0

theorem lowRaw_eq {i : ℕ} (hi : i ≤ 1) (v : R3 → R3) (p) :
    lowRaw i (v p, fderiv ℝ v p) = iteratedFDeriv ℝ i v p := by
  interval_cases i
  · rfl
  · ext1
    simp [lowRaw]

/-- Replace degrees zero and one by central point tests. -/
def centerAdjust (d : ℕ) (c : Bool) : (R3 × D) × VJet d →L[ℝ] VJet d :=
  .pi fun i =>
    if c ∧ i.1 ≤ 1 then
      ((Solid.fromVelocity i.1).comp (lowRaw i.1)).comp (.fst ℝ _ _)
    else (ContinuousLinearMap.proj i).comp (.snd ℝ _ _)

theorem centerAdjust_apply (d c) (p) (i : Fin (d + 1)) :
    centerAdjust d c p i =
      if c ∧ i.1 ≤ 1 then Solid.fromVelocity i.1 (lowRaw i.1 p.1) else p.2 i := by
  simp only [centerAdjust, ContinuousLinearMap.pi_apply]
  split <;> rfl

theorem read_eq (d c) (v) :
    read d c v = centerAdjust d c ((v 0, fderiv ℝ v 0), fit d v) := by
  funext i
  cases c
  · simp [read, centerAdjust_apply]
  · by_cases hi : i.1 ≤ 1
    · simp [read, taylor, centerAdjust_apply, hi, lowRaw_eq hi]
    · simp [read, centerAdjust_apply, hi]

end SolidHarmonic.VJet

/-! ### Reading kernels, continuity and bounds -/

@[expose] public section

namespace SolidHarmonic.HarmProof
open VJet

namespace Region

def kernel : Region → (d : ℕ) → R3 → R3 →L[ℝ] VJet d
  | ball => fitKernel
  | shell => outKernel

variable (r : Region)

def probe (i) := Gram.probe r.weight (r.mode i)

/-- Single-degree Gram block. -/
def gram (i) := Gram.op r.weight (r.mode i)

theorem probe_apply (i) (x y) (m) :
    r.probe i x y m = r.weight x * ⟪y, r.wave m x⟫ := by
  rw [real_inner_comm]
  rfl

theorem kernel_apply (d x y) (i) :
    r.kernel d x y i = (r.gram i.1).inverse (r.probe i.1 x y) := by
  cases r <;> rfl

theorem probe_supp (i) : r.Supp (r.probe i) := by
  intro x hx
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousLinearMap.ext
  intro m
  simp [probe_apply, hx]

theorem kernel_supp (d) : r.Supp (r.kernel d) := by
  intro x hx
  apply ContinuousLinearMap.ext
  intro y
  funext i
  simp [kernel_apply, r.probe_supp _ x hx]

theorem probe_smooth [HarmTheory] (i) : ContDiff ℝ ∞ (r.probe i) := by
  refine contDiff_clm_apply_iff.mpr fun y => contDiff_clm_apply_iff.mpr fun m => ?_
  simp only [probe_apply]
  exact (r.supp_smul _).smooth (fun x hx =>
    r.smooth.contDiffAt.mul (contDiffAt_const.inner ℝ (r.wave_pot m _ hx).contDiffAt))

theorem kernel_smooth [HarmTheory] (d) : ContDiff ℝ ∞ (r.kernel d) := by
  refine contDiff_clm_apply_iff.mpr fun y => contDiff_pi.mpr fun i => ?_
  simp only [kernel_apply]
  exact (r.gram i.1).inverse.contDiff.comp ((r.probe_smooth i.1).clm_apply contDiff_const)

end Region

private abbrev B := Region.ball
private abbrev S := Region.shell

public theorem outKernel_supp (d) : Region.shell.Supp (outKernel d) :=
  S.kernel_supp d

theorem kernels [HarmTheory] : Kernels where
  contDiff_fitKernel := B.kernel_smooth
  contDiff_outKernel := S.kernel_smooth
  fitKernel_zero d _ hx := B.kernel_supp d _ (Region.ball_zero hx)
  outKernel_zero d _ hx := S.kernel_supp d _ (Region.shell_zero hx)

namespace Region

variable (r : Region)

def coeff (d : ℕ) (v : R3 → R3) : VJet d :=
  ∫ x, r.kernel d x (v x)

theorem coeff_supp (d) (v : R3 → R3) : r.Supp (fun x => r.kernel d x (v x)) :=
  fun x hx => by simp [r.kernel_supp d x hx]

variable {v w : R3 → R3}

theorem coeff_smul (d) (c : ℝ) (v) : r.coeff d (c • v) = c • r.coeff d v := by
  simp [coeff, integral_smul]

theorem coeff_congr (d) (h : EqOn v w r.K) : r.coeff d v = r.coeff d w := by
  unfold coeff
  congr 1
  funext x
  by_cases hx : x ∈ r.K
  · rw [h hx]
  · simp [(r.kernel_supp d).off hx]

variable [HarmTheory]

theorem coeff_int (d) (hv : ContinuousOn v r.K) : Integrable (fun x => r.kernel d x (v x)) :=
  (r.coeff_supp d v).integrable ((r.kernel_smooth d).continuous.continuousOn.clm_apply hv)

theorem coeff_add (d) (hv : ContinuousOn v r.K) (hw : ContinuousOn w r.K) :
    r.coeff d (v + w) = r.coeff d v + r.coeff d w := by
  simp only [coeff, Pi.add_apply, map_add]
  exact integral_add (r.coeff_int d hv) (r.coeff_int d hw)

theorem coeff_cont (d) {X : Type} [TopologicalSpace X] {s : Set X} {v : X → R3 → R3}
    (hv : ContinuousOn (Function.uncurry v) (s ×ˢ r.K)) :
    ContinuousOn (fun t => r.coeff d (v t)) s :=
  (continuousOn_compact_integral (I := s) (μ := volume) (g := fun x t => r.kernel d x (v t x))
    r.compact (((r.kernel_smooth d).continuous.comp continuous_fst).continuousOn.clm_apply
      (hv.comp (continuousOn_snd.prodMk continuousOn_fst) (fun _ h => ⟨h.2, h.1⟩)))).congr
    (fun _ _ => (r.coeff_supp _ _).integral_eq)

theorem coeff_bound (d) : ∃ C : ℝ, 0 < C ∧ ∀ {v : R3 → R3} {A : ℝ},
    (∀ x ∈ r.K, ‖v x‖ ≤ A) → ‖r.coeff d v‖ ≤ C * A := by
  obtain ⟨M, hM⟩ := r.compact.exists_bound_of_continuousOn
    (r.kernel_smooth d).continuous.continuousOn
  refine ⟨max 1 (M * volume.real r.K), by positivity, ?_⟩
  intro v A hv
  obtain ⟨x, hx⟩ := r.nonempty_K
  have hA : 0 ≤ A := (norm_nonneg _).trans (hv x hx)
  calc
    _ ≤ (M * A) * volume.real r.K := (r.coeff_supp d v).norm_le fun y hy =>
      ((r.kernel d y).le_opNorm _).trans (mul_le_mul (hM y hy) (hv y hy) (norm_nonneg _)
        ((norm_nonneg _).trans (hM y hy)))
    _ = (M * volume.real r.K) * A := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hA

end Region

private theorem center_mem : (0 : R3) ∈ closedBall (0 : R3) 1 := by simp

private theorem fit_congr' (d) {v w} (h : EqOn v w (closedBall 0 1)) : fit d v = fit d w :=
  B.coeff_congr d (h.mono Region.ball_subset)

private theorem fit_smul' (d) (a : ℝ) (v) : fit d (a • v) = a • fit d v :=
  B.coeff_smul d a v

variable [HarmTheory]

private theorem fit_add' (d) {v w} (hv : ContinuousOn v (closedBall 0 1))
    (hw : ContinuousOn w (closedBall 0 1)) : fit d (v + w) = fit d v + fit d w :=
  B.coeff_add d (hv.mono Region.ball_subset) (hw.mono Region.ball_subset)

private theorem read_bound (d) : ∃ C, ReadBound d C := by
  obtain ⟨F, hF, hfit⟩ := B.coeff_bound d
  obtain ⟨G, hG, hout⟩ := S.coeff_bound d
  obtain ⟨M, hM⟩ := (finite_range (fun c => ‖centerAdjust d c‖)).bddAbove
  let N := M * max 1 F
  let C := max (max F G) N
  have hF' : F ≤ C := le_max_of_le_left (le_max_left _ _)
  have hG' : G ≤ C := le_max_of_le_left (le_max_right _ _)
  refine ⟨C, hF.trans_le hF', ?_, ?_, ?_⟩
  · intro v A h
    have hA := (norm_nonneg _).trans (h _ center_mem)
    exact (hfit (fun _ hx => h _ (Region.ball_subset hx))).trans
      (mul_le_mul_of_nonneg_right hF' hA)
  · intro v A h
    obtain ⟨x, hx⟩ := S.nonempty_K
    have hA := (norm_nonneg _).trans (h _ (Region.shell_subset hx))
    exact (hout (fun _ hy => h _ (Region.shell_subset hy))).trans
      (mul_le_mul_of_nonneg_right hG' hA)
  · intro c v A h h'
    have hA := (norm_nonneg _).trans h'
    have hc : ‖centerAdjust d c‖ ≤ M := hM ⟨c, rfl⟩
    have hp : ‖(v 0, fderiv ℝ v 0)‖ ≤ A :=
      max_le (h _ center_mem) h'
    have hj : ‖fit d v‖ ≤ F * A := hfit fun _ hx => h _ (Region.ball_subset hx)
    rw [read_eq]
    apply ((centerAdjust d c).le_opNorm _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (max F G) N) hA)
    rw [show N = M * max 1 F from rfl, mul_assoc, max_mul_of_nonneg _ _ hA, one_mul]
    exact mul_le_mul hc (max_le_max hp hj) (norm_nonneg _) ((norm_nonneg (centerAdjust d c)).trans hc)

private theorem fit_cont (d) {T : Type} [TopologicalSpace T] {s : Set T} {v : T → R3 → R3}
    (hv : ContinuousOn (Function.uncurry v) (s ×ˢ closedBall 0 1)) :
    ContinuousOn (fun t => fit d (v t)) s :=
  B.coeff_cont d (hv.mono (prod_mono_right Region.ball_subset))

theorem reading : Reading where
  readBound d := Classical.epsilon_spec (read_bound d)
  fit_congr := fit_congr'
  fit_smul := fit_smul'
  fit_add := fit_add'
  readOut_congr d _ _ h := S.coeff_congr d (h.mono Region.shell_subset)
  readOut_smul := S.coeff_smul
  readOut_add d _ _ hv hw :=
    S.coeff_add d (hv.mono Region.shell_subset) (hw.mono Region.shell_subset)
  read_congr d c v w h := by
    have he : v =ᶠ[𝓝 0] w := mem_of_superset (closedBall_mem_nhds _ zero_lt_one) h
    rw [read_eq, read_eq, h center_mem, he.fderiv_eq, fit_congr' d h]
  read_smul d c a v := by
    rw [read_eq, read_eq, Pi.smul_apply, fderiv_const_smul_field, fit_smul', ← map_smul]
    rfl
  read_add d c v w hv hw hv' hw' := by
    rw [read_eq, read_eq, read_eq, Pi.add_apply, fderiv_add hv' hw', fit_add' d hv hw, ← map_add]
    rfl
  continuousOn_fit := fit_cont
  continuousOn_readOut d _ _ _ _ hv :=
    S.coeff_cont d (hv.mono (prod_mono_right Region.shell_subset))
  continuousOn_read d c _ _ s v hv hv' := by
    simp only [read_eq]
    have hc : ContinuousOn (fun t => v t 0) s :=
      hv.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, center_mem⟩)
    exact (centerAdjust d c).continuous.comp_continuousOn
      ((hc.prodMk hv').prodMk (fit_cont d hv))

/-! ### The Gram blocks -/

omit [HarmTheory] in
theorem dual_invertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E →L[ℝ] ℝ) (h : Function.Injective L) : L.IsInvertible := by
  let e := (Module.finBasis ℝ E).toDualEquiv.trans LinearMap.toContinuousLinearMap
  exact ⟨(L.toLinearMap.linearEquivOfInjective h e.finrank_eq).toContinuousLinearEquiv, rfl⟩

namespace Region

variable (r : Region)

theorem gram_apply (i) (m n) :
    r.gram i m n = r.pair (r.wave m) (r.wave n) := by
  let F (x) : Solid (i + 1) →L[ℝ] Solid (i + 1) →L[ℝ] ℝ := (r.probe i x).comp (r.mode i x)
  have h : r.Supp F := fun x hx => by simp [F, r.probe_supp i x hx]
  have hc : ContinuousOn F r.K :=
    (r.probe_smooth i).continuous.continuousOn.clm_comp (r.mode_cont i)
  have hi := Supp.integrable (r := r) (f := F) h hc
  change (∫ x, F x) m n = _
  rw [ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap m), pair]
  exact integral_congr_ae (Eventually.of_forall fun x => r.probe_apply i x _ n)

theorem gram_injective (i) : Function.Injective (r.gram i) := by
  intro m n h
  rw [← sub_eq_zero]
  apply r.pair_wave_faithful
  rw [← gram_apply, map_sub (r.gram i), h, sub_self]
  rfl

theorem gram_invertible (i) : (r.gram i).IsInvertible :=
  dual_invertible _ (r.gram_injective i)

theorem coeff_normal (d) {v} (hv : ContinuousOn v r.K) (i) (m) :
    r.gram i.1 (r.coeff d v i) m = r.pair v (r.wave m) := by
  let L : VJet d →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ m).comp ((r.gram i.1).comp (.proj i))
  refine (L.integral_comp_comm (r.coeff_int d hv)).symm.trans ?_
  rw [pair]
  congr 1
  funext x
  change r.gram i.1 (r.kernel d x (v x) i) m = _
  rw [kernel_apply, (r.gram_invertible i.1).self_apply_inverse, probe_apply]

/-- Blockwise normal equations. No assumption on cross terms yet;
orthogonality will let us view the reading as a joint projection. -/
theorem coeff_iff (d) {v} (hv : ContinuousOn v r.K) (j) :
    r.coeff d v = j ↔ ∀ (i : Fin (d + 1)) (m : Solid (i.1 + 1)),
      r.pair v (r.wave m) = r.pair (r.wave (j i)) (r.wave m) := by
  constructor
  · rintro rfl i m
    exact (r.coeff_normal d hv i m).symm.trans (r.gram_apply _ _ _)
  · intro h
    funext i
    apply r.gram_injective
    apply ContinuousLinearMap.ext
    intro m
    rw [r.coeff_normal d hv, gram_apply]
    exact h i m

end Region
end SolidHarmonic.HarmProof

end

/-! ## Normal equations and the expansions -/

namespace SolidHarmonic.HarmProof
open VJet

namespace Region

variable [HarmTheory] (r : Region) {d : ℕ}

theorem pair_field_cut (j : VJet d) {e} (i : Fin (e + 1)) (m : Solid (i.1 + 1)) :
    r.pair (r.field j) (r.wave m) = r.pair (r.wave (cut e j i)) (r.wave m) := by
  rw [r.pair_field j (r.wave_cont m), cut_apply]
  split
  next hi =>
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    exact fun _ _ h => r.orthogonal _ _ (fun he => h (Fin.ext he))
  next hi =>
    rw [Finset.sum_eq_zero (fun k _ => r.orthogonal (j k) m (by omega))]
    simp [pair, wave]

theorem coeff_field (j : VJet d) (e) : r.coeff e (r.field j) = cut e j :=
  (r.coeff_iff e (r.field_cont j) _).mpr (r.pair_field_cut j)

theorem coeff_field_self (j : VJet d) : r.coeff d (r.field j) = j := by
  rw [coeff_field, cut_self]

variable {v : R3 → R3}

theorem fit_iff (hv : ContinuousOn v r.K) (j : VJet d) :
    r.coeff d v = j ↔ ∀ k : VJet d, r.pair (v - r.field j) (r.field k) = 0 := by
  rw [r.coeff_iff d hv]
  have he (i : Fin (d + 1)) (m : Solid (i.1 + 1)) :
      r.pair v (r.wave m) = r.pair (r.wave (j i)) (r.wave m) ↔
        r.pair (v - r.field j) (r.wave m) = 0 := by
    rw [r.pair_sub hv (r.field_cont j) (r.wave_cont m), r.pair_field_cut j i, cut_self,
      sub_eq_zero]
  constructor
  · intro h k
    rw [pair_comm, r.pair_field k (hv.sub (r.field_cont j))]
    apply Finset.sum_eq_zero
    intro i _
    rw [pair_comm]
    exact (he i _).mp (h i _)
  · intro h i m
    apply (he i m).mpr
    simpa only [r.field_single i m] using h (Pi.single i m)

/-- The potential-flow hypothesis holds at every point visited
in the scale ODE. -/
def Scalable (v : R3 → R3) := ∀ t ∈ r.T, ∀ x ∈ r.K, IsPotentialAt v (t • x)

theorem Scalable.cont_dil {r} (hv : Scalable r v) {t} (ht : t ∈ r.T) :
    ContinuousOn (fun x => v (t • x)) r.K :=
  fun x hx => (hv t ht x hx).comp_smul.cd2.continuousAt.continuousWithinAt

theorem Scalable.cont {r} (hv : Scalable r v) : ContinuousOn v r.K := by
  simpa using hv.cont_dil r.one_T

theorem scale_coeff (hv : r.Scalable v) {t} (ht : t ∈ r.T) (i : Fin (d + 1)) :
    r.coeff d (fun x => v (t • x)) i = t ^ r.deg i • r.coeff d v i := by
  apply r.gram_injective
  rw [map_smul]
  apply ContinuousLinearMap.ext
  intro m
  rw [r.coeff_normal d (hv.cont_dil ht), r.pair_scale hv m ht,
    smul_apply, r.coeff_normal d hv.cont]
  rfl

theorem field_scalable (j : VJet d) : r.Scalable (r.field j) := by
  intro t ht x hx
  cases r
  · exact j.pot_eval _
  · exact j.pot_outer (smul_ne_zero (shell.pos ht).ne' (shell_ne_zero hx))

omit [HarmTheory] in
theorem pow_last {t} (ht : t ∈ r.T) (i : Fin (d + 1)) : t ^ r.deg d ≤ t ^ r.deg i := by
  cases r
  · simp only [deg, zpow_natCast]
    exact pow_le_pow_of_le_one ht.1.le ht.2 (Nat.le_of_lt_succ i.isLt)
  · apply zpow_le_zpow_right₀ ht
    simp [deg]
    omega

/-- If we know an expansion with a remainder little-o of the last
radial power uniformly on rescaled shells (or balls), then the
scale law pins down every coefficient of the reading. -/
theorem expansion (hv : r.Scalable v) (j : VJet d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t ∈ r.T, ∀ x ∈ r.K,
      ‖v (t • x) - r.field j (t • x)‖ ≤ ε * t ^ r.deg d) :
    r.coeff d v = j := by
  let w := v - r.field j
  have hw : r.Scalable w :=
    fun _ ht _ hx => (hv _ ht _ hx).sub (r.field_scalable j _ ht _ hx)
  rw [show v = w + r.field j from (sub_add_cancel _ _).symm,
    r.coeff_add d hw.cont (r.field_cont j), coeff_field_self, add_eq_right]
  obtain ⟨C, hC, hb⟩ := r.coeff_bound d
  funext i
  change r.coeff d w i = 0
  rw [← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨t, ht, he⟩ := h (ε / C) (by positivity)
  have hz : ‖r.coeff d (fun x => w (t • x))‖ ≤ ε * t ^ r.deg d := by
    convert hb (v := fun x => w (t • x)) he using 1
    rw [← mul_assoc, mul_comm C (_ / _), div_mul_cancel₀ ε hC.ne']
  have hh := (norm_le_pi_norm _ i).trans hz
  have hp := zpow_pos (r.pos ht) (r.deg i)
  rw [r.scale_coeff hw ht, norm_smul, Real.norm_of_nonneg hp.le, mul_comm ε] at hh
  exact le_of_mul_le_mul_left
    (hh.trans (mul_le_mul_of_nonneg_right (r.pow_last ht i) hε.le)) hp

end Region

variable [HarmTheory]

/-! ### Expansion on a ball -/

variable {p : R3} {r : ℝ} {v : R3 → R3}

theorem pot_ball (hr : 0 < r) (hv : IsPotentialOn v (ball p r)) :
    IsPotentialOn (fun x => v (p + r • x)) (ball 0 1) := by
  intro x hx
  apply IsPotentialAt.rescale (hv _ _)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hx)

public theorem fit_rescale_small (d) (hr : 0 < r)
    (hv : IsPotentialOn v (closedBall p (r * (3 / 4)))) :
    fit d (fun x => v (p + r • x)) = scale r (taylor d v p) := by
  apply B.expansion
  · intro t ht x hx
    apply (hv _ _).rescale
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (B.pos ht).le]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      (Region.ball_bound hx)) hr.le
  intro ε hε
  have hp := hv _ (mem_closedBall_self (by positivity))
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp ((velocity_little d hp).def
    (show 0 < ε / r ^ d by positivity))
  obtain ⟨t, ht, ht'⟩ := exists_between (show 0 < min 1 (δ / r) by positivity)
  obtain ⟨h1, h2⟩ := lt_min_iff.mp ht'
  refine ⟨t, ⟨ht, h1.le⟩, fun x hx => ?_⟩
  have hs : ‖r • t • x‖ ≤ r * t := by
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Region.ball_small hx).le
  change ‖_ - (scale r (taylor d v p)).eval _‖ ≤ ε * t ^ (d : ℤ)
  rw [eval_scale, zpow_natCast]
  apply (he (mem_ball_zero_iff.mpr (hs.trans_lt ((lt_div_iff₀' hr).mp h2)))).trans
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀' (by positivity), mul_left_comm (r ^ d), ← mul_pow]
  gcongr

theorem fit_rescale (d) (hr : 0 < r) (hv : IsPotentialOn v (ball p r)) :
    fit d (fun x => v (p + r • x)) = scale r (taylor d v p) :=
  fit_rescale_small d hr
    (fun x hx => hv x (closedBall_subset_ball (by linarith : r * (3 / 4) < r) hx))

public theorem fit_taylor_small (d) (hv : IsPotentialOn v (closedBall 0 (3 / 4))) :
    fit d v = taylor d v 0 := by
  simpa using fit_rescale_small (p := 0) (v := v) d zero_lt_one (by simpa using hv)

theorem fit_local (d) (hv : IsPotentialOn v (ball 0 1)) : fit d v = taylor d v 0 := by
  simpa using fit_rescale d zero_lt_one hv

/-! ### Exterior expansion criterion -/

omit [HarmTheory] in
theorem shell_norm {t} (ht : t ∈ S.T) {x} (hx : x ∈ S.K) : t < ‖t • x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (S.pos ht).le]
  exact lt_mul_of_one_lt_right (S.pos ht) (Region.shell_bounds hx).1

theorem scalable_shell (hr : 0 < r) (hv : IsPotentialOn v {x | r < ‖x‖}) :
    S.Scalable (fun x => v (r • x)) := by
  intro t ht x hx
  apply IsPotentialAt.comp_smul
  apply hv
  change r < _
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact lt_mul_of_one_lt_right hr (lt_of_le_of_lt ht (shell_norm ht hx))

/-! ### Conclusion -/

theorem projection : Projection where
  fit_iff hv := B.fit_iff (hv.mono Region.ball_subset)
  readOut_iff hv := S.fit_iff (hv.mono Region.shell_subset)
  fit_eval := B.coeff_field
  readOut_outer := S.coeff_field
  fit_taylor d _ := fit_local d
  read_rescale d c _ _ _ hr hv := by
    rw [← fit_rescale d hr hv]
    cases c
    · rfl
    · funext i
      simp [read_true, fit_local d (pot_ball hr hv)]
  outAt_scale d v r R hr hR hv := by
    funext i
    have ht : R / r ∈ S.T := (one_le_div hr).mpr hR
    have h := S.scale_coeff (scalable_shell hr hv) ht i
    simp only [smul_smul, mul_div_cancel₀ _ hr.ne'] at h
    rw [show S.deg i.1 = -((i.1 + 3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow] at h
    exact h
  readOut_of_expansion := by
    intro d v hv j h
    apply S.expansion (fun _ ht _ hx => hv _ (lt_of_le_of_lt ht (shell_norm ht hx))) j
    intro ε hε
    obtain ⟨M, _, he⟩ := hasBasis_cobounded_norm.eventually_iff.mp (h.def hε)
    let t := max 1 M
    have ht : t ∈ S.T := le_max_left 1 M
    refine ⟨t, ht, fun x hx => ?_⟩
    apply (he ((le_max_right ..).trans (shell_norm ht hx).le)).trans
    rw [Real.norm_of_nonneg (by positivity),
      show S.deg d = -((d + 3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (S.pos ht) (shell_norm ht hx).le) _) hε.le

end SolidHarmonic.HarmProof

namespace SolidHarmonic.HarmProof

public theorem frame [HarmTheory] : HarmFrame where
  kernels := kernels
  reading := reading
  projection := projection
  filling := Fill.filling

end SolidHarmonic.HarmProof

end

end OAI.Analysis.Harmonic
