module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Polar
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs

/-!
# Harmonic estimates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

theorem integral_harmonic_closedBall_proof {f : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall z r)) :
    (∫ w in closedBall z r, f w) = π * r^2 * f z := by
  rw [(polar_closedBall (hf.continuousOn.integrableOn_compact (isCompact_closedBall ..))).1,
    ← polar_area hr.le]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  suffices circleAverage f z s = f z from congrArg (_ * ·) this
  apply _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  exact hf.mono (closedBall_subset_closedBall (by rw [abs_of_pos hs.1]; exact hs.2))

theorem abs_harmonic_le_proof {f : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall z r)) :
    |f z| ≤ (∫ w in closedBall z r, |f w|) / (π * r^2) := by
  have hp : 0 < π * r^2 := by positivity
  rw [le_div_iff₀' hp]
  simpa only [integral_harmonic_closedBall_proof hr hf, abs_mul, abs_of_pos hp] using
    (abs_integral_le_integral_abs (f := f) (μ := volume.restrict (closedBall z r)))

variable {f : ℂ → ℝ} {z : ℂ} {r : ℝ} {g : ℂ → ℂ}

/-- Centered Borel–Carathéodory at half-radius. -/
private theorem borel_half (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball z r))
    (hb : ∀ w ∈ ball z r, |(g w).re| ≤ M) {w : ℂ} (hw : w ∈ sphere z (r/2)) :
    ‖g w - g z‖ ≤ 4 * M := by
  let h := fun u => g (u + z) - g z
  have hm : MapsTo (· + z) (ball 0 r) (ball z r) := by
    intro u hu
    simpa [mem_ball, dist_eq_norm] using hu
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    (hg.comp (by fun_prop) hm).sub_const _
  have he : ‖w - z‖ = r/2 := by rwa [← dist_eq_norm, ← mem_sphere]
  have hh : w - z ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right, he]
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb' : MapsTo h (ball 0 r) {v | v.re ≤ 2*M + ε/2} := by
    intro u hu
    simp only [_root_.Set.mem_ofPred, h, Complex.sub_re]
    linarith [(abs_le.mp (hb _ (hm hu))).2, (abs_le.mp (hb z (mem_ball_self hr))).1]
  have h1 := Complex.borelCaratheodory_zero (by positivity) hd hb' hr hh (by simp [h])
  rw [he, show h (w-z) = g w - g z by simp [h], show r - r/2 = r/2 by ring] at h1
  exact h1.trans_eq (by field_simp; ring)

theorem harmonic_iterated_bound {k : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall z r)) (hg : AnalyticOnNhd ℂ g (ball z r))
    (he : EqOn (fun w => (g w).re) f (ball z r)) :
    ‖iteratedDeriv k g z‖ ≤ (16 * k.factorial * 4 ^ k / π) / r ^ (k+2) *
      ∫ w in closedBall z r, |f w| := by
  let M := (∫ w in closedBall z r, |f w|) / (π * (r/2)^2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hs : ball z (r/2) ⊆ ball z r := ball_subset_ball (by linarith)
  have hb : ∀ w ∈ ball z (r/2), |(g w).re| ≤ M := by
    intro w hw
    have hi : closedBall w (r/2) ⊆ closedBall z r :=
      closedBall_subset_closedBall' (by linarith [mem_ball.mp hw])
    rw [show (g w).re = f w from he (hs hw)]
    refine (abs_harmonic_le_proof (by positivity) (hf.mono hi)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact setIntegral_mono_set
      (hf.continuousOn.abs.integrableOn_compact (isCompact_closedBall ..))
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hi hx)
  let h := fun w => g w - g z
  have hd : DiffContOnCl ℂ h (ball z (r/2/2)) :=
    (hg.differentiableOn.sub_const _).diffContOnCl_ball
      (closedBall_subset_ball (by linarith))
  have hh : iteratedDeriv k h = iteratedDeriv k g := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv h = deriv g from funext fun _ => deriv_sub_const _]
  have hle := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by positivity) hd (fun _ => borel_half (by positivity) hM (hg.differentiableOn.mono hs) hb)
  rw [← hh]
  refine hle.trans_eq ?_
  unfold M
  rw [show r/2/2 = r/4 by ring, div_pow r 4, pow_add]
  field_simp
  ring

theorem exists_fderiv_bound_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℂ → ℝ} {z : ℂ} {r : ℝ}, 0 < r → HarmonicOnNhd f (closedBall z r) →
        ‖fderiv ℝ f z‖ ≤ C / r^3 * ∫ w in closedBall z r, |f w| := by
  refine ⟨16 * (1 : ℕ).factorial * 4^1 / π, by positivity, ?_⟩
  intro f z r hr hf
  obtain ⟨g, hg, he⟩ :=
    (hf.mono ball_subset_closedBall).exists_analyticOnNhd_ball_re_eq
  refine le_trans ?_ (harmonic_iterated_bound (k := 1) (by decide) hr hf hg he)
  rw [iteratedDeriv_one, norm_deriv_eq_norm_fderiv]
  have h : f =ᶠ[𝓝 z] Complex.reCLM ∘ g := by
    filter_upwards [ball_mem_nhds z hr] with w hw using (he hw).symm
  have hd := (hg z (mem_ball_self hr)).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [((Complex.reCLM.hasFDerivAt.comp z hd).congr_of_eventuallyEq h).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  simp
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact Complex.abs_re_le_norm x

namespace Normalized

variable {u : ℂ → ℝ}

theorem zero_proof : Normalized 0 := by
  refine ⟨locallyIntegrable_zero, ⟨0, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · simp only [Pi.zero_apply, abs_zero, integral_zero]
    exact isBigO_zero _ _
  · simp only [Pi.zero_apply, abs_zero, integral_zero]
    exact isLittleO_zero _ _

theorem congr_proof {f u : ℂ → ℝ} (hf : Normalized f) (he : f =ᵐ[volume] u) :
    Normalized u := by
  have h (s : Set ℂ) : (∫ z in s, |f z|) = ∫ z in s, |u z| :=
    integral_congr_ae (ae_restrict_of_ae (he.mono fun _ => congrArg abs))
  exact ⟨hf.locallyIntegrable.congr he, by simpa only [h] using hf.growth,
    by simpa only [h] using hf.decay⟩

theorem smul_proof (hf : Normalized f) (a : ℝ) : Normalized (a • f) := by
  obtain ⟨k,hk⟩ := hf.growth
  obtain ⟨θ,hθ,hd⟩ := hf.decay
  refine ⟨?_, ⟨k, ?_⟩, ⟨θ,hθ,?_⟩⟩
  · exact hf.locallyIntegrable.smul _
  · simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul] using hk.const_mul_left |a|
  · simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul] using hd.const_mul_left |a|

theorem neg_proof (hf : Normalized f) : Normalized (-f) := by
  simpa using hf.smul_proof (-1)

@[expose] def A (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :=
  ∫ w in closedBall z r, |f w|

theorem A_nonneg : 0 ≤ A f z r := integral_nonneg fun _ => abs_nonneg _

theorem Ai (hf : LocallyIntegrable f) :
    IntegrableOn (fun w => |f w|) (closedBall z r) :=
  (hf.integrableOn_isCompact (isCompact_closedBall ..)).abs

theorem A_mono (hf : LocallyIntegrable f)
    {w : ℂ} {s : ℝ} (h : closedBall z r ⊆ closedBall w s) :
    A f z r ≤ A f w s :=
  setIntegral_mono_set (Ai hf) (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => h hx)

theorem A_add (hf : LocallyIntegrable f) (hu : LocallyIntegrable u) :
    A (f+u) z r ≤ A f z r + A u z r := by
  unfold A
  rw [← integral_add (Ai hf) (Ai hu)]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (Integrable.add (Ai hf) (Ai hu)) (Eventually.of_forall fun _ => abs_add_le ..)

theorem O_aux {v w : ℝ → ℝ} (hv : ∀ R, 0 ≤ v R)
    (h : ∀ᶠ R in atTop, v R ≤ w R) : v =O[atTop] w := by
  apply IsBigO.of_bound 1
  filter_upwards [h] with R h
  rw [one_mul, norm_of_nonneg (hv _)]
  exact h.trans (le_abs_self _)

private theorem Opow {m n : ℕ} (h : m ≤ n) :
    (fun R : ℝ => R ^ m) =O[atTop] fun R => R ^ n :=
  h.eq_or_lt.elim (by rintro rfl; exact isBigO_refl _ _)
    (fun h => (isLittleO_pow_pow_atTop_of_lt h).isBigO)

@[expose] def Growth (f : ℂ → ℝ) :=
  ∃ n : ℕ, A f 0 =O[atTop] fun R => R ^ n

theorem growth_add (hf : LocallyIntegrable f) (hu : LocallyIntegrable u)
    (h : Growth f) (i : Growth u) : Growth (f + u) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := i
  refine ⟨m+n, IsBigO.trans ?_ ((hm.trans (Opow (by omega))).add
    (hn.trans (Opow (by omega))))⟩
  exact O_aux (fun _ => A_nonneg) (Eventually.of_forall fun _ => A_add hf hu)

@[expose] def Thin (f : ℂ → ℝ) (θ : ℝ) (g : ℝ → ℝ) :=
  (fun R : ℝ => A f R (θ * R)) =o[atTop] g

theorem thin_mono (hf : LocallyIntegrable f) {θ η : ℝ} {v : ℝ → ℝ}
    (h : Thin f θ v) (hη : η ≤ θ) : Thin f η v := by
  refine IsBigO.trans_isLittleO ?_ h
  apply O_aux (fun _ => A_nonneg)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact A_mono hf (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hη hR))

theorem thin_add (hf : LocallyIntegrable f) (hu : LocallyIntegrable u)
    {θ : ℝ} {v : ℝ → ℝ} (h : Thin f θ v) (i : Thin u θ v) : Thin (f + u) θ v :=
  IsBigO.trans_isLittleO (O_aux (fun _ => A_nonneg)
    (Eventually.of_forall fun _ => A_add hf hu)) (IsLittleO.add h i)

theorem add_proof {f u : ℂ → ℝ} (hf : Normalized f) (hu : Normalized u) : Normalized (f + u) := by
  obtain ⟨θ,hθ,h1⟩ := hf.decay
  obtain ⟨η,hη,h2⟩ := hu.decay
  exact ⟨hf.locallyIntegrable.add hu.locallyIntegrable,
    growth_add hf.locallyIntegrable hu.locallyIntegrable hf.growth hu.growth,
    ⟨min θ η, lt_min hθ hη, thin_add hf.locallyIntegrable hu.locallyIntegrable
      (thin_mono hf.locallyIntegrable h1 (min_le_left ..))
      (thin_mono hu.locallyIntegrable h2 (min_le_right ..))⟩⟩

theorem sub_proof {f u : ℂ → ℝ} (hf : Normalized f) (hu : Normalized u) : Normalized (f - u) := by
  rw [sub_eq_add_neg]
  exact hf.add_proof hu.neg_proof

theorem sum_proof {ι : Type*} {I : Finset ι} {F : ι → ℂ → ℝ}
    (h : ∀ i ∈ I, Normalized (F i)) : Normalized (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_proof
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact add_proof (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem small {v : ℝ → ℝ} {m : ℕ} (h : v =o[atTop] fun R => R ^ m)
    (c d : ℝ) : Tendsto (fun R => c / (d * R)^m * v R) atTop (𝓝 0) := by
  have hh := h.tendsto_div_nhds_zero.const_mul (c / d^m)
  rw [mul_zero] at hh
  refine hh.congr (fun R => ?_)
  rw [mul_pow, div_mul_div_comm]
  ring

theorem harmonic_const (hh : HarmonicOnNhd f univ) (h : Growth f)
    {θ : ℝ} (hθ : 0 < θ) (hd : Thin f θ (fun R => R ^ 3)) : ∀ z w, f z = f w := by
  obtain ⟨g,hg,he⟩ := hh.exists_analyticOnNhd_univ_re_eq
  obtain ⟨n,hn⟩ := h
  have hf : LocallyIntegrable f :=
    (continuousOn_univ.mp hh.continuousOn).locallyIntegrable
  let C := fun k : ℕ => 16 * k.factorial * 4^k / π
  have hb {k : ℕ} (hk : 0 < k) (z : ℂ) {r : ℝ} (hr : 0 < r) :
      ‖iteratedDeriv k g z‖ ≤ C k / r ^ (k+2) * A f z r :=
    harmonic_iterated_bound hk hr (hh.mono (subset_univ _)) (hg.mono (subset_univ _))
      (fun w _ => congrFun he w)
  have high (z : ℂ) : iteratedDeriv (n+1) g z = 0 := by
    have h1 := hn.trans_isLittleO (isLittleO_pow_pow_atTop_of_lt (q := n+1+2) (by omega))
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto (small h1 (C (n+1)) (1/2))
    filter_upwards [eventually_gt_atTop (2 * dist z 0)] with R hR
    have hr : 0 < 1/2 * R := by linarith [dist_nonneg (x := z) (y := 0)]
    exact (hb (Nat.succ_pos n) z hr).trans
      (mul_le_mul_of_nonneg_left (A_mono hf (closedBall_subset_closedBall' (by linarith)))
        (by unfold C; positivity))
  have ha (k : ℕ) (z : ℂ) : AnalyticAt ℂ (iteratedDeriv k g) z := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact hg _ (mem_univ _)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  suffices ∀ k, (∀ z, iteratedDeriv (k+1) g z = 0) → ∀ z w, f z = f w from this n high
  intro k h
  have step (j : ℕ) (hj : ∀ z, iteratedDeriv (j+1) g z = 0) (z w : ℂ) :
      iteratedDeriv j g z = iteratedDeriv j g w :=
    is_const_of_deriv_eq_zero (fun z => (ha j z).differentiableAt)
      (by rw [← iteratedDeriv_succ]; exact hj) z w
  induction k with
  | succ k ih =>
    apply ih
    intro z
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto (small (IsLittleO.trans_isBigO hd (Opow (n := k+1+2) (by omega))) (C (k+1)) θ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [step _ h z R]
    exact hb (Nat.succ_pos k) R (mul_pos hθ hR)
  | zero =>
    intro z w
    have heq := step 0 h z w
    rw [iteratedDeriv_zero] at heq
    rw [← he]
    simp [heq]

theorem harmonic_rigid (hf : Normalized f) (hh : HarmonicOnNhd f univ) : f = 0 := by
  obtain ⟨θ,hθ,hd⟩ := hf.decay
  have hc := harmonic_const hh hf.growth hθ (hd.trans_isBigO (Opow (by decide)))
  ext z
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto (small hd (1/π) θ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [hc z R]
  exact (abs_harmonic_le_proof (mul_pos hθ hR) (hh.mono (subset_univ _))).trans_eq
    (by field_simp)

end Normalized

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
