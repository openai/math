module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Operations on angular profiles

A canonical primitive of the oscillating part, via a fixed compact convolution.
Regularity and bounds for means and primitives of profiles with parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Function MeasureTheory
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Angular identities -/

/-- Zero-mean primitive, on `2π`-periodic profiles.
With the mean of the input automatically subtracted out. -/
def circlePrim (f : ℝ → E) (θ : ℝ) : E :=
  circleMean fun s => (s - π) • f (θ + s)

section Angular
variable {f g : ℝ → E}

@[simp]
theorem circlePrim_zero (θ : ℝ) : circlePrim (fun _ => (0 : E)) θ = 0 := by
  simp only [circlePrim, smul_zero, circleMean_zero]

theorem periodic_circlePrim (hp : Periodic f (2 * π)) :
    Periodic (circlePrim f) (2 * π) := by
  intro θ
  exact circleMean_congr fun s => by rw [add_right_comm, hp _]

private theorem continuous_weighted (hf : Continuous f) (θ : ℝ) :
    Continuous fun s => (s - π) • f (θ + s) :=
  (continuous_id.sub continuous_const).smul (hf.comp (continuous_const.add continuous_id))

theorem circlePrim_add (hf : Continuous f) (hg : Continuous g) (θ : ℝ) :
    circlePrim (fun s => f s + g s) θ = circlePrim f θ + circlePrim g θ := by
  simp only [circlePrim, smul_add]
  exact circleMean_add (continuous_weighted hf θ) (continuous_weighted hg θ)

theorem circlePrim_sub (hf : Continuous f) (hg : Continuous g) (θ : ℝ) :
    circlePrim (fun s => f s - g s) θ = circlePrim f θ - circlePrim g θ := by
  simp only [circlePrim, smul_sub]
  exact circleMean_sub (continuous_weighted hf θ) (continuous_weighted hg θ)

theorem circlePrim_smul (c : ℝ) (f : ℝ → E) (θ : ℝ) :
    circlePrim (fun s => c • f s) θ = c • circlePrim f θ := by
  unfold circlePrim
  rw [← circleMean_smul]
  exact circleMean_congr fun _ => smul_comm _ _ _

theorem circleMean_reflect (f : ℝ → E) :
    circleMean (fun s => f (2 * π - s)) = circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_comp_sub_left, sub_zero, sub_self]

variable [CompleteSpace E]

theorem circlePrim_const (c : E) (θ : ℝ) :
    circlePrim (fun _ => c) θ = 0 := by
  have h : -circleMean (fun s => s - π) = circleMean (fun s => s - π) := by
    rw [← circleMean_neg]
    exact Eq.trans (circleMean_congr fun _ => by ring) (circleMean_reflect _)
  rw [circlePrim, circleMean_smul_const, neg_eq_self.mp h, zero_smul]

theorem circlePrim_eq_of_hasDerivAt (hp : Periodic g (2 * π)) (hf : Continuous f)
    (hd : ∀ θ, HasDerivAt g (f θ) θ) (θ : ℝ) :
    circlePrim f θ = g θ - circleMean g := by
  have ht (s : ℝ) : HasDerivAt (fun s => g (θ + s)) (f (θ + s)) s := by
    simpa only [one_smul, comp_def] using
      (hd (θ + s)).scomp_of_eq s ((hasDerivAt_id' s).const_add θ) rfl
  rw [← circleMean_add_left hp θ]
  unfold circlePrim circleMean
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (u := fun s => s - π) (u' := fun _ => 1) (v' := fun s => f (θ + s))
      (fun s _ => (hasDerivAt_id' s).sub_const π) (fun s _ => ht s)
      (continuous_const.intervalIntegrable _ _)
      ((hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
  simp only [hp θ, add_zero, one_smul]
  rw [← sub_smul, sub_sub_sub_cancel_right, sub_zero, smul_sub,
    inv_smul_smul₀ Real.two_pi_pos.ne']

private theorem circlePrim_exists (hp : Periodic f (2 * π)) (hf : Continuous f) :
    ∃ g, circlePrim f = (fun θ => g θ - circleMean g) ∧
      ∀ θ, HasDerivAt g (f θ - circleMean f) θ := by
  let h (θ : ℝ) := f θ - circleMean f
  have hc : Continuous h := hf.sub continuous_const
  have hq : Periodic h (2 * π) := fun θ => congrArg (· - _) (hp θ)
  have hm : circleMean h = 0 := by
    unfold h
    rw [circleMean_sub hf continuous_const, circleMean_const, sub_self]
  have hz : (∫ s in 0..2 * π, h s) = 0 :=
    (smul_eq_zero.mp hm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  let g (θ : ℝ) := ∫ s in (0 : ℝ)..θ, h s
  have gd (θ : ℝ) : HasDerivAt g (h θ) θ := (hc.integral_hasStrictDerivAt _ _).hasDerivAt
  have gp : Periodic g (2 * π) := by
    intro θ
    unfold g
    rw [hq.intervalIntegral_add_eq_add 0 θ hc.intervalIntegrable, zero_add, hz, add_zero]
  refine ⟨g, funext fun θ => ?_, gd⟩
  rw [← circlePrim_eq_of_hasDerivAt gp hc gd]
  unfold h
  rw [circlePrim_sub hf continuous_const, circlePrim_const, sub_zero]

theorem hasDerivAt_circlePrim (hp : Periodic f (2 * π)) (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (circlePrim f) (f θ - circleMean f) θ := by
  obtain ⟨g, h, hd⟩ := circlePrim_exists hp hf
  rw [h]
  exact (hd θ).sub_const _

theorem circleMean_circlePrim (hp : Periodic f (2 * π)) (hf : Continuous f) :
    circleMean (circlePrim f) = 0 := by
  obtain ⟨g, h, hd⟩ := circlePrim_exists hp hf
  have gc := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  rw [h, circleMean_sub gc continuous_const, circleMean_const, sub_self]

end Angular

/-! ## Differentiation with parameters -/

open scoped ContDiff FastInstances FastInstances.Normed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : X} {n : ℕ∞ω}

/-- Use a positive multiple of volume so as to apply compact-integral lemmas. -/
private def cm : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume

private instance : IsFiniteMeasureOnCompacts cm :=
  ⟨fun _ h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.measure_lt_top⟩

private theorem circleMean_cm (f : ℝ → E) :
    circleMean f = ∫ s in Icc 0 (2 * π), f s ∂cm := by
  rw [circleMean, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    cm, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le, integral_Icc_eq_integral_Ioc]

section Parameters
variable {f : X → ℝ → E}

theorem contDiffAt_circleMean (hn : n ≠ ω)
    (hf : ∀ θ, ContDiffAt ℝ n (uncurry f) (x, θ)) :
    ContDiffAt ℝ n (fun y => circleMean (f y)) x := by
  simp only [circleMean_cm]
  exact contDiffAt_setIntegral_compact isCompact_Icc (fun θ _ => hf θ) hn

theorem contDiffAt_circlePrim (θ : ℝ) (hn : n ≠ ω)
    (hf : ∀ s, ContDiffAt ℝ n (uncurry f) (x, s)) :
    ContDiffAt ℝ n (fun p : X × ℝ => circlePrim (f p.1) p.2) (x, θ) := by
  refine contDiffAt_circleMean hn fun s => ?_
  exact (contDiffAt_snd.sub contDiffAt_const).smul <|
    (hf (θ + s)).comp ((x, θ), s) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add contDiffAt_snd))

theorem hasFDerivAt_circleMean (hf : ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) :
    HasFDerivAt (fun y => circleMean (f y))
      (circleMean fun θ => fderiv ℝ (fun y => f y θ) x) x := by
  simp only [circleMean_cm]
  exact hasFDerivAt_setIntegral_compact isCompact_Icc (fun θ _ => hf θ)

theorem fderiv_circleMean_apply (hf : ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) (v : X) :
    fderiv ℝ (fun y => circleMean (f y)) x v =
      circleMean (fun θ => fderiv ℝ (fun y => f y θ) x v) := by
  rw [(hasFDerivAt_circleMean hf).fderiv, circleMean_cm, circleMean_cm]
  apply ContinuousLinearMap.integral_apply
  refine ContinuousOn.integrableOn_compact isCompact_Icc fun θ _ => ?_
  have hc : ContDiffAt ℝ 0 (fun s => fderiv ℝ (fun y => f y s) x) θ :=
    ContDiffAt.fderiv ((hf θ).comp (θ, x) (contDiffAt_snd.prodMk contDiffAt_fst))
      contDiffAt_const le_rfl
  exact hc.continuousAt.continuousWithinAt

theorem fderiv_circlePrim_apply (hf : ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ))
    (θ : ℝ) (v : X) :
    fderiv ℝ (fun y => circlePrim (f y) θ) x v =
      circlePrim (fun s => fderiv ℝ (fun y => f y s) x v) θ := by
  unfold circlePrim
  have hc (s : ℝ) :
      ContDiffAt ℝ 1 (uncurry fun y t => (t - π) • f y (θ + t)) (x, s) :=
    (contDiffAt_snd.sub contDiffAt_const).smul
      ((hf (θ + s)).comp (x, s) (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd)))
  rw [fderiv_circleMean_apply hc]
  refine circleMean_congr fun s => ?_
  have hd : DifferentiableAt ℝ (fun y => f y (θ + s)) x :=
    ((hf (θ + s)).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  rw [fderiv_fun_const_smul hd]
  rfl

end Parameters

section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : (ι → ℝ) → ℝ → E} {x : ι → ℝ}

theorem pd_circleMean (hf : ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) (i : ι) :
    pd i (fun y => circleMean (f y)) x =
      circleMean (fun θ => pd i (fun y => f y θ) x) :=
  fderiv_circleMean_apply hf _

theorem pd_circlePrim (hf : ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) (θ : ℝ) (i : ι) :
    pd i (fun y => circlePrim (f y) θ) x =
      circlePrim (fun s => pd i (fun y => f y s) x) θ :=
  fderiv_circlePrim_apply hf θ _

theorem pds_circleMean (l : List ι)
    (hf : ∀ θ, ContDiffAt ℝ l.length (uncurry f) (x, θ)) :
    pds l (fun y => circleMean (f y)) x =
      circleMean (fun θ => pds l (fun y => f y θ) x) := by
  simp only [circleMean_cm]
  exact pds_setIntegral_compact isCompact_Icc l (fun θ _ => hf θ)

end Coordinates

/-! ## Jet bounds -/

open Ultra

section Jets
variable {f : Hy (X → ℝ → E)} {x : Hy X}
  {b : Budget} {k : Hy ℕ} {A : Hy ℝ}

private theorem compact_ev : Ev (IsCompact (Icc (0 : ℝ) (2 * π))) := by
  filter_upwards
  exact fun [_] => isCompact_Icc

theorem jetAt_circleMean
    (hf : ∀ θ : Hy ℝ, JetAt b k A (uncurry f) (x, θ)) :
    JetAt b k A (fun y => circleMean (f y)) x := by
  simp only [circleMean_cm]
  exact (JetAt.setIntegral_compact compact_ev (fun θ _ => hf θ)).mono
    (.mul_right (.refl A) (.const _))

theorem jetAt_circlePrim
    (hf : ∀ s : Hy ℝ, JetAt b k A (uncurry f) (x, s)) (θ : Hy ℝ) :
    JetAt b k A (fun p : X × ℝ => circlePrim (f p.1) p.2) (x, θ) := by
  simp only [circlePrim, circleMean_cm]
  refine (JetAt.setIntegral_compact' (A := A) compact_ev ?_ ?_).mono
    (.mul_right (.refl A) (.const _))
  · intro s _
    filter_upwards [(hf (θ + s)).cd] with i hi
    exact (contDiffAt_snd.sub contDiffAt_const).smul <|
      hi.comp ((x, θ), s) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add contDiffAt_snd))
  · intro s hs
    have hs' : s ≲[b] 1 :=
      .trans (.of_le (hs.mono And.left) (hs.mono And.right)) (.const _)
    have h : JetAt b k A (fun p : X × ℝ => f p.1 (p.2 + s)) (x, θ) := by
      have e : Ev ((x, s + θ) = (0, s) + (x, θ)) :=
        .of_forall (Prod.ext (zero_add _).symm rfl)
      refine (((hf (s + θ)).congr_point e).comp_add_left (0, s)).congr ?_
      filter_upwards with i
      filter_upwards with p
      simp only [uncurry, Prod.fst_add, Prod.snd_add, zero_add, add_comm s]
    exact (h.const_smul (hs'.sub (.const _))).mono (.mul_left (.refl _) (.refl _))

theorem allJetAt_circleMean
    (hf : ∀ θ : Hy ℝ, AllJetAt b A (uncurry f) (x, θ)) :
    AllJetAt b A (fun y => circleMean (f y)) x :=
  fun n => jetAt_circleMean fun θ => hf θ n

theorem allJetAt_circlePrim
    (hf : ∀ s : Hy ℝ, AllJetAt b A (uncurry f) (x, s)) (θ : Hy ℝ) :
    AllJetAt b A (fun p : X × ℝ => circlePrim (f p.1) p.2) (x, θ) :=
  fun n => jetAt_circlePrim (fun s => hf s n) θ

end Jets

/-! ## Nonstationary evaluation of a mean-zero profile

Testing `f x (n * φ x)` against volume with `dφ(V)=1`.
Following the general setup of `Ultra.nonstationary`, but integrating
directly by parts in physical space with circle primitives instead of
handling individual harmonics.
-/

open Filter

/-- Mean-zero profile supported on `S` in the slow variable. -/
structure CenteredProfile (S : Set X) (f : X → ℝ → E) : Prop where
  periodic (x : X) : Periodic (f x) (2 * π)
  mean (x : X) : circleMean (f x) = 0
  zero (x : X) (hx : x ∉ S) (θ : ℝ) : f x θ = 0

namespace CenteredProfile
variable {S : Set X} {f : X → ℝ → E}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem smul (h : CenteredProfile S f) (w : X → ℝ) :
    CenteredProfile S (fun x θ => w x • f x θ) where
  periodic x θ := by simp only [h.periodic x θ]
  mean x := by rw [circleMean_smul, h.mean, smul_zero]
  zero x hx θ := by rw [h.zero x hx, smul_zero]

private theorem global (h : CenteredProfile S f) (hS : IsClosed S)
    (hf : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ n (uncurry f) (x, θ)) :
    ContDiff ℝ n (uncurry f) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, θ⟩
  by_cases hx : x ∈ S
  · exact hf x hx θ
  · refine contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst (hS.isOpen_compl.mem_nhds hx)] with q hq
    exact h.zero q.1 hq q.2

private theorem diff_left {x : X} {θ : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (x, θ)) (v : X) :
    fderiv ℝ (fun y => f y θ) x v = fderiv ℝ (uncurry f) (x, θ) (v, 0) := by
  have hd := hf.hasFDerivAt.comp (f := fun y => (y, θ)) x ((hasFDerivAt_id _).prodMk (hasFDerivAt_const θ x))
  exact congrArg (· v) hd.fderiv

theorem diff (h : CenteredProfile S f) (hS : IsClosed S)
    (hf : ContDiff ℝ 1 (uncurry f)) (v : X) :
    CenteredProfile S (fun x θ => fderiv ℝ (uncurry f) (x, θ) (v, 0)) := by
  simp_rw [← diff_left (hf.differentiable one_ne_zero _)]
  constructor
  · intro x θ
    dsimp only
    rw [show (fun y => f y (θ + 2 * π)) = (fun y => f y θ) from
      funext fun y => h.periodic y θ]
  · intro x
    rw [← fderiv_circleMean_apply (fun θ => hf.contDiffAt), funext h.mean,
      fderiv_const_apply]
    rfl
  · intro x hx θ
    have hz : (fun y => f y θ) =ᶠ[nhds x] fun _ => 0 :=
      (hS.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy θ
    rw [hz.fderiv_eq, fderiv_const_apply]
    rfl

omit [NormedSpace ℝ X] in
theorem prim [CompleteSpace E] (h : CenteredProfile S f) (hf : Continuous (uncurry f)) :
    CenteredProfile S (fun x => circlePrim (f x)) where
  periodic x := periodic_circlePrim (h.periodic x)
  mean x := circleMean_circlePrim (h.periodic x) <|
    hf.comp (continuous_const.prodMk continuous_id)
  zero x hx θ := by rw [funext (h.zero x hx), circlePrim_zero]

private theorem evalDiff {x : X} {φ : X → ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (x, φ x)) (hφ : DifferentiableAt ℝ φ x)
    {d : E} (hd : HasDerivAt (f x) d (φ x)) (v : X) :
    fderiv ℝ (fun y => f y (φ y)) x v =
      fderiv ℝ (uncurry f) (x, φ x) (v, 0) + (fderiv ℝ φ x v) • d := by
  have he : fderiv ℝ (uncurry f) (x, φ x) (0, 1) = d :=
    (hf.hasFDerivAt.comp (f := (x, ·)) (φ x)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).hasDerivAt.unique hd
  calc
    _ = fderiv ℝ (uncurry f) (x, φ x) (v, fderiv ℝ φ x v) :=
      congrArg (· v) (hf.hasFDerivAt.comp (f := fun y => (y, φ y)) x
        ((hasFDerivAt_id _).prodMk hφ.hasFDerivAt)).fderiv
    _ = _ := by
      rw [← he, ← map_smul, ← map_add]
      congr 1
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
        Prod.mk_add_mk, add_zero, zero_add]

variable {ι : Type} [Fintype ι]

omit [NormedSpace ℝ X] in
private theorem sum_profile {g : ι → X → ℝ → E}
    (h : ∀ i, CenteredProfile S (g i)) (hc : ∀ i, Continuous (uncurry (g i))) :
    CenteredProfile S (fun x θ => ∑ i, g i x θ) where
  periodic x θ := Finset.sum_congr rfl fun i _ => (h i).periodic x θ
  mean x := by
    rw [circleMean_sum (h := fun i => g i x)
      (fun i _ => (hc i).comp (continuous_const.prodMk continuous_id))]
    exact Finset.sum_eq_zero fun i _ => (h i).mean _
  zero x hx θ := Finset.sum_eq_zero fun i _ => (h i).zero x hx θ

private def step (v : ι → X) (w : ι → X → ℝ) (f : X → ℝ → E) (x : X) (θ : ℝ) : E :=
  ∑ i, fderiv ℝ (uncurry fun y => circlePrim (fun s => w i y • f y s)) (x, θ) (v i, 0)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

private theorem compact_diff {F : X → E} (hc : ContDiff ℝ 1 F) (hs : HasCompactSupport F)
    (v : X) :
    Integrable (fun x => fderiv ℝ F x v) μ ∧ (∫ x, fderiv ℝ F x v ∂μ) = 0 := by
  have h := ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    |>.integrable_of_hasCompactSupport (μ := μ) (hs.fderiv_apply ℝ v)
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := μ) (f := fun _ => (1 : ℝ)) (v := v) (g := F)
    (by simp) (by simpa only [one_smul] using h)
    (by simpa only [one_smul] using hc.continuous.integrable_of_hasCompactSupport (μ := μ) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable one_ne_zero x)
  exact ⟨h, by simpa using he⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem eval_compact (h : CenteredProfile S f) (hS : IsCompact S)
    {φ : X → ℝ} (hφ : ∀ x ∈ S, ContDiffAt ℝ 1 φ x)
    (hf : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) :
    ContDiff ℝ 1 (fun x => f x (φ x)) ∧ HasCompactSupport (fun x => f x (φ x)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    .of_support_subset_isCompact hS fun x hx => by_contra fun k => hx (h.zero x k _)⟩
  by_cases hx : x ∈ S
  · exact (hf x hx _).comp x (contDiffAt_id.prodMk (hφ x hx))
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      ((hS.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy _)

variable [CompleteSpace E]

private theorem step_ibp {v : ι → X} {w : ι → X → ℝ} {φ : X → ℝ} {W : ℝ}
    (hS : IsCompact S) (hφ : ∀ x ∈ S, ContDiffAt ℝ 1 φ x)
    (hw : ∀ i, ∀ x ∈ S, ContDiffAt ℝ 1 (w i) x)
    (hid : ∀ x ∈ S, ∑ i, fderiv ℝ φ x (v i) * w i x = W)
    (h : CenteredProfile S f)
    (hf : ∀ x ∈ S, ∀ θ, ContDiffAt ℝ 1 (uncurry f) (x, θ)) :
    CenteredProfile S (step v w f) ∧
      (∫ x, step v w f x (φ x) ∂μ) = -(W • ∫ x, f x (φ x) ∂μ) := by
  let g i x θ := w i x • f x θ
  have gp i : CenteredProfile S (g i) := h.smul _
  have gc i : ContDiff ℝ 1 (uncurry (g i)) :=
    (gp i).global hS.isClosed fun x hx θ =>
      ((hw i x hx).comp (x, θ) contDiffAt_fst).smul (hf x hx θ)
  let G i x := circlePrim (g i x)
  have Gp i : CenteredProfile S (G i) := (gp i).prim (gc i).continuous
  have Gc i : ContDiff ℝ 1 (uncurry (G i)) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      contDiffAt_circlePrim p.2 (by simp) fun _ => (gc i).contDiffAt
  have Gd i x θ : HasDerivAt (G i x) (g i x θ) θ := by
    simpa only [(gp i).mean, sub_zero] using hasDerivAt_circlePrim ((gp i).periodic x)
      ((gc i).continuous.comp (continuous_const.prodMk continuous_id)) θ
  have hs : CenteredProfile S (step v w f) :=
    sum_profile (fun i => (Gp i).diff hS.isClosed (Gc i) (v i))
      fun i => ((Gc i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hs, ?_⟩
  let F i x := G i x (φ x)
  have Fc i : ContDiff ℝ 1 (F i) ∧ HasCompactSupport (F i) :=
    (Gp i).eval_compact hS hφ fun _ _ _ => (Gc i).contDiffAt
  have he : (fun x => step v w f x (φ x)) =
      fun x => (∑ i, fderiv ℝ (F i) x (v i)) - W • f x (φ x) := by
    funext x
    by_cases hx : x ∈ S
    · rw [eq_sub_iff_add_eq, ← hid x hx, Finset.sum_smul, step, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
      exact (evalDiff (f := G i) ((Gc i).differentiable one_ne_zero _)
        ((hφ x hx).differentiableAt one_ne_zero) (Gd i x _) _).symm
    · have ze i : F i =ᶠ[nhds x] fun _ => 0 :=
        (hS.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => (Gp i).zero y hy _
      rw [hs.zero x hx, h.zero x hx, smul_zero, sub_zero]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [(ze i).fderiv_eq, fderiv_const_apply]
      rfl
  obtain ⟨fc, fs⟩ := h.eval_compact hS hφ hf
  have di i := compact_diff (μ := μ) (Fc i).1 (Fc i).2 (v i)
  rw [he, integral_sub (g := fun x => W • f x (φ x))
    (integrable_finsetSum _ fun i _ => (di i).1)
    ((fc.continuous.integrable_of_hasCompactSupport fs).smul W),
    integral_finsetSum _ (fun i _ => (di i).1),
    Finset.sum_eq_zero (fun i _ => (di i).2), zero_sub, integral_smul]

end CenteredProfile

/-- Jet bounds pull back along a fixed linear map. -/
theorem jetAt_precomp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Hy (X → E)} {b : Budget} {k : ℕ} {A : Hy ℝ} {y : Hy Y}
    (L : Y →L[ℝ] X) (hg : JetAt b k A g (L y)) :
    JetAt b k A (fun z => g (L z)) y := by
  apply JetAt.of_bound (.mul_left (.const _) hg.bound)
  filter_upwards [hg.cd] with i hi
  exact ⟨hi.comp y L.contDiff.contDiffAt, jnorm_comp_clm L hi⟩

namespace CenteredProfile
variable {b : Budget} {A : Hy ℝ} {f : Hy (X → ℝ → E)}

private theorem step_jet {ι : Type} [Fintype ι]
    (v : ι → X) {w : Hy (ι → X → ℝ)} {k : ℕ} {x : Hy X}
    (hf : ∀ θ : Hy ℝ, JetAt b (k + 1) A (uncurry f) (x, θ))
    (hw : ∀ i, JetAt b (k + 1) 1 (w i) x) (θ : Hy ℝ) :
    JetAt b k A (uncurry (step v w f)) (x, θ) := by
  refine JetAt.sum (f := fun i p =>
    fderiv ℝ (uncurry fun y => circlePrim (fun s => w i y • f y s)) p (v i, 0)) ?_
  intro i _
  let g : Hy (X → ℝ → E) := fun y s => w i y • f y s
  have hg (s : Hy ℝ) : JetAt b (k + 1) A (uncurry g) (x, s) :=
    ((jetAt_precomp (y := (x, s)) (ContinuousLinearMap.fst ℝ X ℝ) (hw i)).smul
      (hf s) (.const _)).mono (.mul_left (.refl _) (.refl _))
  exact ((jetAt_circlePrim hg θ).fderiv.clm_apply_const (.const _)).mono
    (.mul_left (.refl _) (.refl _))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {φ : Hy (X → ℝ)} {S : Hy (Set X)}

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem integral_bound
    (hS : Ev (IsCompact S)) (h : Ev (CenteredProfile S f))
    (hf : ∀ x : Hy X, Ev (x ∈ S) → ∀ θ : Hy ℝ, ‖f x θ‖ ≲[b] A) :
    ‖∫ x, f x (φ x) ∂μ‖ ≲[b] A * μ.real S := by
  obtain ⟨C, hb, _, hC⟩ := b.uniform (· ∈ S) (fun x => ‖f x (φ x)‖) (fun _ => A)
    (fun x hx => hf x hx _)
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.mul (.mul_left (b.bound_one.mpr hb) (.abs (.refl A))) (.refl (μ.real S)))
  filter_upwards [hS, h, hC] with i hS h hC
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => h.zero x hx _)]
  exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    (fun x hx => (le_abs_self _).trans (hC x hx))

variable [CompleteSpace E] {W : Hy ℝ} {V : Hy (X → X)}

/-- Nonstationary estimate, `W` already included in the phase. -/
theorem nonstationary_raw (k : ℕ)
    (hS : Ev (IsCompact S)) (h : Ev (CenteredProfile S f))
    (hf : ∀ x : Hy X, Ev (x ∈ S) → ∀ θ : Hy ℝ, JetAt b k A (uncurry f) (x, θ))
    (hV : ∀ x : Hy X, Ev (x ∈ S) → JetAt b k 1 V x)
    (hφ : Ev (∀ x ∈ S, ContDiffAt ℝ 1 φ x ∧ fderiv ℝ φ x (V x) = W)) :
    |W| ^ k * ‖∫ x, f x (φ x) ∂μ‖ ≲[b] A * μ.real S := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, one_mul]
    exact integral_bound hS h (fun x hx θ => (hf x hx θ).val)
  | succ k ih =>
    let ι := Fin (Module.finrank ℝ X)
    let v : Module.Basis ι ℝ X := Module.finBasis ℝ X
    let L (i : ι) : X →L[ℝ] ℝ := (v.coord i).toContinuousLinearMap
    let w : Hy (ι → X → ℝ) := fun i x => L i (V x)
    let g : Hy (X → ℝ → E) := step v w f
    have hg (x : Hy X) (hx : Ev (x ∈ S)) (θ : Hy ℝ) :
        JetAt b k A (uncurry g) (x, θ) :=
      step_jet v (w := w) (hf x hx) (fun i => (hV x hx).map (L i)) θ
    have he : Ev (CenteredProfile S g ∧
        (∫ x, g x (φ x) ∂μ) = -(W • ∫ x, f x (φ x) ∂μ)) := by
      have fc : Ev (∀ x ∈ S, ∀ θ, ContDiffAt ℝ k.succ (uncurry f) (x, θ)) :=
        ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun θ => (hf x hx θ).cd
      have vc : Ev (∀ x ∈ S, ContDiffAt ℝ k.succ V x) :=
        ev_forall.mpr fun x => ev_imp.mpr fun hx => (hV x hx).cd
      have hk : (1 : ℕ∞ω) ≤ k.succ := by exact_mod_cast Nat.succ_pos k
      filter_upwards [hS, hφ, h, fc, vc] with j hS hφ h fc vc
      refine step_ibp hS (fun x hx => (hφ x hx).1)
        (fun i x hx => (L i).contDiff.comp_contDiffAt x ((vc x hx).of_le hk))
        ?_ h (fun x hx θ => (fc x hx θ).of_le hk)
      intro x hx
      calc
        _ = fderiv ℝ φ x (∑ i, w i x • v i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        _ = W := (congrArg _ (v.sum_repr (V x))).trans (hφ x hx).2
    refine Budget.Bound.trans (.of_le (.of_forall (by intro; positivity)) ?_)
      (ih he.left hg fun x hx => (hV x hx).of_le (.of_forall (Nat.le_succ k)))
    filter_upwards [he.right] with j he
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, pow_succ, mul_assoc]

/-- Nonstationary estimate for a mean-zero profile, by integration by parts
with a given vector field `V`. The phase can be rough outside the support.
The support `S` can also depend on the frequency (its volume appears on
the RHS). For applications to smooth sensors in the exterior laser expansion
(§K in V / §Hl). -/
theorem nonstationary (W : Hy ℝ) (k : ℕ)
    (hS : Ev (IsCompact S)) (h : Ev (CenteredProfile S f))
    (hf : ∀ x : Hy X, Ev (x ∈ S) → ∀ θ : Hy ℝ, JetAt b k A (uncurry f) (x, θ))
    (hV : ∀ x : Hy X, Ev (x ∈ S) → JetAt b k 1 V x)
    (hφ : Ev (∀ x ∈ S, ContDiffAt ℝ 1 φ x ∧ fderiv ℝ φ x (V x) = 1)) :
    |W| ^ k * ‖∫ x, f x (W * φ x) ∂μ‖ ≲[b] A * μ.real S := by
  apply nonstationary_raw k hS h hf hV
  filter_upwards [hφ] with i hi x hx
  obtain ⟨hc, hd⟩ := hi x hx
  refine ⟨contDiffAt_const.mul hc, ?_⟩
  change fderiv ℝ (fun y => W • φ y) x (V x) = W
  rw [fderiv_fun_const_smul (hc.differentiableAt one_ne_zero)]
  exact (congrArg (W * ·) hd).trans (mul_one _)

end CenteredProfile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
