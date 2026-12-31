module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Single-scale calculus: Euclidean profiles, Fourier and Poisson

Proof of the parts concerning Euclidean Fourier analysis in
`CapSys.API`. First, the crucial `Fleet.ift` (inverse Fourier transform
within finite-depth Schwartz bounds), via the usual differentiation
and multiplication identities. Second, Poisson summation in such a class,
also with a quantitative estimate of the remainder upon retaining a
single period. This will mediate between torus and Euclidean
quantizations at high frequency. Finally we add the dependence on
the base point locally in a Euclidean chart.

Roadmap for the proof:

* `Split.transform` shows that a specified amount of decay and,
  independently, of regularity for the input, give respectively
  regularity and decay for the output. In particular,
  `SnapAPI.Fourier`.
* `weave_error` estimates a scaled lattice kernel against a Euclidean
  inverse transform. Also gives `SnapFleetTorus`.
* `Panel` is a chart-local version of `Profile`. In the enhanced regime,
  nonstandard bounds on the required Taylor remainder give bounds
  for base derivatives, also on jets in frequency: `Panel.dex_lip`.
* `Panel.transform_panel` passes to the kernel profile in displacement space.
* `Panel.feed`: covariance w.r.t. base-dependent changes of frequency.
  Uses mean values on segments to gain one power of the small parameter
  even after many derivatives (`JetAt.comp_sub_centered`, `jet_taylor`).
  This prepares for handling symbols in various frequency frames, e.g.
  chart vs global.

See ADS for context: we are working towards a
symbolic calculus including kernel estimates and composition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped ContDiff Matrix FastInstances FastInstances.Normed
open Filter MeasureTheory

open scoped Ultra.Auction Ultra.Grow

variable {b : Budget} {A B : Hy ℝ} {m n k : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-! ## Some tools for external estimates -/

theorem b_congr {x y : Hy E} (he : Ev (x = y)) (h : ‖y‖ ≲[b] A) : ‖x‖ ≲[b] A :=
  (.trans (.of_abs_le (he.mono (fun e => by rw [e]))) h)

theorem b_zero : ‖(0:E)‖ ≲[b] A := by simp only [norm_zero]; exact .zero

theorem b_zero' {x : Hy E} (he : Ev (x = 0)) : ‖x‖ ≲[b] A := b_congr he b_zero

theorem b_neg {x : Hy E} (h : ‖x‖ ≲[b] A) : ‖-x‖ ≲[b] A := by simpa only [norm_neg]

theorem b_le {x : Hy E} (h : Ev (‖x‖ ≤ A)) : ‖x‖ ≲[b] A :=
  .of_le (.of_forall (norm_nonneg _)) h

theorem b_add {x y : Hy E} (h : ‖x‖ ≲[b] A) (g : ‖y‖ ≲[b] A) :
    ‖x+y‖ ≲[b] A :=
  (b_le (.of_forall (norm_add_le ..))).trans (h.add g)

theorem b_sub {x y : Hy E} (h : ‖x‖ ≲[b] A) (g : ‖y‖ ≲[b] A) :
    ‖x-y‖ ≲[b] A := by
  simpa only [sub_eq_add_neg] using b_add h (b_neg g)

theorem b_smul [NormedSpace ℝ E] {c : Hy ℝ} {x : Hy E} (h : c ≲[b] A)
    (g : ‖x‖ ≲[b] B) : ‖c • x‖ ≲[b] A*B := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact h.abs.mul g

theorem b_csmul [NormedSpace ℂ E] {c : Hy ℂ} {x : Hy E} (h : ‖c‖ ≲[b] A)
    (g : ‖x‖ ≲[b] B) : ‖c • x‖ ≲[b] A*B := by
  simp only [norm_smul]
  exact h.mul g

theorem b_sum {ι : Type} {s : Finset ι} {x : Hy (ι → E)}
    (h : ∀ i ∈ s, ‖x i‖ ≲[b] A) : ‖∑ i ∈ s, x i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact b_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact b_add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem b_pi {ι : Type} [Fintype ι] {x : Hy (ι → E)}
    (h : ∀ i, ‖x i‖ ≲[b] A) : ‖x‖ ≲[b] A := by
  have hs : ‖∑ i, ‖x i‖‖ ≲[b] A :=
    b_sum (fun i _ => by simpa only [norm_norm] using h i)
  refine .trans (b_le (.of_forall ?_)) hs
  intro
  apply le_trans _ (le_abs_self _)
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- Reconstruct a jet estimate from estimates for the partial derivatives. -/
theorem jet_succ [NormedSpace ℝ E] {f : Hy (V m → E)} {x : Hy (V m)}
    (hd : Ev (∀ᶠ y in nhds x, DifferentiableAt ℝ f y)) (hv : ‖f x‖ ≲[b] A)
    (h : ∀ i, JetAt b k A (pd i f) x) :
    JetAt b (k+1) A f x := by
  let L (i : Fin m) : E →L[ℝ] V m →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ (V m) E (ContinuousLinearMap.proj i)
  refine JetAt.of_hasFDerivAt
    (.sum (s := Finset.univ) (fun i _ => (h i).map (L i))) hv ?_
  filter_upwards [hd] with _ hd
  filter_upwards [hd] with y hy
  apply hy.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_apply_eq_sum_pd, sum_apply]
  rfl

/-! ## Power tails -/

theorem int_tail (h : m < n) :
    Integrable (fun x : V m => ((1 + ‖x‖)^n)⁻¹) := by
  have hn : (Module.finrank ℝ (V m) : ℝ) < n := by
    simp only [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast h
  simpa only [Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_natCast] using
    (integrable_one_add_norm hn (μ := volume))

theorem uni {α : Type} [Nonempty α] (f : Hy (α → E)) (r : Hy (α → ℝ))
    (h : ∀ x : Hy α, ‖f x‖ ≲[b] r x) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ x, ‖f x‖ ≤ C * |r x|) := by
  obtain ⟨C, hok, hc, hh⟩ := b.uniform (fun _ => True) (fun x => ‖f x‖) r (fun x _ => h x)
  exact ⟨C, b.bound_one.mpr hok, hc,
    hh.mono fun g x => (le_abs_self _).trans (g x trivial)⟩

theorem integ_dom [NormedSpace ℝ E] {α : Type} [Nonempty α] [MeasurableSpace α]
    {μ : Measure α} {r : α → ℝ} (hr : Integrable r μ)
    (f : Hy (α → E)) (h : ∀ x : Hy α, ‖f x‖ ≲[b] A * r x) :
    Ev (AEStronglyMeasurable f μ → Integrable f μ) ∧ ‖∫ x, f x ∂μ‖ ≲[b] A := by
  obtain ⟨C, hc, _, hh⟩ := uni f (fun x => A * r x) h
  simp only [abs_mul, ← mul_assoc] at hh
  constructor
  · exact hh.mono fun g hm => (hr.abs.const_mul _).mono' hm (.of_forall g)
  have bd : ‖∫ x, f x ∂μ‖ ≲[b] C * |A| * ∫ x, |r x| ∂μ := by
    apply b_le
    filter_upwards [hh] with _ g
    simpa only [integral_const_mul] using
      (norm_integral_le_of_norm_le (hr.abs.const_mul _) (.of_forall g))
  exact bd.trans (by ugrow [hc])

theorem b_int_tail [NormedSpace ℝ E] (hn : m < n) (f : Hy (V m → E))
    (h : ∀ x : Hy (V m), ‖f x‖ ≲[b] A / (1 + ‖x‖)^n) :
    ‖∫ x, f x‖ ≲[b] A := by
  simp only [div_eq_mul_inv] at h
  exact (integ_dom (int_tail hn) f h).2

theorem integ_tail [NormedSpace ℝ E] (hn : m < n) {f : Hy (V m → E)}
    (hc : Ev (Continuous f)) (h : ∀ x : Hy (V m), ‖f x‖ ≲[b] A / (1 + ‖x‖)^n) :
    Ev (Integrable f) := by
  simp only [div_eq_mul_inv] at h
  exact ev_imp.mp (integ_dom (int_tail hn) f h).1 (hc.mono fun c => c.aestronglyMeasurable)

theorem fleet_integ [NormedSpace ℝ E] {f : Hy (V m → E)}
    (h : Fleet b A n f) (hn : m < n) :
    Ev (Integrable f) :=
  integ_tail hn h.continuous h.val

/-! ## Inverse Fourier transform -/

section Fourier

variable [NormedSpace ℂ E] {f g : Hy (V m → E)}

theorem kift : kernelIFT (E := E) (m := m) = ift := by
  funext f z
  rw [kernelIFT, ift, ← Complex.coe_smul, Fintype.card_fin, Complex.ofReal_inv,
    Complex.ofReal_pow]
  rfl

/-- Decay and differentiability depths independently. -/
def Split (b : Budget) (A : Hy ℝ) (n k : ℕ) (f : Hy (V m → E)) :=
  ∀ ξ : Hy (V m), JetAt b k (A / (1 + ‖ξ‖)^n) f ξ

namespace Split

theorem contDiff (h : Split b A n k f) : Ev (ContDiff ℝ k f) := by
  have hc : Ev (∀ ξ, ContDiffAt ℝ k f ξ) := ev_forall.mpr fun ξ => (h ξ).cd
  exact hc.mono fun a => contDiff_iff_contDiffAt.mpr a

theorem integ (h : Split b A n k f) (hn : m < n) :
    Ev (Integrable f) :=
  integ_tail hn (h.contDiff.mono fun a => a.continuous) fun ξ => (h ξ).val

theorem lower (h : Split b A n (k+1) f) : Split b A n k f :=
  fun ξ => (h ξ).of_le (.of_forall (Nat.le_succ _))

protected theorem pd (h : Split b A n (k+1) f) (i : Hy (Fin m)) : Split b A n k (pd i f) :=
  fun ξ => (h ξ).pd i

/-- Multiplication by a coordinate loses one degree of decay. -/
theorem coord (h : Split b A (n+1) k f) (i : Fin m) :
    Split b A n k (fun ξ => (Complex.I * ξ i) • f ξ) := by
  simp only [mul_smul, Complex.coe_smul]
  let L : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  intro ξ
  have j : JetAt b k (1 + ‖ξ‖) (fun η => η) ξ :=
    JetAt.of_clm (L := .id ℝ (V m)) (by ugrow []) (by
      simp only [ContinuousLinearMap.id_apply]
      ugrow [])
  exact (((j.apply i).smul (h ξ) (.const _)).map L).mono (by aprice [])

theorem moment (h : Split b A n (k+1) f) (hn : m < n) :
    Ev (∀ i z, z i • ift f z = Complex.I • ift (pd i f) z) := by
  apply ev_forall.mpr
  intro i
  filter_upwards [h.contDiff, h.integ hn, (h.pd i).integ hn] with _ hc hf hi z
  rw [ift_eq_ft, ift_eq_ft, ft_pd (hc.differentiable (by simp)) hf hi,
    smul_comm (z i), smul_comm Complex.I, smul_smul Complex.I, ← mul_assoc, Complex.I_mul_I,
    Pi.neg_apply, Complex.ofReal_neg, neg_mul_neg, one_mul, Complex.coe_smul]

/-- Decay of the transform beyond the input L¹ bound by the
usual integration by parts, using one moment at a time. -/
theorem decay (h : Split b A n k f) (hn : m < n) (z : Hy (V m)) :
    ‖ift f z‖ ≲[b] A / (1 + ‖z‖)^k := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, div_one]
    apply Budget.Bound.trans (b_le (.of_forall ((norm_ift_le f z).trans (le_abs_self _))))
    exact b_int_tail hn (fun ξ => ‖f ξ‖) fun ξ => by simpa only [norm_norm] using (h ξ).val
  | succ k ih =>
    have hz : ‖‖ift f z‖ • z‖ ≲[b] A / (1 + ‖z‖)^k := by
      apply b_pi
      intro i
      apply Budget.Bound.trans _ (ih (h.pd i))
      apply b_le
      filter_upwards [h.moment hn] with _ he
      rw [Pi.smul_apply, norm_smul, norm_norm, mul_comm, ← norm_smul, he,
        norm_smul, Complex.norm_I, one_mul]
    simp only [norm_smul, norm_norm] at hz
    aprice [hz, ih h.lower]

private theorem diff_ift₀ {f : V m → E} (hf : Integrable f)
    (hi : Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖)) :
    Differentiable ℝ (ift f) := by
  have hc : ContDiff ℝ 1 (ft f) := by
    apply contDiff_ft_of_integrable (N := 1)
    intro j hj
    have : j ≤ 1 := by exact_mod_cast hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · simpa only [pow_zero, one_mul] using hf.norm
    · simpa only [pow_one] using hi
  simp_rw [show ift f = _ from funext (ift_eq_ft f)]
  exact ((hc.differentiable one_ne_zero).comp differentiable_id.neg).const_smul _

/-- Each differentiation costs one degree of decay on the input.
This is independent of the differentiability of the input, which
determines decay of the output. -/
theorem transform (j : ℕ) (h : Split b A (n+j) k f) (hn : m < n) :
    Split b A k j (ift f) := by
  induction j generalizing f with
  | zero =>
    intro z
    refine JetAt.of_order_zero ?_ (h.decay hn z)
    exact (h.integ hn).mono fun hf =>
      (contDiff_zero.mpr (continuous_ift hf)).contDiffAt
  | succ j ih =>
    have hh : m < n + j.succ := by omega
    have hf := h.integ hh
    have hi : Ev (Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖)) := by
      refine integ_tail (b := b) (A := A) (show m < n+j by omega)
        (h.contDiff.mono (fun c => continuous_norm.mul c.continuous.norm)) fun ξ => ?_
      aprice [(h ξ).val]
    intro z
    apply jet_succ _ (h.decay hh z)
    · intro i
      refine (ih (h.coord i) z).congr ?_
      filter_upwards [hf, hi] with _ hf hi
      rw [pd_ift_of_integrable hf hi]
    · filter_upwards [hf, hi] with _ hf hi
      exact .of_forall (diff_ift₀ hf hi)

end Split

theorem fleet_ift (h : Fleet b A (n+8) f) (hm : m ≤ 4) : Fleet b A n (kernelIFT f) := by
  have h' : Split b A (8+n) n f := by
    rw [Nat.add_comm]
    exact fun ξ => (h ξ).of_le (.of_forall (by omega))
  simp only [kift]
  exact h'.transform n (by omega)

theorem fleet_inversion [FiniteDimensional ℂ E] (h : Fleet b A n f) (hm : m ≤ 4) (hn : 16 ≤ n) :
    Ev (ft (kernelIFT f) = f) := by
  have hi := fleet_integ (fleet_ift (n := 8) (h.lower hn) hm) (by omega)
  simp only [kift] at hi ⊢
  filter_upwards [fleet_integ h (by omega), hi, h.continuous] with _ hf hi hc
  have := FiniteDimensional.complete ℂ E
  exact funext fun _ => ft_ift hf hi hc.continuousAt

theorem mvt [NormedSpace ℝ F] [NormedSpace ℝ G] {g : Hy (F → G)} {x y : Hy F}
    (h : ∀ z : Hy F, Ev (z ∈ segment ℝ y x) → JetAt b 1 A g z) :
    ‖g x - g y‖ ≲[b] A * ‖x-y‖ := by
  obtain ⟨C, hc, _, hu⟩ := jetAt_uniform b (fun z => z ∈ segment ℝ y x) (fun _ => 1)
    (fun _ => A) (fun _ => g) (fun z => z) h
  apply b.of_at (b.bound_one.mp hc)
  filter_upwards [hu] with _ hu
  rw [abs_norm, abs_mul, abs_norm, ← mul_assoc]
  exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hu z hz).1.differentiableAt (by simp))
    (fun z hz => (fderiv_le_jnorm le_rfl).trans (hu z hz).2)
    (left_mem_segment ..) (right_mem_segment ..)

theorem fleet_lip [NormedSpace ℝ F] {g : Hy (V m → F)}
    (h : Fleet b A n g) (hn : 1 ≤ n) (x y : Hy (V m)) :
    ‖g x - g y‖ ≲[b] A * ‖x-y‖ / (1 + min ‖x‖ ‖y‖)^n := by
  by_cases hc : Ev (‖x-y‖ ≤ 1)
  · simp only [mul_div_right_comm]
    apply mvt
    intro z hz
    refine ((h z).of_le (.of_forall hn)).mono
      (bound_with_tail .rfl (.of_forall (norm_nonneg _))
        (.of_forall (by intro; positivity)) le_rfl ?_)
    have hz' : Ev (‖y‖ ≤ 1 + ‖z‖) := by
      filter_upwards [hz, hc] with _ hz hc
      have hy := norm_sub_le_of_mem_segment hz
      rw [norm_sub_rev] at hy
      exact (norm_le_norm_sub_add y z).trans (add_le_add_left (hy.trans hc) _)
    aprice [hz']
  · have ha : A ≲[b] A * ‖x-y‖ := by ugrow [hc]
    exact b_sub
      ((h.val x).trans (bound_with_tail ha (.of_forall (norm_nonneg _))
        (.of_forall (by intro; positivity)) le_rfl (by aprice [])))
      ((h.val y).trans (bound_with_tail ha (.of_forall (norm_nonneg _))
        (.of_forall (by intro; positivity)) le_rfl (by aprice [])))

theorem fourierAPI : SnapAPI.Fourier where
  ift h hm := fleet_ift h hm
  integrable h hn := fleet_integ h hn
  integrable_plus h hn :=
    (fleet_integ h hn).mono fun hf => integrable_ift_integrand hf
  kernelIFT_add h g hn := by
    filter_upwards [fleet_integ h hn, fleet_integ g hn] with _ hf hg
    rw [kift]
    exact funext (ift_add hf hg)
  kernelIFT_sub h g hn := by
    filter_upwards [fleet_integ h hn, fleet_integ g hn] with _ hf hg
    rw [kift]
    exact funext (ift_sub hf hg)
  inversion h hm hn := by
    filter_upwards [fleet_inversion h hm hn] with _ he ξ
    simpa only [ft, plusExp, cis, dotProduct_neg] using congrFun he ξ
  moment h hm hn := by
    simp only [kift]
    exact Split.moment (n := 16) (k := 15) (h.lower hn) (by omega)
  lip h hn := fleet_lip h hn

/-! ## Poisson estimate -/

/-- The scaled synthesis kernel for a symbol in dimensionless frequency. -/
def weave (p : ℝ) (f : V m → E) (x : V m) : E :=
  (p ^ m)⁻¹ • ∑' k, osc k x • f (p⁻¹ • Micro.freq k)

private def Decays (n : ℕ) (u : V m → F) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C / (1 + ‖x‖)^n

private theorem fleet_decays (h : Fleet b A n f) : Ev (Decays n f) := by
  obtain ⟨C, _, hc, hh⟩ := uni f (fun ξ => A / (1 + ‖ξ‖)^n) h.val
  filter_upwards [hc, hh] with _ hc hh
  refine ⟨C * |A|, by positivity, fun x => ?_⟩
  simpa only [abs_div, abs_of_pos (show 0 < (1 + ‖x‖)^n by positivity), ← mul_div_assoc] using
    hh x

private theorem Decays.dilate_brk {u : V m → F} (h : Decays n u) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ x : V m, ‖u (p • x)‖ ≤ C * brk x ^ (-(n:ℝ)) := by
  obtain ⟨C, hc, h⟩ := h
  let K : ℝ := 1 + (m:ℝ) / p
  refine ⟨C * K ^ n, fun x => (h _).trans ?_⟩
  have hx : brk x ≤ K * (1 + ‖p • x‖) := by
    apply (brk_le x).trans
    rw [Fintype.card_fin, norm_smul, Real.norm_of_nonneg hp.le]
    rw [mul_add, mul_one, ← mul_assoc]
    apply add_le_add (le_add_of_nonneg_right (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (div_le_iff₀ hp).mp (le_add_of_nonneg_left zero_le_one)
  rw [Real.rpow_neg (brk_pos _).le, Real.rpow_natCast, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (pow_pos (brk_pos _) n)).mpr
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (brk_pos _).le hx n) hc

theorem summable_tail_grid (hn : m < n) :
    Summable (fun k : Λ m => ((1 + ‖grid k‖)^n)⁻¹) := by
  let u : V m → ℝ := fun x => ((1 + ‖x‖)^n)⁻¹
  have h : Decays n u := by
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [Real.norm_of_nonneg (by unfold u; positivity), one_div]
  obtain ⟨C, hh⟩ := h.dilate_brk zero_lt_one
  simp only [one_smul] at hh
  simpa only [zero_add] using summable_grid_decay (neg_lt_neg (by exact_mod_cast hn)) hh 0

variable [FiniteDimensional ℂ E]

private theorem Decays.freq_sum {u : V m → E} (h : Decays n u) (hn : m < n) {p : ℝ} (hp : 0 < p) :
    Summable (fun k => u (p⁻¹ • Micro.freq k)) ∧
      ∀ x, Summable (fun k => osc k x • u (p⁻¹ • Micro.freq k)) := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨C, hh⟩ := h.dilate_brk (show 0 < p⁻¹ * (2 * Real.pi) by positivity)
  have hs := (summable_brk_grid (n := m)
    (neg_lt_neg (show (m:ℝ) < n by exact_mod_cast hn))).mul_left C
  simp only [freq_grid, smul_smul]
  refine ⟨hs.of_norm_bounded (fun k => hh _), fun x => hs.of_norm_bounded fun k => ?_⟩
  simpa only [norm_smul, norm_osc, one_mul] using hh (grid k)

private theorem poisson {u : V m → E} (hu : Decays n u) (hi : Decays n (kernelIFT u))
    (hc : Continuous (kernelIFT u)) (hf : ft (kernelIFT u) = u)
    (hn : m < n) {p : ℝ} (hp : 0 < p) (x : V m) :
    weave p u x - kernelIFT u (p • x) =
      ∑' k, if k = 0 then 0 else kernelIFT u (p • (x + grid k)) := by
  have := FiniteDimensional.complete ℂ E
  let v y := kernelIFT u (p • y)
  obtain ⟨C, hv⟩ := hi.dilate_brk hp
  change ∀ y, ‖v y‖ ≤ _ at hv
  have he (ξ) : ft v ξ = (p^m)⁻¹ • u (p⁻¹ • ξ) := by
    rw [ft_comp_smul _ hp, hf, Fintype.card_fin]
  obtain ⟨hs, hs'⟩ := hu.freq_sum hn hp
  have hslope : -(n:ℝ) < -(m:ℝ) := neg_lt_neg (by exact_mod_cast hn)
  have hsFT : Summable (fun k => ft v (Micro.freq k)) := by
    simp only [he]
    exact hs.const_smul _
  have he2 := hasSum_ft_decay_vec (g := v) (hc.comp (continuous_id'.const_smul p))
    hslope hv hsFT x
  simp only [he, smul_comm (osc ..) (p^m)⁻¹] at he2
  rw [weave, ← (hs' x).tsum_const_smul, he2.tsum_eq, periodSum,
    (summable_grid_decay hslope hv x).tsum_eq_add_tsum_ite 0, grid_zero, add_zero]
  change v x + _ - v x = _
  rw [add_sub_cancel_left]

theorem b_tsum {ι : Type} [Nonempty ι] {r : ι → ℝ} (hr : Summable r)
    (u : Hy (ι → F)) (h : ∀ i : Hy ι, ‖u i‖ ≲[b] A * r i) :
    ‖∑' i, u i‖ ≲[b] A := by
  obtain ⟨C, hc, _, hh⟩ := uni u (fun i => A * r i) h
  have bd : ‖∑' i, u i‖ ≲[b] C * |A| * ∑' i, |r i| := by
    simp only [abs_mul, ← mul_assoc] at hh
    apply b_le
    filter_upwards [hh] with _ g
    rw [← tsum_mul_left]
    have hs := hr.abs.mul_left (C * |A|)
    have hu := hs.of_nonneg_of_le (fun i => norm_nonneg _) g
    exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum g hs)
  exact bd.trans (by ugrow [hc])

variable {p : Hy ℝ}

/-- Off lattice origin, when evaluating within a fixed radius less than 1,
the argument of a periodized sum stays away from zero. -/
private theorem grid_gap {c : ℝ} (hc : c < 1) {x : Hy (V m)} (hx : Ev (‖x‖ ≤ c))
    {k : Hy (Λ m)} (hk : Ev (k ≠ 0)) :
    p * (1 + ‖grid k‖) ≲[b] 1 + ‖p • (x + grid k)‖ := by
  have hg := hk.mono fun h => one_le_norm_grid h
  have ht : Ev (‖grid k‖ ≤ ‖x‖ + ‖x + grid k‖) := .of_forall (by
    intro
    simpa only [neg_add_cancel_left, norm_neg] using norm_add_le (-x) (x + grid k))
  have sep : Ev (1 - c ≤ ‖x + grid k‖) := by
    filter_upwards [hg, ht, hx] with _ hg ht hx
    exact sub_le_iff_le_add'.mpr (hg.trans (ht.trans (add_le_add_left hx _)))
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [hx, ht, sep, sub_pos.mpr hc]

theorem weave_error (h : Fleet b A (n+16) f) (hm : m ≤ 4) (hp : Ev (1 ≤ p))
    {c : ℝ} (hc : c < 1) {x : Hy (V m)} (hx : Ev (‖x‖ ≤ c)) :
    ‖weave p f x - kernelIFT f (p • x)‖ ≲[b] A / p^(n+8) := by
  have hn : m < n+8 := by omega
  have hi := fleet_ift (n := n+8) h hm
  let u : Hy (Λ m → E) := fun k =>
    if k = 0 then 0 else kernelIFT f (p • (x + grid k))
  have he : Ev (weave p f x - kernelIFT f (p • x) = ∑' k, u k) := by
    filter_upwards [fleet_decays (h.lower (n' := n+8) (by omega)), fleet_decays hi,
      hi.continuous, fleet_inversion h hm (by omega), hp] with _ hu hi hc hf hp
    exact poisson hu hi hc hf hn (lt_of_lt_of_le zero_lt_one hp) x
  refine b_congr he (b_tsum (summable_tail_grid hn) u (fun k => ?_))
  by_cases hz : Ev (k = 0)
  · exact b_zero' (hz.mono fun hk => ite_eq_left hk)
  have hk := ev_not.mpr hz
  refine b_congr (hk.mono fun hk => ite_eq_right hk) ((hi.val _).trans ?_)
  have bg := (grid_gap (b := b) (p := p) hc hx hk).pow (n+8)
  simp only [mul_pow] at bg
  aprice [hp, bg]

theorem weave_bound (h : Fleet b A (n+16) f) (hm : m ≤ 4) (hp : Ev (1 ≤ p))
    {c : ℝ} (hc : c < 1) {x : Hy (V m)} (hx : Ev (‖x‖ ≤ c)) :
    ‖weave p f x‖ ≲[b] A / (1 + p * ‖x‖)^n := by
  have hi : Fleet b A n (kernelIFT f) := fleet_ift (h.lower (by omega)) hm
  have he := weave_error h hm hp hc hx
  have tail : 1 + p * ‖x‖ ≲[b] p := by ugrow [hp, hx]
  have hb : ‖kernelIFT f (p • x)‖ ≲[b] A / (1 + p * ‖x‖)^n := by
    refine (hi.val _).trans (.of_abs_le ?_)
    exact hp.mono (fun h => by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans h)])
  simpa only [sub_add_cancel] using b_add (he.trans (by aprice [hp, tail.pow n])) hb

theorem fleet_osc_summable (h : Fleet b A n f) (hn : m < n) :
    Ev (∀ p : ℝ, 0 < p → ∀ x, Summable (fun k => osc k x • f (p⁻¹ • Micro.freq k))) :=
  (fleet_decays h).mono fun d _ hp => (d.freq_sum hn hp).2

theorem fleet_osc_decay [GeoCube] (h : Fleet b A (n+16) f) (hm : m ≤ 4) (hp : Ev (1 ≤ p))
    (x : Hy (V m)) :
    ‖∑' k, osc k x • f (p⁻¹ • Micro.freq k)‖ ≲[b] A * p ^ m / (1 + p * ‖intoCube x‖)^n := by
  have hb := weave_bound h hm hp (show (1/2:ℝ) < 1 by norm_num)
    (.of_forall (norm_intoCube x))
  have he : Ev ((∑' k, osc k x • f (p⁻¹ • Micro.freq k)) =
      p ^ m • weave p f (intoCube x)) := by
    filter_upwards [hp] with _ hp
    rw [weave, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt
      (lt_of_lt_of_le zero_lt_one hp))), one_smul]
    obtain ⟨k, he⟩ := intoCube_shift x
    simp only [he, (tper_osc _).add_grid]
  exact b_congr he ((b_smul .rfl hb).trans (by ugrow []))

theorem makeTorus [LocalGeoAPI] : SnapFleetTorus where
  osc_decay h := fleet_osc_decay h
  osc_summable h := fleet_osc_summable h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Single.makeTorus

/-! ## Two complements -/

omit [FiniteDimensional ℂ E] in
/-- Covariance under a linear change of coordinates. -/
theorem kift_cov {L N : Matrix (Fin m) (Fin m) ℝ} (h : N * L = 1) (u : V m → E) (z : V m) :
    kernelIFT (fun ξ => u (L *ᵥ ξ)) z = |L.det⁻¹| • kernelIFT u (Nᵀ *ᵥ z) := by
  have hd := Matrix.det_ne_zero_of_left_inverse h
  have e : MeasurableEmbedding (Matrix.toLin' L) :=
    (Matrix.toLin' L).continuous_of_finiteDimensional.measurable.measurableEmbedding
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hd)))
  simp only [kift, ift]
  rw [smul_comm |L.det⁻¹|]
  congr 1
  have w := e.integral_map (μ := volume) (fun ξ => cis (ξ ⬝ᵥ Nᵀ *ᵥ z) • u ξ)
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)] at w
  rw [w]
  congr 1
  funext ξ
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

variable [NormedSpace ℂ F] [NormedSpace ℂ G] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- Multiplication becomes convolution. -/
theorem kift_bilin (M : E →L[ℂ] F →L[ℂ] G) {u : V m → E} {v : V m → F}
    (hu : Integrable u) (hc : Continuous u) (hi : Integrable (kernelIFT u))
    (hv : Integrable v) (z : V m) :
    kernelIFT (fun ξ => M (u ξ) (v ξ)) z =
      ∫ y, M (kernelIFT u y) (kernelIFT v (z-y)) := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  have := FiniteDimensional.complete ℂ G
  simp only [kift] at hi ⊢
  rw [ift_eq_ft, ft_bilin M hu hc (integrable_ift_iff.mp hi) hv, ← integral_neg_eq_self,
    ← integral_smul, ← integral_smul]
  congr 1
  funext y
  rw [ift_eq_ft, ift_eq_ft, neg_sub', M.map_smul_of_tower, smul_apply,
    ContinuousLinearMap.map_smul_of_tower]

theorem fleet_bilin {v : Hy (V m → F)} (M : E →L[ℂ] F →L[ℂ] G)
    (hf : Fleet b A n f) (hv : Fleet b B n v) (hm : m ≤ 4) (hn : 16 ≤ n) :
    Ev (∀ z, kernelIFT (fun ξ => M (f ξ) (v ξ)) z =
      ∫ y, M (kernelIFT f y) (kernelIFT v (z-y))) := by
  filter_upwards [fleet_integ hf (by omega), fleet_integ hv (by omega), hf.continuous,
    fleet_integ (fleet_ift (n := 8) (hf.lower hn) hm) (by omega)] with _ hf hv hc hi z
  exact kift_bilin M hf hc hi hv z

end Fourier

/-! ## The base variable

We consider a symbol in a single chart. On the larger cube
(radius 25/64), just Lipschitz base estimates. On 1/8,
Taylor estimates if in the enhanced regime. Like `Profile`
we test pointwise base derivatives (frequency held fixed). -/

variable {r : Hy ℝ} {x y z : Hy (V m)} {a : Hy (V m → V m → E)}

abbrev Wide (x : Hy (V m)) := Ev (‖x‖ ≤ 25/64)
abbrev Small (x : Hy (V m)) := Ev (‖x‖ ≤ 1/8)

theorem widen (hx : Small x) : Wide x := hx.mono (fun hx => hx.trans (by norm_num))

section
variable [NormedSpace ℝ E]

/-- Base derivative, with frequency as parameter. -/
def dex (u : V m → V m → E) (x ξ : V m) : V m →L[ℝ] E :=
  fderiv ℝ (fun y => u y ξ) x

/-- Base derivative applied to a vector. -/
def dx (u : V m → V m → E) (x v ξ : V m) : E := dex u x ξ v

/-- Taylor remainder in the base. -/
def tailX (u : V m → V m → E) (x y : V m) : V m → E := u y - u x - dx u x (y-x)

structure Panel (b : Budget) (A r : Hy ℝ) (n k : ℕ) (a : Hy (V m → V m → E)) : Prop where
  fleet {x : Hy (V m)} : Wide x → Fleet b A n (a x)
  lip {x y : Hy (V m)} : Wide x → Wide y → Fleet b (A * r * ‖x-y‖) n (a x - a y)
  quad {x y : Hy (V m)} (hk : 2 ≤ k) : Small x → Small y →
    Fleet b (A * r^2 * ‖y-x‖^2) n (tailX a x y)
  diff {x : Hy (V m)} (hk : 2 ≤ k) : Small x →
    Ev (∀ ξ, DifferentiableAt ℝ (fun y => a y ξ) x)

theorem Panel.lower {n' : ℕ} (h : Panel b A r n k a) (hn : n' ≤ n) : Panel b A r n' k a where
  fleet hx := (h.fleet hx).lower hn
  lip hx hy := (h.lip hx hy).lower hn
  quad hk hx hy := (h.quad hk hx hy).lower hn
  diff := h.diff

/-! ### Derivative estimates from Taylor remainders -/

private theorem fleet_clm {L : Hy (V m → V m →L[ℝ] E)}
    (h : ∀ v : V m, ‖v‖ ≤ 1 → Fleet b A n (fun ξ => L ξ v)) :
    Fleet b A n L := by
  let M (i : Fin m) : E →L[ℝ] V m →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ (V m) E (ContinuousLinearMap.proj i)
  refine (Fleet.sum (s := Finset.univ) (fun i _ =>
    (h (Pi.single i 1) (by rw [Pi.norm_single, norm_one])).map (M i))).congr (.of_forall ?_)
  intro
  funext ξ
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply, clm_apply_eq_sum (L _)]
  rfl

namespace Panel

variable {t : Hy ℝ}

private def steer (t : ℝ) (x v : V m) : V m := (1-t) • x + t • ((1/8:ℝ) • v)

private theorem steer_small {v : V m} (hv : ‖v‖ ≤ 1) (hx : Small x)
    (ht : Ev (0 < t ∧ t ≤ 1)) : Small (steer t x v) := by
  filter_upwards [hx, ht] with _ hx ht
  have : ‖(1/8:ℝ) • v‖ ≤ 1/8 := by
    simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8), mul_one] using
      mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1/8)
  exact convexOn_univ_norm.convex_le (1/8:ℝ)
    ⟨trivial, hx⟩ ⟨trivial, this⟩ (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..) |>.2

private theorem steer_near (v : V m) (hx : Small x) (hxy : ‖x-y‖ ≲[b] t) :
    ‖steer t x v - y‖ ≲[b] t := by
  have hv : ‖(1/8:ℝ) • v - x‖ ≲[b] 1 :=
    b_sub (.const _) (by unfold Small at hx; ugrow [hx])
  refine b_congr ?_ (b_add hxy ((b_smul (c := t) .rfl hv).trans (by ugrow [])))
  exact .of_forall (by intro; rw [steer, sub_smul, one_smul, smul_sub]; abel)

private theorem steer_gap (t : ℝ) (x v : V m) :
    steer t x v - steer t x 0 = (t/8) • v := by
  simp only [steer, smul_zero, add_sub_add_left_eq_sub, sub_zero, smul_smul,
    ← mul_div_assoc, mul_one]

private def slope (u : V m → V m → E) (t : ℝ) (x v : V m) : V m → E :=
  (8/t) • (u (steer t x v) - u (steer t x 0))

/-- Approximate a derivative by a first difference. We steer into
the cube and can thus probe also near a corner. The approximation
works simultaneously for nearby base points. -/
private theorem slope_error (h : Panel b A r n k a) (hk : 2 ≤ k) (hx : Small x)
    (ht : Ev (0 < t ∧ t ≤ 1)) {v : V m} (hv : ‖v‖ ≤ 1)
    (hy : Small y) (hxy : ‖x-y‖ ≲[b] t) :
    Fleet b (A * r^2 * t) n (slope a t x v - dx a y v) := by
  have hs (v : V m) (hv : ‖v‖ ≤ 1) :
      Fleet b (A * r^2 * t^2) n (tailX a y (steer t x v)) :=
    (h.quad hk hy (steer_small hv hx ht)).mono (by ugrow [steer_near v hx hxy])
  refine (((hs v hv).sub (hs 0 (by simp))).const_smul (c := 8/t) .rfl).adjust
    (by ugrow []) le_rfl |>.congr ?_
  filter_upwards [ht] with _ ht
  funext ξ
  simp only [slope, tailX, dx, Pi.smul_apply, Pi.sub_apply]
  rw [sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    steer_gap, smul_sub, map_smul, smul_smul, div_mul_div_cancel₀ ht.1.ne', div_self (by norm_num),
    one_smul]

theorem dex_bound (h : Panel b A r n k a) (hk : 2 ≤ k) (hr : Ev (1 ≤ r))
    (hx : Small x) :
    Fleet b (A * r) n (dex a x) := by
  apply fleet_clm
  intro v hv
  have ht : Ev (0 < r⁻¹ ∧ r⁻¹ ≤ 1) := by ugrow [hr]
  have e := h.slope_error hk hx ht hv hx (b_zero' (.of_forall (sub_self _)))
  have hs : Fleet b (A * r) n (slope a r⁻¹ x v) := by
    refine ((h.lip (widen (steer_small hv hx ht))
      (widen (steer_small (v := 0) (by simp) hx ht))).const_smul .rfl).mono ?_
    simp only [steer_gap, norm_smul, Real.norm_eq_abs]
    ugrow []
  exact (hs.sub (e.mono (by ugrow []))).congr (.of_forall (sub_sub_cancel ..))

theorem dex_lip (h : Panel b A r n k a) (hk : 2 ≤ k) (hx : Small x) (hy : Small y) :
    Fleet b (A * r^2 * ‖x-y‖) n (dex a x - dex a y) := by
  by_cases he : Ev (x = y)
  · exact Fleet.zero.congr (he.mono fun e => by rw [e, sub_self])
  have ht : Ev (0 < ‖x-y‖ ∧ ‖x-y‖ ≤ 1) := by
    filter_upwards [ev_not.mpr he, hx, hy] with _ he hx hy
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr he),
      (norm_sub_le ..).trans ((add_le_add hx hy).trans (by norm_num))⟩
  apply fleet_clm
  intro v hv
  have e := h.slope_error hk hx ht hv hx (b_zero' (.of_forall (sub_self _)))
  exact ((h.slope_error hk hx ht hv hy .rfl).sub e).congr
    (.of_forall (sub_sub_sub_cancel_left ..))

theorem dx_bound (h : Panel b A r n k a) (hk : 2 ≤ k) (hr : Ev (1 ≤ r))
    (hx : Small x) (v : Hy (V m)) :
    Fleet b (A*r*‖v‖) n (dx a x v) :=
  ((h.dex_bound hk hr hx).bilinear_const (ContinuousLinearMap.apply ℝ E) (c := v) .rfl).mono
    (by ugrow [])

theorem dx_lip (h : Panel b A r n k a) (hk : 2 ≤ k)
    (hx : Small x) (hy : Small y) (v : Hy (V m)) :
    Fleet b (A*r^2*‖x-y‖*‖v‖) n (dx a x v - dx a y v) :=
  ((h.dex_lip hk hx hy).bilinear_const (ContinuousLinearMap.apply ℝ E) (c := v) .rfl).mono
    (by ugrow [])

end Panel

end

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem derivative_quad {g : Hy (F → E)} {x : Hy F} {L : Hy (F →L[ℝ] E)} {s : Hy (Set F)}
    (hs : Ev (s ∈ nhds x)) (h : ∀ y : Hy F, Ev (y ∈ s) →
      ‖g y - g x - L (y-x)‖ ≲[b] A * ‖y-x‖^2) :
    Ev (HasFDerivAt g L x) := by
  obtain ⟨C, _, _, hh⟩ := b.uniform (fun y => y ∈ s)
    (fun y => ‖g y - g x - L (y-x)‖) (fun y => A * ‖y-x‖^2) h
  filter_upwards [hs, hh] with _ hs hh
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hc₀ : ContinuousAt (fun y => C * |A| * ‖y-x‖) x := by fun_prop
  filter_upwards [hs, hc₀.eventually (ge_mem_nhds (a := c) (by simpa using hc))] with y hy hyn
  refine (le_abs_self _).trans ((hh y hy).trans ?_)
  rw [abs_mul, abs_pow, abs_norm, sq, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hyn (norm_nonneg _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_lip {g : Hy (F → E)} {x : Hy F} {s : Hy (Set F)}
    (hs : Ev (s ∈ nhds x))
    (h : ∀ y : Hy F, Ev (y ∈ s) → ‖g y - g x‖ ≲[b] A * ‖y-x‖) :
    Ev (ContinuousAt g x) := by
  obtain ⟨C, _, _, hh⟩ := b.uniform (fun y => y ∈ s)
    (fun y => ‖g y - g x‖) (fun y => A * ‖y-x‖) h
  filter_upwards [hs, hh] with _ hs hh
  rw [ContinuousAt, Metric.tendsto_nhds]
  have cg : ContinuousAt (fun y => C * |A * ‖y-x‖|) x := by fun_prop
  intro ε hε
  filter_upwards [hs, cg.eventually (gt_mem_nhds (a := ε) (by simpa using hε))] with y hy hlt
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((le_abs_self _).trans (hh y hy)) hlt

/-- Joint differentiability, even at a corner of the small cube. -/
theorem Panel.differentiable (h : Panel b A r n k a) (hk : 2 ≤ k) (hn : 1 ≤ n) (hx : Small x)
    (ξ : Hy (V m)) :
    Ev (DifferentiableAt ℝ (Function.uncurry a) (x,ξ)) := by
  let g : Hy (V m × V m → E) := fun z =>
    (a z.1 - a x) z.2 - (a z.1 - a x) ξ
  have hg : Ev (HasFDerivAt g (0 : _ →L[ℝ] E) (x,ξ)) := by
    have hs : Ev ({z : V m × V m | ‖z.1‖ ≤ 25/64} ∈ nhds (x,ξ)) :=
      hx.mono fun h => continuous_fst.norm.continuousAt.eventually
        (ge_mem_nhds (lt_of_le_of_lt h (by norm_num)))
    apply derivative_quad (b := b) (A := A*r) hs
    intro y hy
    have hh := fleet_lip (h.lip hy (widen hx)) hn y.2 ξ
    simp only [g, sub_self, zero_apply, sub_zero]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact hh.trans (by aprice [])
  filter_upwards [hg, h.diff hk hx, (h.fleet (widen hx)).contDiff] with _ hg hd hc
  have h₀ := hg.differentiableAt
  have h₁ : DifferentiableAt ℝ (fun z => a z.1 ξ) (x,ξ) :=
    (hd ξ).comp (f := Prod.fst) (x,ξ) differentiableAt_fst
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have h₂ : DifferentiableAt ℝ (fun z => a x z.2) (x,ξ) :=
    (hc.differentiable hn' ξ).comp (f := Prod.snd) (x,ξ) differentiableAt_snd
  have e : Function.uncurry a = fun z => g z + a z.1 ξ + a x z.2 - a x ξ := by
    funext z; simp only [g, Pi.sub_apply, Function.uncurry]; abel
  rw [e]
  exact ((h₀.add h₁).add h₂).sub_const _

end

section

/-! ## Kernel profiles -/

variable [NormedSpace ℂ E]

/-- The profile in displacement space associated to a symbol. -/
def transform (a : V m → V m → E) (x : V m) : V m → E := kernelIFT (a x)

attribute [irreducible] dex dx tailX transform

theorem Panel.d_transform (h : Panel b A r n k a) (hk : 2 ≤ k) (hr : Ev (1 ≤ r))
    (hn : m < n) (hx : Small x) :
    Ev (∀ z, DifferentiableAt ℝ (fun y => transform a y z) x ∧
      ∀ v, dx (transform a) x v z = kernelIFT (dx a x v) z) := by
  have hi : Ev (∀ y, ‖y‖ ≤ 25/64 → Integrable (a y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => fleet_integ (h.fleet hy) hn
  obtain ⟨C, _, _, hl⟩ := b.uniform (fun z : V m × V m => ‖z.1‖ ≤ 25/64)
    (fun z => ‖a z.1 z.2 - a x z.2‖)
    (fun z => A*r*‖z.1-x‖/(1 + ‖z.2‖)^n)
    (fun z hz => (h.lip hz (widen hx)).val z.2)
  filter_upwards [hx, hi, hl, h.diff hk hx, fleet_integ (h.dex_bound hk hr hx) hn]
    with _ hx hi hl hd hd' z
  let s : Set (V m) := {y | ‖y‖ ≤ 25/64}
  have hs : s ∈ nhds x :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_of_le_of_lt hx (by norm_num)))
  let f (y ξ : V m) := cis (ξ ⬝ᵥ z) • a y ξ
  let f' (ξ : V m) := cis (ξ ⬝ᵥ z) • dex a x ξ
  have hf y (hy : y ∈ s) : Integrable (f y) :=
    integrable_ift_integrand (hi y hy) z
  have hf' : Integrable f' := integrable_ift_integrand hd' z
  have deriv (ξ) : HasFDerivAt (fun y => f y ξ) (f' ξ) x := by
    unfold f f' dex
    exact (hd ξ).hasFDerivAt.const_smul _
  have hl' (ξ) (y) (hy : y ∈ s) :
      ‖f y ξ - f x ξ‖ ≤ C * |A*r| * ((1+‖ξ‖)^n)⁻¹ * ‖y-x‖ := by
    unfold f
    rw [← smul_sub, norm_smul, norm_cis, one_mul]
    apply (le_abs_self _).trans
    apply (hl (y,ξ) hy).trans
    dsimp only
    rw [abs_div, abs_of_pos (show 0 < (1+‖ξ‖)^n by positivity), abs_mul, abs_norm,
      div_eq_mul_inv, mul_right_comm |A*r|, ← mul_assoc, ← mul_assoc]
  have hg := (hasFDerivAt_integral_of_dominated_loc_of_lip' hs
    (fun y hy => (hf y hy).aestronglyMeasurable) (hf x (mem_of_mem_nhds hs))
    hf'.aestronglyMeasurable (.of_forall hl') ((int_tail hn).const_mul _)
    (.of_forall deriv)).2
  have hfinal : HasFDerivAt (fun y => transform a y z)
      ((((2 * Real.pi)^Fintype.card (Fin m))⁻¹) • ∫ ξ, f' ξ) x := by
    simp only [transform, kift, ift]
    exact hg.const_smul _
  refine ⟨hfinal.differentiableAt, fun v => ?_⟩
  rw [dx, dex, hfinal.fderiv, smul_apply, ContinuousLinearMap.integral_apply hf', kift, ift]
  unfold dx
  rfl

theorem fleet_transform_sub {u v : Hy (V m → E)}
    (h : Fleet b A (n+8) (u-v)) (hm : m ≤ 4)
    (hu : Ev (Integrable u)) (hv : Ev (Integrable v)) :
    Fleet b A n (kernelIFT u - kernelIFT v) := by
  refine (fleet_ift h hm).congr ?_
  filter_upwards [hu, hv] with _ hu hv
  rw [kift]
  exact funext (ift_sub hu hv)

theorem Panel.transform_panel (h : Panel b A r (n+8) k a) (hr : Ev (1 ≤ r)) (hm : m ≤ 4) :
    Panel b A r n k (transform a) := by
  have hn : m < n+8 := by omega
  refine ⟨fun hx => ?_, fun hx hy => ?_, fun hk hx hy => ?_, fun hk hx => ?_⟩
  · simp only [transform]
    exact fleet_ift (h.fleet hx) hm
  · simp only [transform]
    exact fleet_transform_sub (h.lip hx hy) hm (fleet_integ (h.fleet hx) hn)
      (fleet_integ (h.fleet hy) hn)
  · rename_i x y
    refine (fleet_ift (h.quad hk hx hy) hm).congr ?_
    filter_upwards [fleet_integ (h.fleet (widen hx)) hn, fleet_integ (h.fleet (widen hy)) hn,
      fleet_integ (h.dx_bound hk hr hx (y-x)) hn, h.d_transform hk hr hn hx]
      with _ ix iy id hd
    funext z
    simp only [tailX, Pi.sub_apply]
    rw [(hd z).2]
    simp only [transform, kift]
    exact (ift_sub (iy.sub ix) id z).trans (congrArg (· - _) (ift_sub iy ix z))
  · exact (h.d_transform hk hr hn hx).mono fun g z => (g z).1

end

/-! ## Taylor and changes of frequency -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

private theorem center_cont {x : Hy E} {f : Hy (E → F)}
    (hf : JetAt b n 1 (fun y => f y - f x) x) : Ev (ContinuousAt f x) := by
  filter_upwards [hf.cd] with _ hf
  simpa only [sub_add_cancel] using hf.continuousAt.add_const (f x)

/-- Jet estimate of a Taylor remainder evaluated on two functions.
A companion to `JetAt.comp_sub_centered`; again based on segment
averaging. -/
theorem jet_taylor [CompleteSpace G] {x : Hy E} {f g : Hy (E → F)} {a : Hy (F → G)}
    (hfg : JetAt b n A (fun y => f y - g y) x)
    (hf : JetAt b n 1 (fun y => f y - f x) x)
    (hg : JetAt b n 1 (fun y => g y - g x) x)
    (h : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → JetAt b (n+2) B a z) :
    JetAt b n (B*A^2) (fun y => a (f y) - a (g y) - fderiv ℝ a (g y) (f y - g y)) x := by
  have hc : JetAt b n (B*A) (fun y => chord a (f y,g y) - chord a (g y,g y)) x := by
    apply JetAt.comp_sub_centered (f := fun y => (f y,g y)) (g := fun y => (g y,g y)) _
      (hf.prodMk hg) (hg.prodMk hg) _ (.const _)
    · change JetAt b n A (fun y => (f y - g y, g y - g y)) x
      simp only [sub_self]
      exact hfg.prodMk .zero
    · intro z hz
      change JetAt _ _ _ _ (z.1,z.2)
      refine .chord fun w hw => h w ?_
      filter_upwards [hz, hw] with _ hz hw
      have hs := convex_segment (𝕜 := ℝ) (f x) (g x)
      have hl := left_mem_segment ℝ (f x) (g x)
      have hr := right_mem_segment ℝ (f x) (g x)
      have hz' := (hs.prod hs).segment_subset ⟨hl,hr⟩ ⟨hr,hr⟩ hz
      exact hs.segment_subset hz'.1 hz'.2 hw
  simp only [sq, ← mul_assoc]
  apply (hc.clm_apply hfg (.const _)).congr
  have hc1 : Ev (∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 a z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      (h _ hz).cd.mono fun hz => hz.of_le (by exact_mod_cast (show 1 ≤ n+2 by omega))
  filter_upwards [hc1, center_cont hf, center_cont hg] with _ hc1 hf hg
  filter_upwards [(hf.prodMk_nhds hg).eventually (eventually_chord_apply_sub hc1)] with y he
  rw [sub_apply, he, chord_diag]

theorem b_taylor [CompleteSpace F] {f : Hy (E → F)} {x y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 2 A f z) :
    ‖f x - f y - fderiv ℝ f y (x-y)‖ ≲[b] A * ‖x-y‖^2 := by
  have hc (v : Hy E) : JetAt b 0 1 (fun _ : ℝ => v-v) 0 := by
    simp only [sub_self]
    exact .zero
  exact (jet_taylor (f := fun _ => x) (g := fun _ => y) (.const .rfl) (hc x) (hc y) h).val

theorem b_apply {L : Hy (E →L[ℝ] F)} {x : Hy E} (h : ‖L‖ ≲[b] A) (hx : ‖x‖ ≲[b] B) :
    ‖L x‖ ≲[b] A * B :=
  (b_le (.of_forall (L.le_opNorm x))).trans (h.mul hx)

theorem jet_clm {L : Hy (E →L[ℝ] F)} (h : ‖L‖ ≲[b] A) (n : ℕ) (x : Hy E) :
    JetAt b n (A * (1+‖x‖)) (fun y => L y) x :=
  JetAt.of_clm (h.trans (by ugrow [])) (b_apply h (by ugrow []))

/-- Uniformly well-conditioned frequency change. -/
structure Tempered (b : Budget) (L : Hy (V m →L[ℝ] V m)) : Prop where
  upper : ‖L‖ ≲[b] 1
  lower (ξ : Hy (V m)) : ‖ξ‖ ≲[b] ‖L ξ‖

variable {L M : Hy (V m →L[ℝ] V m)} {f : Hy (V m → E)}

theorem Tempered.feed (hL : Tempered b L) (hf : Fleet b A n f) :
    Fleet b A n (fun ξ => f (L ξ)) := hf.comp_clm hL.upper hL.lower

theorem tail_pay (n j : ℕ) (A B X : Hy ℝ) :
    A/(1+X)^(n+j) * (B*(1+X))^j ≲[b] A*B^j/(1+X)^n := by
  simp only [pow_add, mul_pow]
  ugrow []

omit [NormedSpace ℝ E] in
theorem tail_pay_one (n : ℕ) (A B : Hy ℝ) (ξ : Hy E) :
    A/(1+‖ξ‖)^(n+1) * (B*(1+‖ξ‖)) ≲[b] A*B/(1+‖ξ‖)^n := by
  simpa only [pow_one] using tail_pay (b := b) n 1 A B ‖ξ‖

/-- One infinitesimal linear change of frequencies on a symbol. -/
theorem fleet_pitch (hf : Fleet b A (n+1) f) (hL : Tempered b L) (hM : ‖M‖ ≲[b] B) :
    Fleet b (A*B) n (fun ξ => fderiv ℝ f (L ξ) (M ξ)) := by
  intro ξ
  have hd : JetAt b n (A/(1+‖ξ‖)^(n+1)) (fderiv ℝ f) (L ξ) :=
    (hf _).fderiv.mono (bound_with_tail .rfl (.of_forall (norm_nonneg _))
      (.of_forall (norm_nonneg _)) le_rfl (by ugrow [hL.lower ξ]))
  exact ((hd.comp_centered (jetAt_centered_clm hL.upper) (.const _)).clm_apply
    (jet_clm hM n ξ) (.const _)).mono (tail_pay_one ..)

private theorem segment_decay (hf : Fleet b A n f) (hL : Tempered b L)
    (hLM : ‖L-M‖ ≲[b] B) (hB : ¬ 1 ≲[b] B)
    (ξ : Hy (V m)) (z : Hy (V m)) (hz : Ev (z ∈ segment ℝ (L ξ) (M ξ))) :
    JetAt b n (A/(1+‖ξ‖)^n) f z := by
  have h₁ : ‖L ξ - z‖ ≲[b] B*‖ξ‖ :=
    (b_le (hz.mono fun hz => by
      rw [norm_sub_rev]
      simpa only [sub_apply, norm_sub_rev (M ξ)] using norm_sub_le_of_mem_segment hz)).trans
      (b_apply hLM .rfl)
  refine (hf z).mono (bound_with_tail .rfl (.of_forall (norm_nonneg _))
    (.of_forall (norm_nonneg _)) le_rfl ?_)
  have h₂ : Ev (‖L ξ‖ ≤ ‖L ξ - z‖ + ‖z‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [h₂, h₁, hB, hL.lower ξ]

theorem fleet_feed_sub [CompleteSpace E] (hf : Fleet b A (n+1) f)
    (hL : Tempered b L) (hM : Tempered b M) (hLM : ‖L-M‖ ≲[b] B) :
    Fleet b (A*B) n (fun ξ => f (L ξ) - f (M ξ)) := by
  by_cases hB : 1 ≲[b] B
  · exact ((hL.feed hf).sub (hM.feed hf)).adjust (by ugrow [hB]) (Nat.le_succ _)
  intro ξ
  exact (JetAt.comp_sub_centered (f := fun ξ => L ξ) (g := fun ξ => M ξ)
    (jet_clm hLM n ξ) (jetAt_centered_clm hL.upper) (jetAt_centered_clm hM.upper)
    (segment_decay hf hL hLM hB ξ) (.const _)).mono (tail_pay_one ..)

theorem fleet_feed_taylor [CompleteSpace E] (hf : Fleet b A (n+2) f)
    (hL : Tempered b L) (hM : Tempered b M) (hLM : ‖L-M‖ ≲[b] B) :
    Fleet b (A*B^2) n (fun ξ => f (L ξ) - f (M ξ) - fderiv ℝ f (M ξ) (L ξ - M ξ)) := by
  by_cases hB : 1 ≲[b] B
  · have hf' := hf.lower (Nat.le_succ _)
    exact ((fleet_feed_sub hf' hL hM hLM).sub (fleet_pitch hf' hM hLM)).mono (by ugrow [hB])
  intro ξ
  exact (jet_taylor (f := fun ξ => L ξ) (g := fun ξ => M ξ)
    (jet_clm hLM n ξ) (jetAt_centered_clm hL.upper) (jetAt_centered_clm hM.upper)
    (segment_decay hf hL hLM hB ξ)).mono (tail_pay n 2 _ _ _)

theorem wide_segment (hx : Wide x) (hy : Wide y)
    (hz : Ev (z ∈ segment ℝ x y)) : Wide z := by
  filter_upwards [hx, hy, hz] with _ hx hy hz
  exact ((convexOn_univ_norm.convex_le (25/64:ℝ)).segment_subset ⟨trivial,hx⟩ ⟨trivial,hy⟩ hz).2

theorem small_segment (hx : Small x) (hy : Small y)
    (hz : Ev (z ∈ segment ℝ x y)) : Small z := by
  filter_upwards [hx, hy, hz] with _ hx hy hz
  exact ((convexOn_univ_norm.convex_le (1/8:ℝ)).segment_subset ⟨trivial,hx⟩ ⟨trivial,hy⟩ hz).2

structure Reframe (b : Budget) (T : Hy (V m → V m →L[ℝ] V m)) : Prop where
  jet {x : Hy (V m)} : Wide x → JetAt b 2 1 T x
  tame {x : Hy (V m)} : Wide x → Tempered b (T x)

variable {T : Hy (V m → V m →L[ℝ] V m)}

theorem Reframe.lip (h : Reframe b T) (hx : Wide x) (hy : Wide y) :
    ‖T x - T y‖ ≲[b] ‖x-y‖ := by
  simpa only [one_mul] using mvt (fun _ hz =>
    (h.jet (wide_segment hy hx hz)).of_le (.of_forall (Nat.le_succ _)))

theorem Reframe.quad (h : Reframe b T) (hx : Wide x) (hy : Wide y) :
    ‖T y - T x - fderiv ℝ T x (y-x)‖ ≲[b] ‖y-x‖^2 := by
  simpa only [one_mul] using b_taylor (fun _ hz => h.jet (wide_segment hy hx hz))

theorem reframe_sub [CompleteSpace E] (h : Reframe b T)
    (hr : Ev (1 ≤ r)) (hx : Wide x) (hy : Wide y)
    {u v : Hy (V m → E)} (hf : Fleet b A (n+1) v)
    (hl : Fleet b (A*r*‖x-y‖) n (u-v)) :
    Fleet b (A*r*‖x-y‖) n (fun ξ => u (T x ξ) - v (T y ξ)) :=
  (((h.tame hx).feed hl).add
    ((fleet_feed_sub hf (h.tame hx) (h.tame hy) (h.lip hx hy)).mono (by ugrow [hr]))).congr
    (.of_forall (funext fun _ => sub_add_sub_cancel ..))

/-- Base-dependent substitution for frequency. -/
def feedX (u : V m → V m → E) (T : V m → V m →L[ℝ] V m) (x ξ : V m) : E :=
  u x (T x ξ)

theorem joint_deriv {f : E → F → G} {x : E} {y : F}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x,y)) (v : E) (w : F) :
    fderiv ℝ (Function.uncurry f) (x,y) (v,w) =
      fderiv ℝ (fun z => f z y) x v + fderiv ℝ (f x) y w := by
  have d₁ := hf.hasFDerivAt.comp (f := fun z => (z,y)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have d₂ := hf.hasFDerivAt.comp (f := fun z => (x,z)) y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  change HasFDerivAt (fun z => f z y) _ _ at d₁
  change HasFDerivAt (f x) _ _ at d₂
  rw [d₁.fderiv, d₂.fderiv, show (v,w) = (v, (0:F)) + ((0:E), w) by simp, map_add]
  rfl

theorem Panel.dx_feed (h : Panel b A r n k a) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hT : Reframe b T) (hx : Small x) :
    Ev (∀ ξ, DifferentiableAt ℝ (fun y => feedX a T y ξ) x ∧
      ∀ v, dx (feedX a T) x v ξ =
        dx a x v (T x ξ) + fderiv ℝ (a x) (T x ξ) (fderiv ℝ T x v ξ)) := by
  apply ev_forall.mpr
  intro ξ
  filter_upwards [(hT.jet (widen hx)).cd, h.differentiable hk hn hx (T x ξ)] with _ ht hd
  have hu := (ContinuousLinearMap.apply ℝ (V m) ξ).hasFDerivAt.comp x
    (ht.differentiableAt (by simp)).hasFDerivAt
  have hf := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu)
  change HasFDerivAt (fun y => feedX a T y ξ) _ _ at hf
  refine ⟨hf.differentiableAt, fun v => ?_⟩
  rw [dx, dex, hf.fderiv, dx, dex]
  exact joint_deriv hd v _

omit [NormedSpace ℝ E] in
private theorem panel_reframe_sum (b a d c e f g : E) :
    b-a-d + (c-e-(b-a)) + (e-a-f) + (f-g) = c-a-(d+g) := by abel

theorem Panel.feed [CompleteSpace E] (h : Panel b A r (n+2) k a)
    (hr : Ev (1 ≤ r)) (hT : Reframe b T) : Panel b A r n k (feedX a T) where
  fleet hx := (hT.tame hx).feed ((h.fleet hx).lower (by omega))
  lip hx hy := reframe_sub hT hr hx hy ((h.fleet hy).lower (by omega))
    ((h.lip hx hy).lower (by omega))
  diff hk hx := (h.dx_feed hk (by omega) hT hx).mono fun hd ξ => (hd ξ).1
  quad {x y} hk hx hy := by
    have wx := widen hx
    have wy := widen hy
    have tx := hT.tame wx
    have ty := hT.tame wy
    have ax := h.fleet wx
    have tl := hT.lip wy wx
    -- Four terms: remainder in base, mixed difference,
    -- remainder of the frequency change and remainder from T.
    have h₁ := (tx.feed (h.quad hk hx hy)).lower (show n ≤ n+2 by omega)
    have h₂ := fleet_feed_sub (n := n) ((h.lip wy wx).lower (by omega)) ty tx tl
    have h₃ := fleet_feed_taylor ax ty tx tl
    have h₄ := fleet_pitch (n := n) (ax.lower (by omega)) tx (hT.quad wx wy)
    refine (((h₁.add (h₂.mono (by ugrow [hr]))).add (h₃.mono (by ugrow [hr]))).add
      (h₄.mono (by ugrow [hr]))).congr ?_
    filter_upwards [h.dx_feed hk (by omega) hT hx] with _ hd
    funext ξ
    simp only [tailX, Pi.add_apply, Pi.sub_apply, sub_apply]
    rw [map_sub _ ((T y) ξ - _), (hd ξ).2]
    exact panel_reframe_sum ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single
