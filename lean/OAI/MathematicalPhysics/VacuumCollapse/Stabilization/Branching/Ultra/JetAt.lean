module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.JetAt

open scoped Names

open_stabilization_methods

/-!
# Long-time jets and kernel estimates

## Jets at large cost

A few crude estimates for jets when a large input jet is allowed in a composition,
or the implicit function theorem has bad conditioning. We give explicit dependence
of **powers** on the jet order; all implicit big-O constants may depend freely on
that fixed order. We use the `JetAt` notation throughout.
-/

set_option autoImplicit false

noncomputable section
open scoped SmoothBranching.Ultra.Grow
section
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.JetAt

open Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Hy X} {f : Hy (X → E)} {k : ℕ} {A B : Hy ℝ}

public section

variable {b : Budget} {g : Hy (E → F)}

/-- Crude large-input estimate. -/
theorem comp_large (hf : JetAt b k A f x) (hg : JetAt b k B g (f x)) (hA : 1 ≲[b] A) :
    JetAt b k (B * A ^ k) (fun y => g (f y)) x := by
  apply of_bound (((Budget.Bound.const _).mul_left hg.bound).mul ((hA.max hf.bound).pow k))
  filter_upwards [hf.cd, hg.cd] with i hf hg
  exact ⟨hg.comp x hf, jnorm_comp hg hf⟩

/-- Crude large-input estimate; we needn't control value at base. -/
theorem comp_large_centered (hf : JetAt b k A (fun y => f y - f x) x)
    (hg : JetAt b k B g (f x)) (hA : 1 ≲[b] A) :
    JetAt b k (B * A ^ k) (fun y => g (f y)) x := by
  have h : JetAt b k B (fun z => g (f x + z)) (f x - f x) :=
    JetAt.comp_add_left _ (hg.congr_point (.of_forall (by intro; rw [sub_self, add_zero])))
  simpa only [add_sub_cancel] using hf.comp_large h hA

theorem minus_base {n : Hy ℕ} (hf : JetAt b n A f x) :
    JetAt b n A (fun y => f y - f x) x :=
  hf.sub (.const hf.val)

theorem of_minus_base {n : Hy ℕ} (hf : JetAt b n A (fun y => f y - f x) x)
    (hv : ‖f x‖ ≲[b] A) : JetAt b n A f x := by
  simpa only [sub_add_cancel] using hf.add (.const hv)

theorem cd_of_sub_const {n : Hy ℕ} {c : Hy E} (hf : JetAt b n A (fun y => f y - c) x) :
    Ev (ContDiffAt ℝ n f x) :=
  hf.cd.mono fun hi => by
    simpa only [sub_add_cancel] using hi.add (g := fun _ => c) contDiffAt_const

theorem fderiv_of_sub_const {n : Hy ℕ} {c : Hy E}
    (hf : JetAt b (n+1) A (fun y => f y - c) x) :
    JetAt b n A (fderiv ℝ f) x :=
  hf.fderiv.congr (.of_forall (Eventually.of_forall fun _ => (fderiv_sub_const _).symm))

theorem zero_swing (h : Ev (ContDiffAt ℝ (0 : ℕ) f x)) :
    JetAt b 0 A (fun y => f y - f x) x := by
  refine ⟨h.mono (fun hi => hi.sub contDiffAt_const), ?_⟩
  simp only [jnorm_zero, sub_self, norm_zero]
  exact .zero

private theorem ev_fd {m : ℕ} {u : X → E} {z : X}
    (h : ContDiffAt ℝ (m+1 : ℕ) u z) :
    ∀ᶠ y in 𝓝 z, HasFDerivAt u (fderiv ℝ u y) y :=
  (h.eventually (by simp)).mono fun _ hi =>
    (hi.differentiableAt (by simp)).hasFDerivAt

private theorem comp_swing_step
    (hf : JetAt b (k+1) A (fun y => f y - f x) x)
    (hg : Ev (ContDiffAt ℝ (k+1 : ℕ) g (f x)))
    (hd : JetAt b k B (fun y => fderiv ℝ g (f y)) x) :
    JetAt b (k+1) (B * A) (fun y => g (f y) - g (f x)) x := by
  have h := hd.bilinear (.compL ℝ X E F) hf.fderiv_of_sub_const (.const _)
  refine of_hasFDerivAt h ?_ ?_
  · simp only [sub_self, norm_zero]; exact .zero
  filter_upwards [hf.cd_of_sub_const, hg] with i hf hg
  filter_upwards [ev_fd hf, hf.continuousAt.eventually (ev_fd hg)] with y hf hg
  exact (hg.comp y hf).sub_const _

/-- Gain linear smallness on the swing when inner variation is small. -/
theorem comp_swing
    (hf : JetAt b k A (fun y => f y - f x) x)
    (hg : JetAt b k B (fun y => g y - g (f x)) (f x)) (ha : A ≲[b] 1) :
    JetAt b k (B * A) (fun y => g (f y) - g (f x)) x := by
  cases k with
  | zero =>
    apply zero_swing (f := fun y => g (f y))
    filter_upwards [hf.cd_of_sub_const, hg.cd_of_sub_const] with i hf hg
    exact hg.comp x hf
  | succ k =>
    refine comp_swing_step hf hg.cd_of_sub_const ?_
    exact hg.fderiv_of_sub_const.comp_centered
      ((hf.mono ha).of_le (.of_forall (Nat.le_succ _))) (.const _)

open ContinuousLinearMap

/-- Top-order cancellation for products. The second factor vanishes at the point,
so only one fewer jet need be estimated on the first factor. -/
theorem bilinear_vanish (L : E →L[ℝ] F →L[ℝ] G)
    {u : Hy (X → F)}
    (hc : Ev (ContDiffAt ℝ k f x)) (hf : ∀ j : ℕ, j < k → JetAt b j A f x)
    (hu : JetAt b k B u x) (hz : Ev (u x = 0)) :
    JetAt b k (A * B) (fun y => L (f y) (u y)) x := by
  induction k generalizing E G
  all_goals
    have h₀ : ‖L (f x) (u x)‖ ≲[b] A * B :=
      (.trans (.of_ev_eq (hz.mono fun hi => by rw [hi, map_zero, norm_zero])) .zero)
  case zero =>
    refine ⟨?_, by simpa only [jnorm_zero]⟩
    filter_upwards [hc, hu.cd] with i hc hu
    exact (L.contDiff.comp_contDiffAt x hc).clm_apply hu
  case succ k ih _ _ _ _ =>
    have h₁ := ((hf k k.lt_succ_self).map L).bilinear (.compL ℝ X F G) hu.fderiv (.const _)
    have h₂ := ih ((compL ℝ X E G) ∘L L.flip).flip
      (hc.mono fun hi => hi.fderiv_right (Nat.cast_succ _).ge)
      (fun j hj => (hf _ (Nat.succ_lt_succ hj)).fderiv)
      (hu.of_le (.of_forall k.le_succ))
    refine of_hasFDerivAt (h₁.add h₂) h₀ ?_
    filter_upwards [hc, hu.cd] with i hc hu
    filter_upwards [ev_fd hc, ev_fd hu] with y hf hu
    exact (L.hasFDerivAt.comp y hf).clm_apply hu

/-! ## Zoom around a (possibly expensive) point -/

def glass (a : X) (r : ℝ) (y : X) := a + r • (y - a)

theorem cd_glass {n : WithTop ℕ∞} (a : X) (r : ℝ) : ContDiff ℝ n (glass a r) :=
  contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))

@[simp] theorem glass_self (a : X) (r : ℝ) : glass a r a = a := by simp [glass]

theorem tendsto_glass (a : X) (r : ℝ) : Tendsto (glass a r) (𝓝 a) (𝓝 a) := by
  simpa only [glass_self] using (cd_glass (n := 0) a r).continuous.tendsto a

theorem cd_comp_glass {n : WithTop ℕ∞} {a : X} {u : X → E} (h : ContDiffAt ℝ n u a) (r : ℝ) :
    ContDiffAt ℝ n (fun y => u (glass a r y)) a :=
  .comp a (by simpa only [glass_self]) (cd_glass ..).contDiffAt

theorem id_minus_base {n : Hy ℕ} : JetAt b n 1 (fun y => y - x) x := by
  refine (of_hasFDerivAt (k := n) (JetAt.const (.const ‖.id ℝ X‖)) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]; exact .zero
  exact .of_forall (Eventually.of_forall fun y => (hasFDerivAt_id y).sub_const _)

variable {r R : Hy ℝ}

theorem glass_swing {n : Hy ℕ} :
    JetAt b n r (fun y => glass x r y - glass x r x) x := by
  simp only [glass_self]
  simp only [glass, add_sub_cancel_left]
  simpa only [mul_one] using (id_minus_base (x := x) (n := n) (b := b)).const_smul (.refl r)

theorem glass_in
    (hf : JetAt b k A (fun y => f y - f x) x) (hr : r ≲[b] 1) :
    JetAt b k (A * r) (fun y => f (glass x r y) - f x) x := by
  simpa only [glass_self] using
    glass_swing.comp_swing (g := f) (B := A) (k := k) (x := x)
      (by simpa only [glass_self]) hr

theorem glass_out
    (hf : JetAt b k A (fun y => f (glass x R⁻¹ y)) x) (hR : 1 ≲[b] R) :
    JetAt b k (A * R ^ k) f x := by
  apply (glass_swing.comp_large_centered (f := glass x R)
    (hf.congr_point (.of_forall (glass_self ..).symm)) hR).congr
  filter_upwards [hR.nz (.of_forall one_ne_zero)] with i hi
  exact Eventually.of_forall fun y => by
    simp only [glass, add_sub_cancel_left, inv_smul_smul₀ hi, add_sub_cancel]

/-! ## Inverse jets

If the composed swing is small, so too is the input swing up to a conditioning
factor. Induct by solving for the top jet from the differential equation; use
top-order cancellation to avoid any bootstrap on jet size. For the general case
first zoom in.
-/

variable {M : Hy (F →L[ℝ] E)}

private theorem inverse_swing
    (hR : 1 ≲[b] R) (hM : ‖M‖ ≲[b] R)
    (hL : Ev (M ∘L fderiv ℝ g (f x) = .id ℝ E))
    (hg : JetAt b k R (fun y => g y - g (f x)) (f x))
    (hf : Ev (ContDiffAt ℝ k f x))
    (hc : JetAt b k (R^3)⁻¹ (fun y => g (f y) - g (f x)) x) :
    JetAt b k (R^2)⁻¹ (fun y => f y - f x) x := by
  induction k with
  | zero => exact zero_swing hf
  | succ k ih =>
    have hle : Ev (k ≤ k+1) := .of_forall k.le_succ
    have hi := ih (hg.of_le hle)
      (hf.mono fun hi => hi.of_le (by exact_mod_cast k.le_succ))
      (hc.of_le hle)
    have hΔ := hi.comp_swing hg.fderiv_of_sub_const.minus_base (by ugrow [hR])
    have hl : ∀ j : ℕ, j < k → JetAt b j (R^2)⁻¹ (fderiv ℝ f) x :=
      fun j hj => (hi.of_le (.of_forall hj)).fderiv_of_sub_const
    have hp : JetAt b k (R^3)⁻¹ (fun y =>
        (fderiv ℝ g (f y) - fderiv ℝ g (f x)) ∘L fderiv ℝ f y) x :=
      (bilinear_vanish (compL ℝ X E F).flip
        (hf.mono fun hi => hi.fderiv_right (Nat.cast_succ _).ge) hl hΔ
          (.of_forall (sub_self _))).mono (by ugrow [hR])
    have hz := ((JetAt.const hM).bilinear (compL ℝ X F E)
      (hc.fderiv_of_sub_const.sub hp) (.const _))
    refine of_hasFDerivAt (hz.mono (by ugrow [hR])) ?_ ?_
    · simp only [sub_self, norm_zero]; exact .zero
    filter_upwards [hL, hf, hg.cd_of_sub_const] with i hL hf hg
    filter_upwards [ev_fd hf, hf.continuousAt.eventually (ev_fd hg)] with y hf hg
    apply (hf.sub_const _).congr_fderiv
    change _ = M ∘L (fderiv ℝ (g ∘ f) y - _)
    rw [(hg.comp y hf).fderiv, sub_comp, sub_sub_cancel]
    rw [← comp_assoc, hL, id_comp]

/-- An explicit power cost for recovering input jets from composed jets. -/
theorem inverse_large
    (hR : 1 ≲[b] R) (hM : ‖M‖ ≲[b] R)
    (hL : Ev (M ∘L fderiv ℝ g (f x) = .id ℝ E))
    (hg : JetAt b k R (fun y => g y - g (f x)) (f x))
    (hf : Ev (ContDiffAt ℝ k f x))
    (hc : JetAt b k R (fun y => g (f y) - g (f x)) x) :
    JetAt b k (R ^ (4*k)) (fun y => f y - f x) x := by
  have hs := (glass_in (f := fun y => g (f y)) hc (r := (R^4)⁻¹) (by ugrow [hR])).mono
    (B := (R^3)⁻¹) (by ugrow [hR])
  have hu := inverse_swing (k := k) (f := fun y => f (glass x (R^4)⁻¹ y))
    (x := x) (g := g) hR hM
    (by simpa only [glass_self]) (by simpa only [glass_self])
    (hf.mono fun hi => cd_comp_glass hi _) (by simpa only [glass_self])
  simp only [glass_self] at hu
  simp only [pow_mul]
  exact (glass_out (f := fun y => f y - f x) hu (by ugrow [hR])).mono
    (.mul_left (by ugrow [hR]) .rfl)

/-- Reciprocal when the value may be small. -/
theorem inv_real_large {u : Hy (X → ℝ)}
    (hu : JetAt b k R u x) (hi : (u x)⁻¹ ≲[b] R) (hn : Ev (u x ≠ 0))
    (hR : 1 ≲[b] R) :
    JetAt b k (R ^ (2*k+1)) (fun y => (u y)⁻¹) x := by
  have h₁ : JetAt b k (R^2) (fun y => (u x)⁻¹ * u y) x := by
    simpa only [sq, smul_eq_mul] using hu.const_smul hi
  have hi₁ : JetAt b k 1 (fun t : ℝ => t⁻¹) ((u x)⁻¹ * u x) :=
    JetAt.of_compact (s := {1}) isCompact_singleton
      (by rintro t (rfl : t = _); exact contDiffAt_inv ℝ one_ne_zero)
      (hn.mono fun hz => inv_mul_cancel₀ hz)
  have h₂ := (h₁.comp_large hi₁ (by ugrow [hR])).const_smul hi
  simp only [one_mul, smul_eq_mul] at h₂
  simp only [pow_succ' _ (2*k), pow_mul]
  exact h₂.congr (hn.mono fun hz => Eventually.of_forall fun _ => by
    simp only [mul_inv, inv_inv, inv_mul_cancel_left₀ hz])

end
end

/-!
## A jet version of Duhamel

We use explicit backward tests (so we need no assumptions about propagator
costs for evolutions at nearby parameter values). To integrate along the
closed time interval with only a derivative-within on test evolution,
reparameterize via a smooth step.
-/

section
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.JetAt

open Set Filter MeasureTheory
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ}

private def stage (t u : ℝ) := Real.smoothTransition u * t

private theorem stage_cd {n : ℕ} (t : ℝ) : ContDiff ℝ n (stage t) :=
  Real.smoothTransition.contDiff.mul contDiff_const

private theorem stage_mem {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : stage t u ∈ Icc 0 t :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) ht,
    mul_le_of_le_one_left ht (Real.smoothTransition.le_one _)⟩

private theorem stage_deriv_cd (t : ℝ) : ContDiff ℝ k (deriv (stage t)) :=
  .deriv' (by rw [← Nat.cast_succ]; exact stage_cd _)

private theorem via_stage {t u : ℝ} (ht : 0 ≤ t) {f : ℝ → E} {f' : E}
    (h : HasDerivWithinAt f f' (Icc 0 t) (stage t u)) :
    HasDerivAt (fun z => f (stage t z)) (deriv (stage t) u • f') u :=
  hasDerivWithinAt_univ.mp <| h.scomp u
    ((stage_cd (n := 1) t).differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    (fun _ _ => stage_mem ht _)

/-- Equations and regularity for a Duhamel integral. -/
public structure Duhamel (k : ℕ) (x : X) (t : ℝ) (D G : X → ℝ → E)
    (A Q : ℝ → E →L[ℝ] E) : Prop where
  time : 0 ≤ t
  cd_A : ∀ s ∈ Icc 0 t, ContDiffAt ℝ k A s
  cd_G : ∀ s ∈ Icc 0 t, ContDiffAt ℝ k (Function.uncurry G) (x, s)
  state : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 t,
    HasDerivWithinAt (D y) (A s (D y s) + G y s) (Icc 0 t) s
  terminal : Q t = .id ℝ E
  test : ∀ s ∈ Icc 0 t, HasDerivWithinAt Q (-(Q s ∘L A s)) (Icc 0 t) s

private def term (t : ℝ) (Q : ℝ → E →L[ℝ] E) (G : X → ℝ → E) (y : X) (u : ℝ) : E :=
  deriv (stage t) u • Q (stage t u) (G y (stage t u))

section

variable {x : X} {t : ℝ} {D G : X → ℝ → E} {A Q : ℝ → E →L[ℝ] E}
  (h : Duhamel k x t D G A Q)
include h

private theorem term_cd (u : ℝ) :
    ContDiffAt ℝ k (Function.uncurry (term t Q G)) (x, u) := by
  have hA : ContDiff ℝ k (fun u => A (stage t u)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      (h.cd_A _ (stage_mem h.time u)).comp u (stage_cd t).contDiffAt
  have hd := fun u => via_stage h.time (h.test _ (stage_mem h.time u))
  have hQ (n : ℕ) (hn : n ≤ k) : ContDiff ℝ n (fun u => Q (stage t u)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
      exact fun u => (hd u).continuousAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv _ = _ from
        funext fun u => (hd u).deriv]
      refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
      have hn' := Nat.le_of_succ_le hn
      exact (stage_deriv_cd _).smul
        ((ih hn').clm_comp (hA.of_le (by exact_mod_cast hn'))).neg
  exact ((stage_deriv_cd _).comp_contDiffAt _ contDiffAt_snd).smul
    (((hQ k le_rfl).comp_contDiffAt _ contDiffAt_snd).clm_apply
      ((h.cd_G _ (stage_mem h.time u)).comp (x, u) (contDiffAt_fst.prodMk
        ((stage_cd t).comp_contDiffAt _ contDiffAt_snd))))

private theorem formula [CompleteSpace E] :
    ∀ᶠ y in 𝓝 x, D y t = Q 0 (D y 0) + ∫ u in Icc (0:ℝ) 1, term t Q G y u := by
  have hc : ∀ᶠ y in 𝓝 x, ∀ u ∈ uIcc (0:ℝ) 1,
      ContDiffAt ℝ k (Function.uncurry (term t Q G)) (y, u) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ =>
      (term_cd h u).eventually (by simp)
  filter_upwards [h.state, hc] with y hd hc
  have hd' (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun v => Q v (D y v)) (Q s (G y s)) (Icc 0 t) s := by
    simpa only [neg_apply, ContinuousLinearMap.comp_apply, map_add,
      neg_add_cancel_left] using (h.test s hs).clm_apply (hd s hs)
  have hc' : ContinuousOn (term t Q G y) (uIcc 0 1) :=
    fun u hu => ((hc u hu).continuousAt.comp (x := u)
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := term t Q G y)
      (fun u _ => via_stage h.time (hd' _ (stage_mem h.time u))) hc'.intervalIntegrable]
  simp [stage, h.terminal]
end

variable {b : Budget} {x : Hy X} {t : Hy ℝ} {D G : Hy (X → ℝ → E)}
    {A Q : Hy (ℝ → E →L[ℝ] E)} {a c : Hy ℝ}

private theorem stage_bound {u : Hy ℝ} (hu : Ev (u ∈ Icc 0 1)) :
    deriv (stage t) u ≲[b] t := by
  have h : ContDiff ℝ ((0:ℕ) + (1 : WithTop ℕ∞)) Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := 0+1)
  unfold stage
  simp only [deriv_mul_const (h.differentiable (by simp) _)]
  have := (JetAt.of_compact (b := b) isCompact_Icc
    (fun _ _ => h.deriv'.contDiffAt) hu).val
  ugrow [this]

/-- Estimate endpoint parameter jets by initial and forcing budgets with adjoint weights.
Only parameter derivatives at fixed times are estimated. -/
public theorem duhamel [CompleteSpace E] (h : Ev (Duhamel k x t D G A Q))
    (hd : JetAt b k a (fun y => D y 0) x) (hd' : ‖Q 0‖ * a ≲[b] c)
    (hg : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ∃ p : Hy ℝ,
      JetAt b k p (fun y => G y s) x ∧ t * ‖Q s‖ * p ≲[b] c) :
    JetAt b k c (fun y => D y t) x := by
  have hi := setIntegral_compact' (f := term t Q G) (A := c) (b := b)
    (μ := volume) (K := Icc 0 1) (.of_forall (by intro; exact isCompact_Icc))
    (fun u _ => h.mono fun h => term_cd h u)
    (fun u hu => by
      obtain ⟨_, hj, hp⟩ := hg (stage t u) (h.mono fun h => stage_mem h.time _)
      simp only [mul_assoc] at hp
      exact ((hj.clm_comp .rfl).const_smul (stage_bound hu)).mono hp)
  simp only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] at hi
  exact (((hd.clm_comp .rfl).mono hd').add hi).congr (h.mono fun h => formula h)

end

/-!
## Jets for transport kernels

A kernel evolving by right-multiplication. To show decay up to jets we test
against any adjoint evolution, for which pointwise decay on all segments
is sufficient. We may pay a mild power in each pointwise or geometric input.
-/

open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.JetAt

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing E] [NormedAlgebra ℝ E]
  {k : ℕ}

public structure Kernel (k : ℕ) (x : X) (T : ℝ) (K A : X → ℝ → E) : Prop where
  cd_K : ∀ s ∈ Icc 0 T, ContDiffAt ℝ k (Function.uncurry K) (x, s)
  cd_A : ∀ s ∈ Icc 0 T, ContDiffAt ℝ k (Function.uncurry A) (x, s)
  initial : ∀ᶠ y in 𝓝 x, K y 0 = 1
  ode : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 T, HasDerivAt (K y) (K y s * A y s) s

public structure KernelTest (t : ℝ) (B Q : ℝ → E) : Prop where
  terminal : Q t = 1
  ode : ∀ s ∈ Icc 0 t, HasDerivWithinAt Q (-(B s * Q s)) (Icc 0 t) s

private def rm : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.mul ℝ E).flip

private theorem rm_bound (a : E) : ‖rm a‖ ≤ ‖a‖ :=
  (rm a).opNorm_le_bound (norm_nonneg _) fun v =>
    (norm_mul_le v a).trans (mul_comm ..).le

section
variable {x : X} {t T : ℝ} {K A : X → ℝ → E}

private theorem kernel_duhamel {Q} (h : Kernel k x T K A)
    (ht : t ∈ Icc 0 T) (hq : KernelTest t (A x) Q)
    {n} (hn : n ≤ k) :
    Duhamel n x t K (fun y s => K y s * (A y s - A x s))
      (fun s => rm (A x s)) (fun s => rm (Q s)) := by
  have ha (s) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ k (A x) s :=
    (h.cd_A s hs).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have sub := Icc_subset_Icc_right (b := 0) ht.2
  refine ⟨ht.1, fun s hs => (rm.contDiff.comp_contDiffAt s
    (ha s (sub hs))).of_le (by exact_mod_cast hn),
    fun s hs => ?_, h.ode.mono (fun y hy s hs => ?_), ?_, fun s hs => ?_⟩
  · exact ((h.cd_K s (sub hs)).mul ((h.cd_A s (sub hs)).sub
      ((ha s (sub hs)).comp (x, s) contDiffAt_snd))).of_le (by exact_mod_cast hn)
  · apply (hy s (sub hs)).hasDerivWithinAt.congr_deriv
    rw [mul_sub]; exact (add_sub_cancel ..).symm
  · rw [hq.terminal]
    ext v; exact mul_one _
  · apply (rm.hasFDerivAt.comp_hasDerivWithinAt s (hq.ode s hs)).congr_deriv
    rw [map_neg]
    apply congrArg Neg.neg
    ext v; exact (mul_assoc ..).symm

private theorem Kernel.shrink (h : Kernel k x T K A) (r : ℝ) :
    Kernel k x T (fun y => K (glass x r y)) (fun y => A (glass x r y)) where
  cd_K s hs := .comp (g := Function.uncurry K) (x, s)
    (by simpa only [Function.comp_apply, glass_self] using h.cd_K s hs)
    (((cd_glass x r).comp_contDiffAt _ contDiffAt_fst).prodMk contDiffAt_snd)
  cd_A s hs := .comp (g := Function.uncurry A) (x, s)
    (by simpa only [Function.comp_apply, glass_self] using h.cd_A s hs)
    (((cd_glass x r).comp_contDiffAt _ contDiffAt_fst).prodMk contDiffAt_snd)
  initial := (tendsto_glass x r).eventually h.initial
  ode := (tendsto_glass x r).eventually h.ode

end

variable [CompleteSpace E] {b : Budget} {x : Hy X}
  {T R α : Hy ℝ} {K A : Hy (X → ℝ → E)}

/-- Backward kernel tests on all initial subsegments, with a single price R.
Along a backward test from t to s we seek the decay factor exp(-α*(t-s)). -/
@[expose] public def KernelTests (b : Budget) (B : Hy (ℝ → E)) (T α R : Hy ℝ) :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → ∃ Q : Hy (ℝ → E),
    Ev (KernelTest t B Q) ∧
    ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ‖Q s‖ ≲[b] Real.exp (-α * (t-s)) * R

private theorem kernel_small (h : Ev (Kernel k x T K A))
    (tests : KernelTests b (A x) T α R)
    {r : Hy ℝ} (ha : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 T) →
      JetAt b k r (fun y => A y s - A x s) x)
    (hr : T * R * r ≲[b] 1)
    {n : ℕ} (hn : n ≤ k) (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) :
    JetAt b n (Real.exp (-α * t) * R) (fun y => K y t) x := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    obtain ⟨Q, hq, hqbd⟩ := tests t ht
    have hb (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 t)) :
        ‖rm (Q s)‖ ≲[b] Real.exp (-α * (t-s)) * R :=
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (rm_bound _))) (hqbd s hs)
    have hd : Ev (Duhamel n x t K (fun y s => K y s * (A y s - A x s))
        (fun s => rm (A x s)) (fun s => rm (Q s))) := by
      filter_upwards [h, ht, hq] with i h ht hq
      exact kernel_duhamel h ht hq hn
    refine duhamel hd ((const (.const ‖(1 : E)‖)).congr (h.mono Kernel.initial)) ?_ ?_
    · simpa only [mul_one, sub_zero] using hb 0 (ht.mono fun hi => ⟨le_rfl, hi.1⟩)
    intro s hs
    have hsT : Ev (s ∈ Icc 0 T) := by
      filter_upwards [ht, hs] with i ht hs
      exact Icc_subset_Icc_right ht.2 hs
    have hc : Ev (ContDiffAt ℝ n (fun y => K y s) x) := by
      filter_upwards [h, hsT] with i h hsT
      exact ((h.cd_K s hsT).comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (show (n : WithTop ℕ∞) ≤ k by exact_mod_cast hn)
    refine ⟨_, bilinear_vanish (.mul ℝ E) hc (fun j hj => ih j hj (hj.le.trans hn) s hsT)
      ((ha s hsT).of_le (ev_const.mpr hn)) (.of_forall (sub_self _)), ?_⟩
    have he : Ev (Real.exp (-α * (t-s)) * Real.exp (-α * s) = Real.exp (-α * t)) :=
      .of_forall (by intro; rw [← Real.exp_add, ← mul_add, sub_add_cancel])
    have htT : t ≲[b] T := .of_le ht.left ht.right
    ugrow [hb s hs, hr, he, htT]

/-- Parameter jet decay assuming the decay tests, time and coefficient jet
costs all priced by R. -/
public theorem kernel_decay (h : Ev (Kernel k x T K A)) (hT : Ev (0 ≤ T))
    (tests : KernelTests b (A x) T α R)
    (ha : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 T) →
      JetAt b k R (fun y => A y s - A x s) x)
    (ht : T ≲[b] R) (hR : 1 ≲[b] R) :
    JetAt b k (Real.exp (-α * T) * R ^ (3*k+1)) (fun y => K y T) x := by
  simp only [pow_succ' _ (3*k), pow_mul, ← mul_assoc]
  refine glass_out (R := R^3) ?_ (by ugrow [hR])
  refine kernel_small (h.mono fun h => h.shrink _) (by simpa only [glass_self])
    (r := R * (R^3)⁻¹) ?_ (by ugrow [ht, hR]) le_rfl T (hT.mono fun hi => ⟨hi, le_rfl⟩)
  intro s hs
  simp only [glass_self]
  exact glass_in (f := fun y => A y s) (ha s hs) (by ugrow [hR])

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.JetAt
