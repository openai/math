module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Weighted pairing for the torus energy

We define a slot `w k u v` on pairs of complex distributions. For continuous real k
and level-zero u, v this is the real inner product of u with k v. We will need its
physical-space representation, its time derivative, and a commutator estimate when
regularizing.

* To differentiate a pairing of Sobolev paths and a varying weight,
  we work with the multiplication operator (`weight`) itself and
  differentiate in operator norm (`weight_deriv`).
* No periodicity needed here: for k, the multiplication uses its
  values on the fundamental cube; time-differentiability comes from
  joint C¹ on whole slices (hence uniform control on the closed cube).

For the energy argument in `TorusEnergy`. Also used for robustness in Second.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Base

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology
open MeasureTheory Torus
open scoped ComplexConjugate

abbrev S := tor 3
abbrev H := S.Space 0

/-- Weighted level-zero pairing (in Fourier form). -/
def w (k : X 3 → ℝ) (u v : D 3) : ℝ := (S.pair u (mulD (fcr k) v)).re

variable {k l : X 3 → ℝ} {u v : D 3} {A : ℝ}

private theorem compatK (hk : Continuous k) (hu : S.Has 0 u) : Compat (fcr k) u :=
  (has_fcr (memLp_μ hk _)).compat hu (by norm_num)

private theorem memK (hk : Continuous k) (p) :
    MemLp (fun x => (k x : ℂ)) p (μ 3) :=
  memLp_μ (Complex.continuous_ofReal.comp hk) _

private theorem opWeight (hk : Continuous k) (hb : ∀ x ∈ cube 3, |k x| ≤ A) :
    S.Op 0 S 0 (mulD (fcr k)) A :=
  op_fc_mul (memK hk 2).aestronglyMeasurable ((ae_cube 3).mono fun x hx => by simpa using hb x hx)

private theorem opWeightEx (hk : Continuous k) :
    ∃ A, S.Op 0 S 0 (mulD (fcr k)) A := by
  obtain ⟨A, h⟩ := (isBounded_cube 3).isCompact_closure.exists_bound_of_continuousOn hk.continuousOn
  exact ⟨A, opWeight hk fun x hx => h x (subset_closure hx)⟩

open Classical in
private def weight (k : X 3 → ℝ) : H →L[ℝ] H :=
  if h : Continuous k then (opWeightEx h).choose_spec.clm.restrictScalars ℝ else 0

private theorem weight_val (hk : Continuous k) (u : H) :
    (weight k u).val = mulD (fcr k) u.val := by
  rw [weight, dite_eq_left hk]
  rfl

private theorem weight_bound (hk : Continuous k) (hb : ∀ x ∈ cube 3, |k x| ≤ A) :
    ‖weight k‖ ≤ A := by
  rw [weight, dite_eq_left hk]
  exact (opWeight hk hb).norm_clm_le

private theorem weight_sub (hk : Continuous k) (hl : Continuous l) :
    weight (k-l) = weight k - weight l := by
  refine ContinuousLinearMap.ext fun u => HScale.Space.ext ?_
  rw [sub_apply, HScale.Space.val_sub,
    weight_val (hk.sub hl), weight_val hk, weight_val hl]
  have e : fcr (k-l) = fcr k - fcr l := by
    simp only [fcr, Pi.sub_apply, Complex.ofReal_sub]
    exact fc_sub (integrable_μ (Complex.continuous_ofReal.comp hk))
      (integrable_μ (Complex.continuous_ofReal.comp hl))
  rw [e, sub_mulD (compatK hk u.property) (compatK hl u.property)]

private theorem weight_smul (hk : Continuous k) (r : ℝ) :
    weight (r • k) = r • weight k := by
  refine ContinuousLinearMap.ext fun u => HScale.Space.ext ?_
  rw [weight_val (show Continuous (r • k) from continuous_const.smul hk)]
  change _ = ((r : ℂ) • (weight k u)).val
  rw [HScale.Space.val_smul, weight_val hk, ← smul_mulD]
  have e : fcr (r • k) = (r : ℂ) • fcr k := by
    simp only [fcr, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    exact fc_smul (r : ℂ) _
  rw [e]

private theorem inner_pair (u v : H) :
    inner ℝ u v = (S.pair u.val v.val).re := by
  suffices S.pair u.val v.val = inner ℂ u v by rw [this]; rfl
  have e := S.pair_inner (s := 0)
  rw [neg_zero] at e
  exact e u v

private theorem inner_weight (hk : Continuous k) (u v : H) :
    inner ℝ u (weight k v) = w k u.val v.val := by
  rw [inner_pair, weight_val hk]
  rfl

theorem bound_w (hk : Continuous k) (hb : ∀ x, |k x| ≤ A)
    {a b} (hu : S.Bd 0 u a) (hv : S.Bd 0 v b) :
    |w k u v| ≤ a * (A * b) := by
  refine (Complex.abs_re_le_norm _).trans (hu.pair_norm_le ?_)
  rw [neg_zero]
  exact (opWeight hk fun x _ => hb x).bd hv

theorem w_sub (hk : Continuous k) {z} (hu : S.Has 0 u) (hv : S.Has 0 v) (hz : S.Has 0 z) :
    w k u (v-z) = w k u v - w k u z := by
  let x : H := ⟨_, hu⟩
  let y : H := ⟨_, hv⟩
  let z' : H := ⟨_, hz⟩
  have e := inner_weight hk x (y-z')
  rw [map_sub, inner_sub_right, inner_weight hk, inner_weight hk] at e
  exact e.symm

/-! ## Physical pairing -/

/-- Integrable with given integral over the torus. -/
def Mean (f : X 3 → ℝ) (c : ℝ) : Prop := Integrable f (μ 3) ∧ ∫ x, f x ∂μ 3 = c

namespace Mean
variable {f g : X 3 → ℝ} {a b : ℝ}

theorem congr (h : Mean f a) (e : ∀ x, f x = g x) : Mean g a := funext e ▸ h

theorem eq (h : Mean f a) (h' : Mean f b) : a = b := h.2.symm.trans h'.2

theorem add (h : Mean f a) (h' : Mean g b) : Mean (fun x => f x + g x) (a+b) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

theorem mul (h : Mean f a) (r : ℝ) : Mean (fun x => r * f x) (r * a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → X 3 → ℝ} {a : ι → ℝ}
    (h : ∀ i, Mean (f i) (a i)) : Mean (fun x => ∑ i, f i x) (∑ i, a i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ fun i _ => (h i).1]
    exact Finset.sum_congr rfl fun i _ => (h i).2⟩

theorem le (h : Mean f a) (h' : Mean g b) (hle : ∀ x, f x ≤ g x) : a ≤ b := by
  rw [← h.2, ← h'.2]
  exact integral_mono h.1 h'.1 hle

theorem abs_le (h : Mean f a) (h' : Mean g b) (hle : ∀ x, |f x| ≤ g x) : |a| ≤ b := by
  rw [← h.2, ← h'.2]
  exact (abs_integral_le_integral_abs).trans (integral_mono h.1.abs h'.1 hle)

end Mean

/-- Level-zero physical representative. -/
def Rep (f : X 3 → ℂ) (u : D 3) : Prop := MemLp f 2 (μ 3) ∧ fc f = u

theorem Rep.self (hu : S.Has 0 u) : Rep (reprD u) u := ⟨memLp_reprD _, fc_reprD hu⟩

variable {f g : X 3 → ℂ}

theorem Rep.norm_sq (hf : Rep f u) : Mean (fun x => ‖f x‖^2) (S.norm 0 u ^ 2) := by
  refine ⟨hf.1.integrable_norm_pow (by norm_num), ?_⟩
  rw [← hf.2, norm_fc hf.1, Real.sq_sqrt]
  exact integral_nonneg fun x => sq_nonneg _

private theorem s_pair : S.pair u v = pair (conjD u) v :=
  -- Also tor_pair in OffsetAPI.
  ((Equiv.neg _).tsum_eq (fun k => conj (u k) * v k)).symm

/-- Physical-space formula for the pairing. -/
theorem mean_w (hk : Continuous k) (hf : Rep f u) (hg : Rep g v) :
    Mean (fun x => k x * (f x).re * (g x).re + k x * (f x).im * (g x).im) (w k u v) := by
  have h₁ : MemLp (fun x => conj (f x)) 2 (μ 3) := hf.1.star
  have h₂ : MemLp (fun x => (k x : ℂ) * g x) 2 (μ 3) := (memK hk ⊤).mul hg.1
  have e := pair_fc_fc h₁ h₂
  rw [fc_mul (memK hk _) hg.1, fc_conj, hf.2, hg.2] at e
  have h : Integrable (fun x => conj (f x) * ((k x : ℂ) * g x)) (μ 3) :=
    h₁.integrable_mul h₂
  rw [w, s_pair]
  change pair (conjD u) (mulD (fcr k) v) = _ at e
  rw [e]
  exact Mean.congr (f := fun x => (conj (f x) * ((k x : ℂ) * g x)).re)
    ⟨h.re, integral_re h⟩ fun x => by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring

theorem w_symm (hk : Continuous k) (hu : S.Has 0 u) (hv : S.Has 0 v) :
    w k u v = w k v u :=
  (mean_w hk (Rep.self hu) (Rep.self hv)).eq
    ((mean_w hk (Rep.self hv) (Rep.self hu)).congr fun x => by ring)

/-! ## Time dependence -/

variable {k : X 4 → ℝ} {I : Set ℝ} {t : ℝ}

private theorem tk_uniform (h : ∀ x, CAt 1 k (X.cons t x)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ cube 3,
      ‖slice k s x - slice k t x - (s-t) • slice (pd 0 k) t x‖ ≤ ε * ‖s-t‖ := by
  let d := slice (pd 0 k)
  have hi : ∀ᶠ s in 𝓝 t, ∀ x ∈ closure (cube 3),
      CAt 1 k (X.cons s x) ∧ ‖d s x - d t x‖ ≤ ε := by
    apply (isBounded_cube 3).isCompact_closure.eventually_forall_of_forall_eventually
    intro x _
    have hu : Tendsto (fun z => X.cons z.1 z.2) (𝓝 (t, x)) (𝓝 (X.cons t x)) :=
      X.continuous_cons.continuousAt
    have hv := hu.comp (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (t, x)))
    have hd := ((h x).pd (l := 0) 0 (by decide)).continuousAt.tendsto
    exact (hu.eventually ((h x).eventually (by decide))).and
      (((hd.comp hu).sub (hd.comp hv)).norm.eventually
        (ge_mem_nhds (by simpa using he)))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hi
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs x hx
  have hd (a) (ha : a ∈ Metric.ball t r) :
      HasDerivAt (fun a => slice k a x - (a-t) * d t x) (d a x - d t x) a := by
    have h' := (hr' ha x (subset_closure hx)).1
    exact (hasDerivAt_slice h'.diff1).sub (by
      simpa only [one_mul] using (((hasDerivAt_id' a).sub_const t).mul_const (d t x)))
  have hj := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hd a ha).hasDerivWithinAt) (fun a ha => (hr' ha x (subset_closure hx)).2)
    (Metric.mem_ball_self hr) hs
  rw [sub_self, zero_mul, sub_zero, sub_right_comm] at hj
  exact hj

theorem continuous_slice (h : ∀ x, CAt 1 k (X.cons t x)) :
    Continuous (slice k t) :=
  continuous_iff_continuousAt.mpr fun x => (cAt_slice (h x)).continuousAt

theorem continuous_slice_dt (h : ∀ x, CAt 1 k (X.cons t x)) :
    Continuous (slice (pd 0 k) t) :=
  continuous_iff_continuousAt.mpr fun x =>
    (cAt_slice ((h x).pd (l := 0) 0 (by decide))).continuousAt

private theorem weight_deriv (ht : t ∈ I) (hk : ∀ s ∈ I, ∀ x, CAt 1 k (X.cons s x)) :
    HasDerivWithinAt (fun s => weight (slice k s)) (weight (slice (pd 0 k) t)) I t := by
  refine hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε he
  filter_upwards [self_mem_nhdsWithin, (tk_uniform (hk t ht) he).filter_mono nhdsWithin_le_nhds]
    with s hs he'
  have h₁ := continuous_slice (hk s hs)
  have h₂ := continuous_slice (hk t ht)
  have h₃ := continuous_slice_dt (hk t ht)
  have h₄ : Continuous ((s-t) • slice (pd 0 k) t) := continuous_const.smul h₃
  rw [← weight_sub h₁ h₂, ← weight_smul h₃, ← weight_sub (h₁.sub h₂) h₄]
  exact weight_bound ((h₁.sub h₂).sub h₄) he'

/-- A distributional path has a lift to level zero with the given derivative. -/
def Varies (I : Set ℝ) (t : ℝ) (f : ℝ → D 3) (d : D 3) : Prop :=
  ∃ F : ℝ → H, ∃ d' : H, HasDerivWithinAt F d' I t ∧ (∀ s ∈ I, (F s).val = f s) ∧ d'.val = d

/-- Product rule for the weighted pairing. -/
theorem w_deriv (ht : t ∈ I) (hk : ∀ s ∈ I, ∀ x, CAt 1 k (X.cons s x))
    {f g : ℝ → D 3} (hf : Varies I t f u) (hg : Varies I t g v) :
    HasDerivWithinAt (fun s => w (slice k s) (f s) (g s))
      (w (slice (pd 0 k) t) (f t) (g t) + w (slice k t) (f t) v + w (slice k t) u (g t)) I t := by
  obtain ⟨F, d, hF, eF, rfl⟩ := hf
  obtain ⟨G, e, hG, eG, rfl⟩ := hg
  have h := hF.inner ℝ ((weight_deriv ht hk).clm_apply hG)
  rw [inner_add_right, inner_weight (continuous_slice_dt (hk t ht)), inner_weight (continuous_slice (hk t ht)),
    inner_weight (continuous_slice (hk t ht)), eF _ ht, eG _ ht] at h
  have eq (s) (hs : s ∈ I) : w (slice k s) (f s) (g s) =
      inner ℝ (F s) (weight (slice k s) (G s)) := by
    rw [inner_weight (continuous_slice (hk s hs)), eF s hs, eG s hs]
  exact h.congr eq (eq _ ht)

/-! ## Multiplier commutator -/

private theorem pair_adj {m : D 3} (hm : ∀ z, (m z).im = 0) :
    S.pair (m*u) v = S.pair u (m*v) := by
  apply tsum_congr
  intro z
  change conj (m z * u z) * v z = conj (u z) * (m z * v z)
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hm z)]
  ring

private theorem error_bd {z : D 3} {a b}
    (hu : S.Bd 0 u a) (hv : S.Has 0 v) (h : S.Bd 0 (z-v) b) :
    |(S.pair u v).re - (S.pair u z).re| ≤ a*b := by
  have hv' : S.Has (-0) v := by rwa [neg_zero]
  have h' : S.Bd (-0) (z-v) b := by rwa [neg_zero]
  have e := hu.has.pair_add_right h'.has hv'
  rw [sub_add_cancel] at e
  rw [abs_sub_comm, e, Complex.add_re, add_sub_cancel_right]
  exact (Complex.abs_re_le_norm _).trans (hu.pair_norm_le h')

/-- Commuting an order-zero multiplier across the pairing: gain one derivative on v. -/
theorem w_comm :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : X 3 → ℝ} {m u v R A a b}, MultBd 0 m R →
      (∀ z, (m z).im = 0) → Continuous k → S.Bd 5 (fcr k) A →
      S.Bd 0 u a → S.Has 0 v → S.Bd (-1) v b →
      |w k u (m*v) - w k (m*u) v| ≤ a * (C * R * A * b) := by
  obtain ⟨C, hC, h⟩ := bd_comm_mulD 3 0 (-1) 0 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro k m u v R A a b hm hr hk hA hu hv hv'
  rw [w, w, pair_adj hr]
  exact error_bd hu ((opWeightEx hk).choose_spec.has ((hm.op (by norm_num)).has hv)) (h hm hA hv')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Base
