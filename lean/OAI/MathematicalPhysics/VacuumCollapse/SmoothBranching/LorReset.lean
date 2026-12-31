module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Resetting a temporal coordinate

A tool for working with a spacelike graph and then horizontalizing
the graph, while keeping a temporal time coordinate. Or likewise
if the zeroth coordinate is temporal near zero and there's an auxiliary
temporal function higher up (as in Paper II when bending a reference leg).

Interpolate the temporal functions with a monotone switch in the
first: differentiate to get a *positive* combination of gradients,
provided the functions are ordered in the transition region. This
last observation is also useful in local gluing around a vertex/end.

We arrange increasingness on verticals, so an ordinary global diffeo
suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix

public lemma widen_compact {X : Type*} [TopologicalSpace X] {f : X → ℝ} {K : Set X}
    (hc : IsCompact K) (hf : ContinuousOn f K)
    {P : X → Prop} (h : ∀ x ∈ K, f x ≤ 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ d > 0, ∀ x ∈ K, f x ≤ d → P x := by
  let U := interior {x | P x}
  obtain ⟨b, hb, hmin⟩ := (hc.inter_right (show IsClosed Uᶜ from isOpen_interior.isClosed_compl)).exists_forall_le'
    (hf.mono inter_subset_left)
    (fun x hx => lt_of_not_ge (fun hle => hx.2 (mem_interior_iff_mem_nhds.mpr (h x hx.1 hle))))
  refine ⟨b/2, half_pos hb, fun x hx hle => interior_subset (show x ∈ U from ?_)⟩
  exact of_not_not fun hn => (hmin x ⟨hx, hn⟩).not_gt (hle.trans_lt (half_lt_self hb))

namespace Reset
open Cone.Extensions SmoothBranching.Extensions
open scoped RealArith

/-! ## Changing vertical coordinate -/

section
variable {p : V 4}

lemma deriv_range {f : ℝ → ℝ} (hf : Differentiable ℝ f) {ε : ℝ}
    (he : 0 < ε) (hl : ∀ x, ε ≤ deriv f x) : Function.Surjective f := by
  intro y
  let t := (y - f 0) / ε
  have et : ε * t = y - f 0 := mul_div_cancel₀ _ he.ne'
  rcases le_total 0 t with h | h
  · have := mul_sub_le_image_sub_of_le_deriv hf hl h
    apply intermediate_value_univ 0 t hf.continuous
    constructor
    · exact sub_nonneg.mp (et ▸ mul_nonneg he.le h)
    · rwa [sub_zero, et, sub_le_sub_iff_right] at this
  · have := mul_sub_le_image_sub_of_le_deriv hf hl h
    apply intermediate_value_univ t 0 hf.continuous
    constructor
    · rwa [zero_sub, mul_neg, et, neg_sub, sub_le_sub_iff_left] at this
    · exact sub_nonpos.mp (et ▸ mul_nonpos_of_nonneg_of_nonpos he.le h)

@[expose] public def vertical (T : V 4 → ℝ) (p : V 4) := tx (T p) (sp p)

public lemma vertical_det {T} (h : DifferentiableAt ℝ T p) :
    (jacmat (vertical T) p).det = pd 0 T p := by
  have e i j : jacmat (vertical T) p i j =
      tx (pd j T p) (sp (Pi.single j 1)) i := by
    unfold vertical
    rw [jacmat_apply, pd_tx h (differentiable_sp _), pd_sp]
  have e' : (jacmat (vertical T) p).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [e, Matrix.one_apply, sp, Pi.single_apply]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [e, e', sp]

lemma vertical_change {r : ℕ∞ω} {T : V 4 → ℝ} {ε}
    (h : ContDiff ℝ r T) (hr : 1 ≤ r) (he : 0 < ε) (hl : ∀ p, ε ≤ pd 0 T p) :
    ∃ t : V 4 ≃ₜ V 4, (t : V 4 → V 4) = vertical T ∧ ContDiff ℝ r t ∧
      ContDiff ℝ r t.symm ∧ (∀ y, StrictMono fun s => t (tx s y) 0) := by
  have hd := h.differentiable (zero_lt_one.trans_le hr).ne'
  have low y s : ε ≤ deriv (fun s => T (tx s y)) s := by
    rw [(hasDerivAt_tx_left (hd _)).deriv]; apply hl
  have mono y : StrictMono fun s => T (tx s y) :=
    strictMono_of_deriv_pos fun s => he.trans_le (low _ _)
  have bij : Function.Bijective (vertical T) := by
    constructor
    · intro p q h
      have es : sp p = sp q := by simpa [vertical] using congrArg sp h
      have et : p 0 = q 0 := (mono (sp p)).injective (by
        simp only [tx_sp]
        rw [es, tx_sp]
        exact congrFun h 0)
      rw [← tx_sp p, et, es, tx_sp]
    · intro q
      obtain ⟨s, hs⟩ := deriv_range
        (fun _ => (hasDerivAt_tx_left (hd _)).differentiableAt) he (low (sp q)) (q 0)
      exact ⟨tx s (sp q), by simp [vertical, hs]⟩
  let t := Equiv.ofBijective _ bij
  have cd : ContDiff ℝ r t := h.tx contDiff_sp
  have inv : ContDiff ℝ r t.symm := by
    apply contDiff_iff_contDiffAt.mpr
    rintro q
    obtain ⟨p, rfl⟩ := t.surjective q
    have e : jac (flat 4) (flat 4) t p = jacmat (vertical T) p := by
      apply Matrix.ext_of_mulVec_single
      intro i; rw [jac_flat_mulVec, jacmat_mulVec]; rfl
    exact cdAt_flat_iff.mp ((cdAt_flat_iff.mpr cd.contDiffAt).cdAt_left_inverse hr
      (by rw [e, vertical_det (hd _)]; exact (he.trans_le (hl _)).ne')
      (Eventually.of_forall t.symm_apply_apply))
  exact ⟨⟨t, cd.continuous, inv.continuous⟩, rfl, cd, inv, mono⟩

/-! ## Temporal interpolation -/

public lemma cutoff {a b : ℝ} (h : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Monotone f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x, x ≤ a → f x = 0) ∧ (∀ x, b ≤ x → f x = 1) := by
  have p := sub_pos.mpr h
  refine ⟨fun x => Real.smoothTransition ((x-a)/(b-a)),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun x y hxy => Real.smoothTransition.monotone ?_,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.zero_of_nonpos ?_,
    fun x hx => Real.smoothTransition.one_of_one_le ?_⟩
  · exact div_le_div_of_nonneg_right (by rarith [hxy]) p.le
  · rw [div_le_iff₀ p]; rarith [hx]
  · rw [le_div_iff₀ p]; rarith [hx]

section
variable {l h : V 4 → ℝ} {f : ℝ → ℝ}
variable (hl : DifferentiableAt ℝ l p) (hh : DifferentiableAt ℝ h p)
  (he : l p ≤ h p)
  (hf : DifferentiableAt ℝ f (l p)) (hm : Monotone f) (hr : f (l p) ∈ Icc 0 1)
include hl hh he hf hm hr

lemma blend_grad :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ a + b ∧
      grad (fun q => l q + f (l q) * (h q - l q)) p = a • grad l p + b • grad h p := by
  have h0 : 0 ≤ (h p - l p) * deriv f (l p) :=
    mul_nonneg (sub_nonneg.mpr he) hm.deriv_nonneg
  refine ⟨(1 - f (l p)) + (h p - l p) * deriv f (l p), f (l p),
    add_nonneg (sub_nonneg.mpr hr.2) h0, hr.1, by rarith [h0], ?_⟩
  have hs : grad (fun q => h q - l q) p = grad h p - grad l p :=
    funext fun _ => pd_fun_sub hh hl
  have hd : DifferentiableAt ℝ (fun q => f (l q)) p := hf.comp _ hl
  have hs' : DifferentiableAt ℝ (fun q => h q - l q) p := hh.sub hl
  change grad (fun q => l q + f (l q) • (h q - l q)) p = _
  rw [grad_add hl (show DifferentiableAt ℝ (fun q => f (l q) • (h q - l q)) p from hd.mul hs'),
    grad_smul hd hs', hs, grad_comp_deriv hf hl]
  funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

public lemma temporal_blend {c : Cone 4}
    (lt : c.temporal (grad l p)) (ht : c.temporal (grad h p)) :
    c.temporal (grad (fun q => l q + f (l q) * (h q - l q)) p) := by
  obtain ⟨a, b, ha, hb, h, e⟩ := blend_grad hl hh he hf hm hr
  rw [e]
  rcases ha.eq_or_lt with e | ha
  · rw [← e, zero_smul, zero_add]
    exact ht.smul (by rarith [h, e])
  · exact (lt.smul ha).add_mono (ht.mono.smul hb)

lemma blend_vert (lt : 1 ≤ grad l p 0) (ht : 1 ≤ grad h p 0) :
    1 ≤ grad (fun q => l q + f (l q) * (h q - l q)) p 0 := by
  obtain ⟨a, b, ha, hb, h, e⟩ := blend_grad hl hh he hf hm hr
  rw [e, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h.trans (add_le_add (le_mul_of_one_le_right ha lt) (le_mul_of_one_le_right hb ht))

end

end

/-! ## Reset -/

public structure Fit (n : ℕ∞ω) (c : V 4 → Cone 4) (K : Set (V 4))
    (l : V 4 → ℝ) (F : V 4 ≃ₜ V 4) : Prop where
  sp_eq (p) : sp (F p) = sp p
  cd : ContDiff ℝ n F
  inv : ContDiff ℝ n F.symm
  strict (x) : StrictMono fun t => F (tx t x) 0
  vert (p) : 1 ≤ grad (fun q => F q 0) p 0
  temp {p} : p ∈ K → (c p).temporal (grad (fun q => F q 0) p)
  low {p} : l p ≤ 0 → (fun q => F q 0) =ᶠ[𝓝 p] l

variable {c : V 4 → Cone 4} {K : Set (V 4)} {l h : V 4 → ℝ} {d : ℝ} {n : ℕ∞ω}

public lemma reset (hn : 1 ≤ n) (hn' : n ≤ ∞)
    (hl : ContDiff ℝ n l) (hh : ContDiff ℝ n h) (le : ∀ p, l p ≤ h p)
    (lv : ∀ p, 1 ≤ grad l p 0) (hv : ∀ p, 1 ≤ grad h p 0)
    (hd : 0 < d)
    (lt : ∀ p ∈ K, l p ≤ d → (c p).temporal (grad l p))
    (ht : ∀ p ∈ K, (c p).temporal (grad h p)) :
    ∃ F, Fit n c K l F ∧ (∀ p, d < l p → (fun q => F q 0) =ᶠ[𝓝 p] h) := by
  obtain ⟨f, hf, hm, hr, bot, top⟩ := cutoff (half_lt_self hd)
  let t p := l p + f (l p) * (h p - l p)
  have cd : ContDiff ℝ n t := hl.add (((hf.of_le hn').comp hl).mul (hh.sub hl))
  have dl := hl.differentiable (zero_lt_one.trans_le hn).ne'
  have dh := hh.differentiable (zero_lt_one.trans_le hn).ne'
  have df := hf.differentiable (by simp)
  have dv p : 1 ≤ grad t p 0 :=
    blend_vert (dl p) (dh p) (le p) (df _) hm (hr _) (lv p) (hv p)
  have high p (hp : d < l p) : t =ᶠ[𝓝 p] h := by
    filter_upwards [hl.continuous.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    simp [t, top _ hq.le]
  obtain ⟨F, e, cd, inv, strict⟩ := vertical_change cd hn zero_lt_one dv
  have eq : (fun q => F q 0) = t := by rw [e]; rfl
  refine ⟨F, ⟨fun p => by rw [e]; exact sp_tx .., cd, inv, strict, by rwa [eq], ?_, ?_⟩,
    by rwa [eq]⟩
  · intro p hp
    rw [eq]
    rcases le_or_gt (l p) d with hd | hd
    · exact temporal_blend (dl p) (dh p) (le p) (df _) hm (hr _) (lt p hp hd) (ht p hp)
    · have : grad t p = grad h p := funext fun _ => (high p hd).pd_eq
      exact this.symm ▸ ht p hp
  · intro p hp
    rw [eq]
    filter_upwards [hl.continuous.continuousAt.eventually
      (gt_mem_nhds (hp.trans_lt (half_pos hd)))] with q hq
    simp [t, bot _ hq.le]

public lemma grad_time (p : V 4) : grad (fun q => q 0) p = Pi.single 0 1 := by
  funext i; simp [grad, pd_proj, Pi.single_apply, eq_comm]

public lemma grad_affine (B) (p : V 4) : grad (fun q => q 0 + B) p = Pi.single 0 1 := by
  rw [grad_add (differentiableAt_apply ..) (differentiableAt_const _), grad_time, grad_const,
    add_zero]

public lemma reset_graph (hn : 1 ≤ n) (hn' : n ≤ ∞) (hl : ContDiff ℝ n l)
    {b : V 3 → ℝ} (he : ∀ p, l p = p 0 - b (sp p)) {B} (hb : ∀ x, -B ≤ b x)
    (hd : 0 < d)
    (lt : ∀ p ∈ K, l p ≤ d → (c p).temporal (grad l p))
    (ht : ∀ p ∈ K, (c p).temporal (Pi.single 0 1)) :
    ∃ F, Fit n c K l F ∧
      (∀ p, d < l p → (fun q => F q 0) =ᶠ[𝓝 p] fun q => q 0 + B) := by
  refine reset hn hn' hl ((contDiff_apply ..).add contDiff_const)
    (fun p => by rw [he]; rarith [hb (sp p)]) ?_ (fun p => by simp [grad_affine])
    hd lt (fun p hp => by rw [grad_affine]; exact ht p hp)
  intro p
  rw [← tx_sp p]
  have a := hasDerivAt_tx_left
    (hl.differentiable (zero_lt_one.trans_le hn).ne' (tx (p 0) (sp p)))
  simp only [he, sp_tx, tx_zero] at a
  exact (a.unique ((hasDerivAt_id _).sub_const _)).ge

public lemma grad_cont (hn : 1 ≤ n) (hl : ContDiff ℝ n l) : Continuous (grad l) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (hl.contDiffAt.grad (k := 0) (by rwa [zero_add])).continuousAt

public lemma eventually_temp {p} (hc : ContinuousAt c p) (hn : 1 ≤ n) (hl : ContDiff ℝ n l)
    (ht : (c p).temporal (grad l p)) : ∀ᶠ q in 𝓝 p, (c q).temporal (grad l q) :=
  hc.tendsto.eventually_temporal ((grad_cont hn hl).tendsto p) ht

end Reset

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
