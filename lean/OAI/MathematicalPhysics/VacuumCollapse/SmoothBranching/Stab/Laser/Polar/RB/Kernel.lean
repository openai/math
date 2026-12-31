module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveRadiationAPI
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kernel and tools for the radiation and band proofs

Part of the proof of V K3.3.

1. Hyperpoint tools to avoid explicit constants/order accounting
(even in ordinary standard results):
- growth polynomial in a scale, or negligible in that scale;
- bounds on the halo of a standard point;
- local jet domination under the integral;
- smooth zero-extension of flat functions;
- MVT and Taylor remainder at a hyperpoint.

2. Some Helmholtz operator lemmas, rapid family estimates,
and Darboux's spherical mean formula in dimension three.

3. The proof of `HelmKernel`, and a sharpened version `potential_far`
identifying the far-field amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow Ultra.JGrow

section

open Set Filter Asymptotics MeasureTheory Ultra
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

-- Like FastInstances, cache the instance path for ℂ.

@[reducible] scoped instance (priority := 1002) nsComplex : NormedSpace ℝ ℂ :=
  by infer_instance

variable {r s a : Hy ℝ} {b : Budget}

/-! ## Growth classes and integration -/

section Scale

/-- Spending polynomial powers of one scale. -/
abbrev Bgt (r : Hy ℝ) : Budget := Budget.poly 0 (2 + |r|)

private lemma max_two (t : ℝ) : max 2 (2 + |t|) = 2 + |t| :=
  max_eq_right (le_add_of_nonneg_right (abs_nonneg _))

lemma bgt_iff : a ≲[Bgt r] 1 ↔ ∃ n : ℕ, Ev (|a| ≤ (2 + |r|)^n) := by
  rw [Budget.bound_one]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨c, hc⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt c
    refine ⟨n, ?_⟩
    filter_upwards [hc, h] with i he hi
    rw [he, max_two] at hi
    rw [← Real.rpow_natCast]
    exact hi.trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_two.trans (le_add_of_nonneg_right (abs_nonneg _))) hn.le)
  · rintro ⟨n, h⟩
    exact ⟨n, .const _, h.mono fun hi => by rw [max_two, Real.rpow_natCast]; exact hi⟩

lemma spend (r : Hy ℝ) : r ≲[Bgt r] 1 :=
  bgt_iff.mpr ⟨1, .of_forall (by intro; rw [pow_one]; exact le_add_of_nonneg_left zero_le_two)⟩

lemma bpow (ha : a ≲[b] 1) (n : ℕ) : a ^ n ≲[b] 1 := by
  induction n with
  | zero => simp [Budget.Bound.refl]
  | succ n ih => simpa only [pow_succ, one_mul] using ih.mul ha

lemma bgt_le (h : r ≲[b] 1) : Bgt r ≤ b := by
  intro x hx
  obtain ⟨n, hn⟩ := bgt_iff.mp ((Bgt r).bound_one.mpr hx)
  ugrow [hn, bpow (show 2 + |r| ≲[b] 1 by ugrow [h]) n]

lemma negligible_iff : a ≺[Bgt r] 1 ↔ ∀ n : ℕ, a * (2 + |r|)^n ≺ 1 := by
  constructor
  · intro h n
    ugrow [h, bpow (show 2 + |r| ≲[Bgt r] 1 by ugrow [spend r]) n]
  · rintro h ⟨c,hc,_,hbad⟩
    obtain ⟨n,hn⟩ := bgt_iff.mp ((Bgt r).bound_one.mpr hc)
    ugrow [h n, hn, hbad]

lemma negligible_ev_iff : a ≺[Bgt r] 1 ↔ ∀ n : ℕ, Ev (|a| * (2 + |r|)^n < 1) := by
  constructor
  · intro h n
    ugrow [negligible_iff.mp h n]
  · rintro h ⟨c, hc, _, hbad⟩
    obtain ⟨n, hn⟩ := bgt_iff.mp ((Bgt r).bound_one.mpr hc)
    ugrow [h n, hn, hbad]

lemma negligible_decay (hr : 1 ≺ r) (h : ∀ n : ℕ, a * r^n ≲ 1) : a ≺[Bgt r] 1 := by
  apply negligible_iff.mpr
  intro n
  have eq : Ev (r^(n+1) = r^n * r) := .of_forall (pow_succ ..)
  have cmp : 2 + |r| ≲ r := by ugrow [hr]
  ugrow [hr, h (n+1), eq, cmp.pow n]

/-- Convert pointwise polynomial growth at hyperpoints into an actual global bound. -/
lemma polynomial_growth {f : E → F}
    (h : ∀ x : Hy E, ‖f x‖ ≲[Bgt ‖x‖] 1) :
    ∃ n : ℕ, ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)^n := by
  obtain ⟨n, hn⟩ := uniformize (fun n x => |‖f x‖| ≤ (2 + |‖x‖|)^n)
    (.of_forall fun x _ _ hj H => H.trans (pow_le_pow_right₀
      (one_le_two.trans (le_add_of_nonneg_right (abs_nonneg _))) hj))
    (fun x => bgt_iff.mp (h x))
  refine ⟨n, 2^n, fun x => (le_abs_self _).trans ((ev_const.mp hn x).trans ?_)⟩
  rw [← mul_pow, abs_norm, mul_add, mul_one, two_mul]
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (le_add_of_nonneg_right (norm_nonneg _))) n

end Scale

section Halo

variable {x : Hy E} {x₀ : E}

lemma small (h : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, hc⟩ := h.bounded
  ugrow [hc]

lemma fin_cases [ProperSpace E] (x : Hy E) : (∃ x₀, Near (𝓝 x₀) x) ∨ 1 ≺ ‖x‖ :=
  (em (‖x‖ ≲ 1)).imp_left fun h =>
    let ⟨_, hc⟩ := bound_one_iff.mp h
    exists_near_of_norm_le (hc.mono fun hi => (le_abs_self _).trans hi)

lemma finite_near [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ x₀, Near (𝓝 x₀) x :=
  (fin_cases x).resolve_right (fun h' => h' h)

lemma near_zero : Near (𝓝 0) x ↔ ‖x‖ ≺ 1 := by
  simp only [near_nhds_iff, dist_zero_right]

lemma near_cocompact [ProperSpace E] : Near (cocompact E) x ↔ 1 ≺ ‖x‖ := by
  rw [← Metric.cobounded_eq_cocompact]
  rw [Near, tendsto_norm_atTop_iff_cobounded.symm]
  constructor
  · intro h g
    obtain ⟨C, hg⟩ := bound_one_iff.mp g
    have h' : Ev (C < ‖x‖) := h.eventually (eventually_gt_atTop _)
    change False
    ugrow [hg, h']
  · intro h
    exact tendsto_atTop.mpr fun C => show Ev (C ≤ ‖x‖) by ugrow [h]

lemma big {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f : α → E} {g : α → ℝ} :
    f =O[l] g ↔ ∀ x : Hy α, Near l x → ‖f x‖ ≲ g x := by
  rw [← isBigO_norm_left, isBigO_iff_bound]

lemma little {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f : α → E} {g : α → ℝ} :
    f =o[l] g ↔ ∀ x : Hy α, Near l x → ‖f x‖ ≺₀ g x := by
  rw [← isLittleO_norm_left, isLittleO_iff_little]

end Halo

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma jet_finite [FiniteDimensional ℝ E] {f : E → F} {x : Hy E}
    (hf : ContDiff ℝ ∞ f) (hx : ‖x‖ ≲ 1) : AllJetAt b 1 f x :=
  let ⟨_, h⟩ := finite_near hx
  .of_near hf.contDiffAt h

lemma jet_tiny {f : Hy (E → F)} {x : Hy E}
    (hc : ∀ n : ℕ, Ev (ContDiffAt ℝ n f x))
    (h : ∀ n : ℕ, jnorm n f x ≺[Bgt r] 1) :
    ∃ s : Hy ℝ, s ≺[Bgt r] 1 ∧ AllJetAt (Bgt r) s f x := by
  obtain ⟨s, hs⟩ := sat
    (fun n s => jnorm n f x ≤ s ∧ |s| * (2 + |r|)^n < 1) fun n => by
      filter_upwards [negligible_ev_iff.mp (h n) n] with i hi
      refine ⟨_, fun k hk => ⟨jnorm_mono hk, lt_of_le_of_lt ?_ hi⟩⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (one_le_two.trans (le_add_of_nonneg_right (abs_nonneg _))) hk) (abs_nonneg _)
  refine ⟨s, negligible_ev_iff.mpr (fun n => (hs n).mono fun hi => hi.2),
    fun n => ⟨hc n, ?_⟩⟩
  exact (Bgt r).of_bound (.of_abs_le ((hs n).mono fun hi =>
    le_trans (abs_of_nonneg (jnorm_nonneg ..)).le (hi.1.trans (le_abs_self _))))

section Integration

variable {A : Type} [MeasurableSpace A] {μ : Measure A}

/-- Local jet domination under an integral. Check an envelope pointwise on
hyper-inputs; the standard-local uniform dominating estimate follows. -/
lemma dom {f : A → E → F} {x : E} {g : A → ℝ}
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t => f t y) μ)
    (hg : Integrable g μ)
    (h : ∀ y : Hy E, Near (𝓝 x) y → ∀ t : Hy A, AllJetAt Budget.base (g t) (f t) y)
    (n : ℕ) : JetDominated μ n f x := by
  let l : Filter (E × A) := 𝓝 x ×ˢ ⊤
  have hn (p : Hy (E × A)) (hp : Near l p) :=
    h p.1 (tendsto_fst.comp hp.tendsto) p.2 n
  have he : ∀ᶠ p in l, ContDiffAt ℝ n (f p.2) p.1 :=
    eventually_iff_near.mpr fun p hp => (hn p hp).cd
  have hO : (fun p => jnorm n (f p.2) p.1) =O[l] (fun p => g p.2) :=
    isBigO_iff_bound.mpr fun p hp => Budget.bound_base.mp (hn p hp).bound
  obtain ⟨C, _, hc⟩ := isBigO_iff'.mp hO
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp (he.and hc)
  obtain rfl := mem_top.mp ht
  refine ⟨hm, s, hs, _, hg.norm.const_mul C, .of_forall fun a y hy => ?_⟩
  have hh := hst (show (y,a) ∈ s ×ˢ univ from ⟨hy, trivial⟩)
  exact ⟨hh.1, (le_abs_self _).trans hh.2⟩

/-- Integrable reference weight on a finite-dimensional space. -/
def wt (x : E) := ((1 + ‖x‖) ^ (Module.finrank ℝ E + 1))⁻¹

lemma integrable_wt [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] : Integrable wt ν := by
  have h : (Module.finrank ℝ E : ℝ) < ((Module.finrank ℝ E + 1 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.lt_succ_self _)
  apply (integrable_one_add_norm h).congr
  exact .of_forall fun x => by
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; rfl

lemma wt_same {x : Hy E} (hx : ‖x‖ ≲[b] 1) : wt x ≐[b] 1 := by
  unfold wt
  let n := Module.finrank ℝ E + 1
  have e : Ev (1 ≤ (1 + ‖x‖)^n) := .of_forall (one_le_pow₀
    (le_add_of_nonneg_right (norm_nonneg _)))
  ugrow [e, bpow (show 1 + ‖x‖ ≲[b] 1 by ugrow [hx]) n]

variable {g : A → ℝ}

omit [NormedSpace ℝ F] in
lemma integrable_test {f : A → F} (hm : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (h : ∀ x : Hy A, ‖f x‖ ≲ g x) : Integrable f μ := by
  obtain ⟨C, _, hc⟩ := uniformizeBound (fun _ => True) (fun x => ‖f x‖) g (fun x _ => h x)
  exact (hg.norm.const_mul C).mono' hm
    (.of_forall fun x => (le_abs_self _).trans (ev_const.mp hc x trivial))

variable {f : Hy (A → F)} {p : A → Prop}

private lemma int_cost {C : Hy ℝ} (hp : ∀ᵐ x ∂μ, p x) (hg : Integrable g μ)
    (hc : Ev (∀ x, p x → |‖f x‖| ≤ C * |a * g x|)) :
    ‖∫ x, f x ∂μ‖ ≲ C * a := by
  have e : Ev (‖∫ x, f x ∂μ‖ ≤ (C * |a|) * ∫ x, ‖g x‖ ∂μ) := by
    filter_upwards [hc] with i hi
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (hp.mono fun x hx =>
      (le_abs_self _).trans ?_)
    rw [Real.norm_eq_abs, mul_assoc, ← abs_mul]
    exact hi x hx
  ugrow [e]

variable [Nonempty A]

lemma int_bound (hp : ∀ᵐ x ∂μ, p x) (hg : Integrable g μ)
    (h : ∀ x : Hy A, Ev (p x) → ‖f x‖ ≲[b] a * g x) :
    ‖∫ x, f x ∂μ‖ ≲[b] a := by
  obtain ⟨C, hc, _, he⟩ := b.uniform p (fun x => ‖f x‖) (fun x => a * g x) h
  ugrow [hc, int_cost hp hg he]

lemma int_little (hp : ∀ᵐ x ∂μ, p x) (hg : Integrable g μ)
    (h : ∀ x : Hy A, Ev (p x) → ‖f x‖ ≺₀[b] a * g x) :
    ‖∫ x, f x ∂μ‖ ≺₀[b] a := by
  obtain ⟨C, hc, _, he⟩ := b.uniform_little p (fun x => ‖f x‖) (fun x => a * g x) h
  ugrow [hc, int_cost hp hg he]

end Integration

/-! ## Extension and Taylor tools -/

section Extension

variable {D Z : Set E} {f : E → F}

private structure Hole (D Z : Set E) (f : E → F) : Prop where
  op : IsOpen D
  zero (x) (hx : x ∈ D) (hz : x ∈ Z) : f x = 0
  smooth (x) (hx : x ∈ D) (hz : x ∉ Z) : ContDiffAt ℝ ∞ f x
  tiny (x) (hx : x ∈ D) (hz : x ∈ Z) (y : Hy E) (hy : Near (𝓝 x) y)
    (hoff : Ev (y ∉ Z)) (n : ℕ) : jnorm n f y ≺₀ ‖y - x‖

private lemma Hole.derZ (h : Hole D Z f) (x : E) (hx : x ∈ D) (hz : x ∈ Z) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO, ← isLittleO_norm_right, little]
  simp only [h.zero x hx hz, zero_apply, sub_zero]
  intro y hy
  by_cases hoff : Ev (y ∉ Z)
  · simpa only [jnorm_zero] using h.tiny x hx hz y hy hoff 0
  · have : Ev (‖f y‖ = 0) := by
      filter_upwards [hy.open h.op hx, ev_not.mpr hoff] with i hyD hyZ
      exact norm_eq_zero.mpr (h.zero _ hyD (not_not.mp hyZ))
    ugrow [this]

open Classical in
private lemma Hole.diff (h : Hole D Z f) (x : E) (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  if hz : x ∈ Z then (h.derZ x hx hz).differentiableAt
  else (h.smooth x hx hz).differentiableAt (by simp)

private lemma Hole.next (h : Hole D Z f) : Hole D Z (fderiv ℝ f) where
  op := h.op
  zero x hx hz := (h.derZ x hx hz).fderiv
  smooth x hx hz := (h.smooth x hx hz).fderiv_right (by simp)
  tiny x hx hz y hy hoff n := by
    have le : jnorm n (fderiv ℝ f) y ≲ jnorm (n+1) f y :=
      .of_abs_le (.of_forall ((abs_of_nonneg (jnorm_nonneg ..)).le.trans
        (jnorm_fderiv_le.trans (le_abs_self _))))
    ugrow [le, h.tiny x hx hz y hy hoff (n+1)]

/-- Extension of smoothness across a flat locus. -/
lemma extend_zero (op : IsOpen D)
    (zero : ∀ x ∈ D, x ∈ Z → f x = 0)
    (smooth : ∀ x ∈ D, x ∉ Z → ContDiffAt ℝ ∞ f x)
    (tiny : ∀ x ∈ D, x ∈ Z → ∀ y : Hy E, Near (𝓝 x) y → Ev (y ∉ Z) →
      ∀ n, jnorm n f y ≺₀ ‖y - x‖)
    {x} (hx : x ∈ D) (hz : x ∈ Z) :
    ContDiffAt ℝ ∞ f x ∧ ∀ n, jnorm n f x = 0 := by
  rw [contDiffAt_infty, ← forall_and]
  have h : Hole D Z f := ⟨op, zero, smooth, tiny⟩
  clear zero smooth tiny
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero, jnorm_zero]
    exact ⟨⟨_, op.mem_nhds hx, fun y hy =>
      (h.diff y hy).continuousAt.continuousWithinAt⟩, norm_eq_zero.mpr (h.zero x hx hz)⟩
  | succ n ih =>
    obtain ⟨cd, j⟩ := ih h.next
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt, jnorm_succ']
    refine ⟨⟨_, ⟨_, op.mem_nhds hx, fun y hy => (h.diff y hy).hasFDerivAt⟩, cd⟩, ?_⟩
    rw [j, h.zero x hx hz, norm_zero, max_self]

end Extension

section Taylor

lemma mvt {f : Hy (E → F)} {x y : Hy E}
    (h : ∀ z : Hy E, ‖z - x‖ ≲ ‖y - x‖ →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲ a) :
    ‖f y - f x‖ ≲ a * ‖y - x‖ := by
  let p : Hy (E → Prop) := fun z => z ∈ Metric.closedBall x ‖y - x‖
  have hp (z : Hy E) (hz : Ev (p z)) := h z (.of_abs_le (hz.mono fun hi => by
    simpa only [abs_norm, dist_eq_norm z x] using Metric.mem_closedBall.mp hi))
  obtain ⟨C, _, hc⟩ := uniformizeBound p (fun z => ‖fderiv ℝ f z‖) (fun _ => a)
    fun z hz => (hp z hz).2
  have hd : Ev (∀ z, p z → DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hp z hz).1
  have hi : Ev (‖f y - f x‖ ≤ C * |a| * ‖y - x‖) := by
    filter_upwards [hc, hd] with i hc hd using
      (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le hd
        (fun z hz => (le_abs_self _).trans (hc z hz))
        (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.mpr (dist_eq_norm ..).le)
  ugrow [hi]

private lemma flat_gain {f : Hy (E → F)} {x y : Hy E}
    (hf : ∀ z : Hy E, ‖z - x‖ ≲ ‖y - x‖ → AllJetAt Budget.base a f z)
    (hz : Ev (f =ᶠ[𝓝 x] 0)) (m : ℕ) :
    ‖f y‖ ≲ a * ‖y - x‖^m := by
  induction m generalizing F y with
  | zero =>
    simpa only [pow_zero, mul_one] using Budget.bound_base.mp (hf y .rfl).val
  | succ m ih =>
    have hz' : Ev (fderiv ℝ f =ᶠ[𝓝 x] 0) :=
      hz.mono fun hi => by simpa using hi.fderiv (𝕜 := ℝ)
    have key : ‖f y - f x‖ ≲ a * ‖y - x‖^m * ‖y - x‖ := mvt fun z hzx => by
      refine ⟨((hf z hzx) 1).cd.mono (fun hi => hi.differentiableAt (by simp)),
        Bound.trans (ih (fun w hw => (hf w (hw.trans hzx)).fderiv) hz') ?_⟩
      exact .mul .rfl (hzx.pow m)
    have he : Ev (‖f y - f x‖ = ‖f y‖) :=
      hz.mono fun hi => by simp [hi.self_of_nhds]
    simp only [pow_succ, ← mul_assoc]
    ugrow [he,key]

lemma flat_jet_gain {f : Hy (E → F)} {x y : Hy E}
    (hf : ∀ z : Hy E, ‖z - x‖ ≲ ‖y - x‖ → AllJetAt Budget.base a f z)
    (hz : Ev (f =ᶠ[𝓝 x] 0)) (m n : ℕ) :
    jnorm n f y ≲ a * ‖y - x‖^m := by
  induction n generalizing F with
  | zero => simpa only [jnorm_zero] using flat_gain hf hz m
  | succ n ih =>
    have hz' : Ev (fderiv ℝ f =ᶠ[𝓝 x] 0) :=
      hz.mono fun hi => by simpa using hi.fderiv (𝕜 := ℝ)
    simp only [jnorm_succ']
    -- max split by eventual branches
    have he : Ev (‖f y‖ ≤ jnorm n (fderiv ℝ f) y ∨ jnorm n (fderiv ℝ f) y ≤ ‖f y‖) :=
      .of_forall (le_total ..)
    rcases ev_or.mp he with h|h
    · ugrow [h.mono fun hi => max_eq_right hi, ih (fun z hw => (hf z hw).fderiv) hz']
    · ugrow [h.mono fun hi => max_eq_left hi, flat_gain hf hz m]

/-- Taylor polynomial through order `n-1`. -/
def jpol (n : ℕ) (f : ℝ → F) (t : ℝ) :=
  ∑ k ∈ Finset.range n, (t^k / k.factorial) • iteratedDeriv k f 0

lemma jpol_zero (n : ℕ) (f : ℝ → F) : jpol (n+1) f 0 = f 0 := by
  simp [jpol, Finset.sum_range_succ']

private lemma jpol_der (n : ℕ) (f : ℝ → F) (t : ℝ) :
    HasDerivAt (jpol (n+1) f) (jpol n (deriv f) t) t := by
  unfold jpol
  simp only [Finset.sum_range_succ', iteratedDeriv_succ', pow_zero]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.smul_const
  have h := (hasDerivAt_pow (k+1) t).div_const ((k+1).factorial : ℝ)
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _
    _ (by positivity)] at h
  rw [Nat.factorial_succ, Nat.cast_mul]
  exact h

lemma der_jet {f : Hy (ℝ → F)} (hf : AllJetAt b a f r) :
    AllJetAt b a (deriv f) r := by
  simpa only [one_mul] using!
    hf.fderiv.clm_apply_const (c := 1) (B := 1) (by simpa using (Budget.Bound.refl (b := b) 1))

lemma it_cost {f : Hy (ℝ → F)} (hf : AllJetAt b a f r) (n : ℕ) :
    ‖iteratedDeriv n f r‖ ≲[b] a := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    (hf n).iter (j := n) (.of_forall le_rfl)

lemma taylor_bound {f : Hy (ℝ → F)}
    (hf : ∀ z : Hy ℝ, z ≲ r → AllJetAt Budget.base a f z) (n : ℕ) :
    ‖f r - jpol n f r‖ ≲ a * r^n := by
  induction n generalizing r f with
  | zero =>
    simpa [jpol] using Budget.bound_base.mp (hf r .rfl).val
  | succ n ih =>
    let g : Hy (ℝ → F) := fun z => f z - jpol (n+1) f z
    have key : ‖g r - g 0‖ ≲ a * r^n * ‖r - 0‖ := mvt fun z hz => by
      have hzr : z ≲ r := by
        simp only [sub_zero, Real.norm_eq_abs] at hz
        ugrow [hz]
      have d : Ev (HasDerivAt g (deriv f z - jpol n (deriv f) z) z) :=
        ((hf z hzr) 1).cd.mono fun hi =>
          (hi.differentiableAt (by simp)).hasDerivAt.sub (jpol_der ..)
      have e : Ev (‖fderiv ℝ g z‖ = ‖deriv f z - jpol n (deriv f) z‖) :=
        d.mono fun hi => by rw [hi.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton]
      refine ⟨d.mono (fun hi => hi.differentiableAt), ?_⟩
      ugrow [e, hzr.pow n, ih (r := z)
        (fun w hw => der_jet (hf w (hw.trans hzr)))]
    simp only [g, jpol_zero, sub_self, sub_zero, Real.norm_eq_abs] at key
    simp only [pow_succ]
    ugrow [key]

end Taylor

/-! ## Fields in three dimensions -/

scoped notation "V₃" => V 3

lemma rad_cmp (x : Hy V₃) : rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad _)
  have g : Ev (rad x ≤ _ * ‖x‖) := .of_forall (rad_le _)
  ugrow [h,g]

lemma ang_near (d : Hy V₃) (hd : Ev (rad d = 1)) :
    ∃ d₀, rad d₀ = 1 ∧ Near (𝓝 d₀) d :=
  near_of_isCompact (isCompact_rad_eq 1) hd

lemma jet_osc (k : ℤ) (b : Budget) (x : Hy ℝ) : AllJetAt b 1 (oscK k) x := by
  have h0 : AllJetAt b 1 (oscK k) (-x + x) :=
    jet_finite (contDiff_oscK k) (by simpa using (Bound.const (0 : ℝ)))
  have h := h0.comp_add_left (-x) (x := x)
  have hc : AllJetAt b 1 (fun _ : ℝ => oscK k x) x :=
    .const (by simpa using (Budget.Bound.refl (b := b) 1))
  refine ((hc.mul h).mono (by ugrow [])).congr ?_
  exact .of_forall (.of_forall fun y => by simp [← oscK_add])

section Operator

variable {x : V₃} {u v : V₃ → ℂ}

private def tr : (V₃ [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  ∑ i : Fin 3, ContinuousMultilinearMap.apply ℝ _ ℂ (fun _ => Pi.single i 1)

private lemma lap_tr (h : ContDiffAt ℝ (2 : ℕ) u x) :
    lap3 u x = tr (iteratedFDeriv ℝ 2 u x) := by
  rw [lap3, tr, sum_apply]
  exact Finset.sum_congr rfl fun i _ => pds_ofFn h (fun _ => i)

lemma lap_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap3 u) := by
  have e : lap3 u = _ := funext fun _ => lap_tr (contDiffAt_infty.mp hu.contDiffAt _)
  rw [e]
  exact tr.contDiff.comp (hu.iteratedFDeriv_right le_rfl)

lemma lap_shift (hu : ContDiff ℝ ∞ u) (z x : V₃) :
    lap3 (fun y => u (y + z)) x = lap3 u (x + z) := by
  have h : ContDiff ℝ ∞ (fun y => u (y + z)) :=
    hu.comp (contDiff_id.add contDiff_const)
  rw [lap_tr (contDiffAt_infty.mp h.contDiffAt _), lap_tr (contDiffAt_infty.mp hu.contDiffAt _),
    iteratedFDeriv_comp_add_right]

lemma helm_shift (k : ℤ) (hu : ContDiff ℝ ∞ u) (z x : V₃) :
    helm k (fun y => u (y + z)) x = helm k u (x + z) := by
  unfold helm
  rw [lap_shift hu]

lemma lap_mul (hu : ContDiff ℝ ∞ u) (c : ℂ) (x : V₃) :
    lap3 (fun y => c * u y) x = c * lap3 u x := by
  rw [lap3, lap3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    pds_clm_comp (l := [i,i]) (ContinuousLinearMap.mul ℝ ℂ c)
      (contDiffAt_infty.mp hu.contDiffAt _)

lemma helm_mul (k : ℤ) (hu : ContDiff ℝ ∞ u) (c : ℂ) (x : V₃) :
    helm k (fun y => c * u y) x = c * helm k u x := by
  rw [helm, helm, lap_mul hu, mul_add, mul_left_comm ((k : ℂ)^2) c]

lemma helm_sub (k : ℤ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : V₃) :
    helm k (u-v) x = helm k u x - helm k v x := by
  have hu₂ := contDiffAt_infty.mp (hu.contDiffAt (x := x)) 2
  have hv₂ := contDiffAt_infty.mp (hv.contDiffAt (x := x)) 2
  rw [helm, helm, helm, lap_tr (u := u-v) (hu₂.sub hv₂), lap_tr hu₂, lap_tr hv₂,
    iteratedFDeriv_sub_apply hu₂ hv₂, map_sub, Pi.sub_apply, mul_sub, sub_add_sub_comm]

lemma helm_int {A : Type} [MeasurableSpace A] {μ : Measure A} {f : A → V₃ → ℂ}
    (k : ℤ) (h : JetDominated μ 2 f x) :
    Integrable (fun a => helm k (f a) x) μ ∧
    helm k (fun y => ∫ a, f a y ∂μ) x = ∫ a, helm k (f a) x ∂μ := by
  constructor
  · exact ((tr.integrable_comp h.integrable_iter).add (h.integrable.const_mul
      ((k : ℂ)^2))).congr (h.ae_cd.mono fun a ha => congrArg (· + _) (lap_tr ha).symm)
  rw [helm, lap_tr h.contDiffAt, h.iter_eq,
    ← tr.integral_comp_comm h.integrable_iter, ← integral_const_mul,
    ← integral_add (tr.integrable_comp h.integrable_iter) (h.integrable.const_mul _)]
  exact integral_congr_ae (h.ae_cd.mono fun a ha => congrArg (· + _) (lap_tr ha).symm)

end Operator

/-! ## Rapid families -/

scoped notation "Tr" => (ℝ × ℝ)

/-- The Schwartz estimates needed in the kernel proof, at a hyperpoint:
for finite parameters and location near spatial infinity, jets are
negligible in radius. -/
structure Source (f : Tr × V₃ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  tiny (t : Hy Tr) (ht : ‖t‖ ≲ 1) (y : Hy V₃) (hy : 1 ≺ ‖y‖) (n : ℕ) :
    jnorm n f (t,y) ≺[Bgt ‖y‖] 1

lemma Source.tiny_jet {f : Tr × V₃ → ℂ} (hf : Source f)
    (t : Hy Tr) (ht : ‖t‖ ≲ 1) (y : Hy V₃) (hy : 1 ≺ ‖y‖) :
    ∃ s : Hy ℝ, s ≺[Bgt ‖y‖] 1 ∧ AllJetAt (Bgt ‖y‖) s f (t,y) :=
  jet_tiny (fun n => .of_forall (contDiffAt_infty.mp hf.smooth.contDiffAt n))
    (hf.tiny t ht y hy)

/-- Flatness in the compactification implies the needed decay, including derivatives. -/
lemma source_of_rapid {f : Tr × V₃ → ℂ} (hf : RapidFamily f) : Source f := by
  refine ⟨hf.smooth, fun t ht y hy n => ?_⟩
  let g : ℝ × (Tr × V₃) → ℂ := fun z =>
    if 0 < z.1 then f (z.2.1, z.1⁻¹ • z.2.2) else 0
  let q : Hy ℝ := ‖y‖⁻¹
  let d : Hy V₃ := q • y
  have hq : q ≺ 1 := by unfold q; ugrow [hy]
  have qp : Ev (0 < q) := by unfold q; ugrow [hy]
  have de : Ev (‖d‖ = 1) := by
    have hn : Ev (‖y‖ ≠ 0) := by ugrow [hy]
    filter_upwards [hn] with i hi
    unfold d q
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hi]
  obtain ⟨t₀, ht₀⟩ := finite_near ht
  obtain ⟨d₀, hd₀⟩ := finite_near (show ‖d‖ ≲ 1 by ugrow [de])
  have smooth := hf.flat t₀ (x := d₀) (by
    exact norm_ne_zero_iff.mp ((hd₀.norm.eq_of_const de).trans_ne one_ne_zero))
  let z : Hy (ℝ × (Tr × V₃)) := (q,t,d)
  let w : Hy (ℝ × (Tr × V₃)) := (-q,t,d)
  have hn : Near (𝓝 (0,t₀,d₀)) w :=
    (near_zero_iff.mpr (by ugrow [hq])).prodMk (ht₀.prodMk hd₀)
  have zw : ‖z - w‖ ≲ q := by
    simp only [z, w, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_left (abs_nonneg (_ : ℝ)), Real.norm_eq_abs]
    ugrow []
  have hj (x : Hy _) (hx : ‖x - w‖ ≲ ‖z - w‖) : AllJetAt Budget.base 1 g x := by
    apply AllJetAt.of_near smooth
    refine hn.trans_dist ?_
    rw [near_zero_iff]
    have e : Ev (dist w x = ‖x-w‖) := .of_forall ((dist_comm ..).trans (dist_eq_norm ..))
    ugrow [hx, zw, hq, e]
  have zero : Ev (g =ᶠ[𝓝 w] 0) := qp.mono fun hi => by
    filter_upwards [continuous_fst.continuousAt.eventually
      (gt_mem_nhds (show w.1 < 0 from neg_lt_zero.mpr hi))]
      with x hx using ite_eq_right (not_lt_of_ge hx.le)
  obtain ⟨s, hs, hg⟩ := jet_tiny (r := ‖y‖) (fun n => ((hj z .rfl) n).cd)
    fun k => negligible_decay hy fun m => by
      have e : Ev (‖y‖^m ≠ 0) := by
        have : Ev (‖y‖ ≠ 0) := by ugrow [hy]
        exact this.mono fun hi => pow_ne_zero _ hi
      have e' : Ev (q^m = (‖y‖^m)⁻¹) := .of_forall (inv_pow ..)
      ugrow [flat_jet_gain hj zero m k, zw.pow m, e, e']
  have hjf : AllJetAt (Bgt ‖y‖) s f (t,y) := by
    have cost : ‖(t,y)‖ ≲[Bgt ‖y‖] 1 := by vgrow [ht, spend ‖y‖]
    have inner : AllJetAt (Bgt ‖y‖) 1 (fun x => (q,x.1,q • x.2)) (t,y) := by
      jgrow [cost,hq]
    refine (inner.comp_left hg).congr (qp.mono fun hi => .of_forall fun x => ?_)
    simp only [g, ite_eq_left hi, inv_smul_smul₀ hi.ne', Prod.mk.eta]
  ugrow [(hjf n).bound, hs]

/-! ## Darboux's formula

The scaled spherical mean in three dimensions satisfies an exact 1+1
relation, with no first-order term. We work at center zero (translate
the function as needed).
-/

section Darboux
open SmoothBranching.Extensions

scoped notation "σ" => roundArea 3

def spherical (f : V₃ → ℂ) (r : ℝ) := ∫ d, f (r • d) ∂σ
def flux (f : V₃ → ℂ) (r : ℝ) := ∫ d, fderiv ℝ f (r • d) d ∂σ

def M (f : V₃ → ℂ) (r : ℝ) := r • spherical f r
def M₁ (f : V₃ → ℂ) (r : ℝ) := spherical f r + r • flux f r

lemma sphere_der {f : ℝ → V₃ → ℂ} {g : V₃ → ℂ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (fun p : ℝ × V₃ => f p.1 p.2))
    (h : ∀ d, HasDerivAt (fun s => f s d) (g d) t) :
    HasDerivAt (fun s => ∫ d, f s d ∂σ) (∫ d, g d ∂σ) t := by
  rw [← Measure.restrict_eq_self_of_ae_mem (show {d | rad d = 1} ∈ ae σ from Round.ae_unit),
    ← show (fun d => deriv (fun s => f s d) t) = g from funext fun d => (h d).deriv]
  exact hasDerivAt_setIntegral_compact (isCompact_rad_eq _) fun _ _ =>
    (hf.of_le (by simp)).contDiffAt

/-! The angular integration-by-parts step. Rotate in an ij-plane and
differentiate the sphere integral to get `rot_IBP`.
Summing in j after inserting an extra factor of the jth coordinate
gives `ang_boundary`. Thus `corr`, the angular term in
`(M f)'' - M (lap3 f)`, integrates to zero.
-/

private abbrev e (i : Fin 3) : V₃ := Pi.single i 1

private def rot (i j : Fin 3) (t : ℝ) : V₃ →ₗ[ℝ] V₃ :=
  let p := fun k => (ContinuousLinearMap.proj k : V₃ →L[ℝ] ℝ).toLinearMap
  let c := Real.cos t - 1
  let s := Real.sin t
  .id + (c • p i + s • p j).smulRight (e i) + (c • p j - s • p i).smulRight (e j)

private lemma rot_apply (i j : Fin 3) (t : ℝ) (x : V₃) : rot i j t x =
    x + ((Real.cos t - 1)*x i + Real.sin t*x j) • e i
      + ((Real.cos t - 1)*x j - Real.sin t*x i) • e j := rfl

private lemma rot_isom {i j : Fin 3} (h : i ≠ j) (t : ℝ) (x : V₃) :
    rad (rot i j t x) = rad x := by
  rw [rot_apply]
  unfold rad
  congr 1
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e,
    dotProduct_single, single_dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), smul_eq_mul]
  linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t

private abbrev dv (i j : Fin 3) (x : V₃) := x j • e i - x i • e j

private lemma rot_der (i j : Fin 3) (x : V₃) :
    HasDerivAt (fun t => rot i j t x) (dv i j x) 0 := by
  simp only [rot_apply]
  have c (a : ℝ) := ((Real.hasDerivAt_cos 0).sub_const 1).mul_const a
  have s (a : ℝ) := (Real.hasDerivAt_sin 0).mul_const a
  simpa [dv, sub_eq_add_neg] using!
    ((((c (x i)).add (s (x j))).smul_const (e i)).const_add x).add
      (((c (x j)).sub (s (x i))).smul_const (e j))

private lemma rot_IBP (i j : Fin 3) {h : V₃ → ℂ} (hh : ContDiff ℝ ∞ h) :
    (∫ x, fderiv ℝ h x (dv i j x) ∂σ) = 0 := by
  obtain rfl | ne := eq_or_ne i j
  · simp [dv]
  have der := sphere_der (f := fun t x => h (rot i j t x))
    (g := fun x => fderiv ℝ h x (dv i j x)) (t := 0)
    (hh.comp (by simp only [rot_apply]; fun_prop)) (fun d => by
      simpa only [Function.comp_def, show rot i j 0 d = d by simp [rot_apply]] using
        (((hh.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ (rot_der i j d)))
  refine der.unique ?_
  have eq (t : ℝ) : (∫ x, h (rot i j t x) ∂σ) = ∫ x, h x ∂σ := by
    have p := Round.orthogonal _ (rot_isom ne t)
    rw [← integral_map p.measurable.aemeasurable hh.continuous.aestronglyMeasurable, p.map_eq]
  simp_rw [eq]
  exact hasDerivAt_const ..

private lemma sumDV (i : Fin 3) {x : V₃} (hx : rad x = 1) :
    (∑ j, x j • dv i j x) = e i - x i • x := by
  simp only [dv, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [← mul_smul, ← Finset.sum_smul]
    change (x ⬝ᵥ x) • e i = e i
    rw [rad_eq_one.mp hx, one_smul]
  · ext k
    simp [Finset.sum_apply, e, Pi.single_apply, mul_comm (x i)]

private lemma sumDV₀ (i : Fin 3) (x : V₃) :
    (∑ j, dv i j x j) = -(x i + x i) := by
  simp [dv, e, Pi.single_apply, Finset.sum_sub_distrib]; ring

private lemma ang_boundary (i : Fin 3) {h : V₃ → ℂ} (hh : ContDiff ℝ ∞ h) :
    (∫ x, fderiv ℝ h x (e i - x i • x) - (x i + x i) • h x ∂σ) = 0 := by
  let p (j : Fin 3) := ContinuousLinearMap.proj j (R := ℝ) (φ := fun _ => ℝ)
  let g j (x : V₃) := p j x • h x
  have sg j : ContDiff ℝ ∞ (g j) := (p j).contDiff.smul hh
  have e (x : V₃) (j : Fin 3) : fderiv ℝ (g j) x (dv i j x) =
      fderiv ℝ h x (x j • dv i j x) + dv i j x j • h x := by
    unfold g
    rw [fderiv_fun_smul (p j).differentiableAt ((hh.differentiable (by simp)) x),
      (p j).fderiv, map_smul]
    rfl
  have int j : Integrable (fun x => fderiv ℝ (g j) x (dv i j x)) σ :=
    Round.integrable (((sg j).continuous_fderiv (by simp)).clm_apply
      (by unfold dv; fun_prop)).continuousOn
  calc
    _ = ∫ x, ∑ j, fderiv ℝ (g j) x (dv i j x) ∂σ :=
      integral_congr_ae (Round.ae_unit.mono fun x hx => by
        simp_rw [e, Finset.sum_add_distrib, ← map_sum, sumDV i hx, ← Finset.sum_smul,
          sumDV₀, neg_smul, ← sub_eq_add_neg])
    _ = 0 := by
      rw [integral_finsetSum _ (fun j _ => int j)]
      exact Finset.sum_eq_zero fun j _ => rot_IBP i j (sg j)

variable {f : V₃ → ℂ}

private lemma radial_der (h : ContDiff ℝ ∞ f) (r : ℝ) (d : V₃) :
    HasDerivAt (fun s => f (s • d)) (fderiv ℝ f (r • d) d) r := by
  have dd : HasDerivAt (fun s : ℝ => s • d) d r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const d
  exact ((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ dd

lemma M_der (h : ContDiff ℝ ∞ f) (r : ℝ) : HasDerivAt (M f) (M₁ f r) r := by
  have hs : HasDerivAt (spherical f) (flux f r) r :=
    sphere_der (h.comp (contDiff_fst.smul contDiff_snd)) (radial_der h r)
  unfold M₁
  simpa only [one_smul, add_comm] using! (hasDerivAt_id' r).smul hs

private def corr (i : Fin 3) (g : V₃ → ℂ) (r : ℝ) (d : V₃) :=
  (d i + d i) • g (r • d) - r • fderiv ℝ g (r • d) (e i - d i • d)

private lemma corr_zero (i : Fin 3) (h : ContDiff ℝ ∞ f) (r : ℝ) :
    (∫ d, corr i f r d ∂σ) = 0 := by
  let s : V₃ →L[ℝ] V₃ := r • ContinuousLinearMap.id ℝ V₃
  have he d : corr i f r d =
      -(fderiv ℝ (f ∘ s) d (e i - d i • d) - (d i + d i) • (f ∘ s) d) := by
    rw [neg_sub, fderiv_comp _ ((h.differentiable (by simp)) _) s.differentiableAt,
      s.fderiv, ContinuousLinearMap.comp_apply, corr, ← map_smul]; rfl
  simp_rw [he, integral_neg, ang_boundary i (h.comp s.contDiff), neg_zero]

private def aug (f : V₃ → ℂ) (r : ℝ) (d : V₃) :=
  f (r • d) + r • fderiv ℝ f (r • d) d

private lemma aug_der (h : ContDiff ℝ ∞ f) (r : ℝ) (d : V₃) :
    HasDerivAt (fun s => aug f s d)
      (r • lap3 f (r • d) + ∑ i, corr i (pd i f) r d) r := by
  have der : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • d) d)
      (∑ i, d i • fderiv ℝ (pd i f) (r • d) d) r := by
    simp only [fderiv_apply_eq_sum_pd f]
    exact HasDerivAt.fun_sum fun i _ =>
      (radial_der (h.pd i le_rfl) r d).const_smul _
  refine ((radial_der h r d).add ((hasDerivAt_id' r).smul der)).congr_deriv ?_
  rw [one_smul, fderiv_apply_eq_sum_pd f, lap3]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [corr, map_sub, map_smul, smul_sub, add_smul]
  dsimp only [pd, e]
  abel

lemma flux_integrable (h : ContDiff ℝ ∞ f) (r : ℝ) :
    Integrable (fun d => fderiv ℝ f (r • d) d) σ :=
  Round.integrable ((((h.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
    continuous_id)).continuousOn

lemma spherical_integrable (hf : Continuous f) (r : ℝ) :
    Integrable (fun d => f (r • d)) σ :=
  Round.integrable (hf.comp (by fun_prop)).continuousOn

/-- The spherical means identity `(M f)'' = M (lap3 f)` (see also `M_der`). -/
lemma Darboux (h : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (M₁ f) (M (lap3 f) r) r := by
  have e : M₁ f = fun s => ∫ d, aug f s d ∂σ := by
    ext s : 1
    rw [M₁, spherical, flux, ← integral_smul]
    exact (integral_add (spherical_integrable h.continuous s)
      ((flux_integrable h s).smul s)).symm
  have sm : ContDiff ℝ ∞ (fun p : ℝ × V₃ => aug f p.1 p.2) := by
    have sm' : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right le_rfl
    unfold aug
    fun_prop
  have int (i : Fin 3) : Integrable (corr i (pd i f) r) σ := by
    have sm' : ContDiff ℝ ∞ (pd i f) := h.pd _ le_rfl
    have h₁ := sm'.continuous
    have h₂ := sm'.continuous_fderiv (by simp)
    apply Round.integrable
    apply Continuous.continuousOn
    unfold corr
    fun_prop
  rw [e]
  refine (sphere_der sm (aug_der h r)).congr_deriv ?_
  have int₀ : Integrable (fun d => r • lap3 f (r • d)) σ :=
    (spherical_integrable (lap_smooth h).continuous r).smul r
  rw [integral_add int₀
    (integrable_finsetSum _ fun i _ => int i), integral_smul, M, spherical,
    integral_finsetSum _ (fun i _ => int i),
    Finset.sum_eq_zero (fun i _ => corr_zero i (h.pd i le_rfl) r), add_zero]

lemma Mez (f : V₃ → ℂ) : M f 0 = 0 := zero_smul ..

lemma Mez₁ (f : V₃ → ℂ) : M₁ f 0 = (4 * Real.pi : ℝ) • f 0 := by
  simp [M₁, spherical, Round.area_three_real]

open scoped Real
open Complex (I)

/-- Wronskian: a primitive of (radial wave × scaled spherical mean of the forcing).
  See `W_der`. -/
def W (k : ℤ) (f : V₃ → ℂ) (r : ℝ) :=
  oscK (-k) r * (M₁ f r + I*k * M f r)

lemma M_helm (k : ℤ) (h : ContDiff ℝ ∞ f) (r : ℝ) :
    M (helm k f) r = M (lap3 f) r + k^2 * M f r := by
  simp only [M, spherical, helm]
  rw [integral_add (spherical_integrable (lap_smooth h).continuous _)
    ((spherical_integrable h.continuous _).const_mul _), integral_const_mul,
    smul_add, ← mul_smul_comm]

lemma W_der (k : ℤ) (h : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (W k f) (oscK (-k) r * M (helm k f) r) r := by
  refine ((hasDerivAt_oscK (-k) r).mul
    ((Darboux h r).add ((M_der h r).const_mul (I * k)))).congr_deriv ?_
  rw [Int.cast_neg, M_helm k h, Pi.add_apply]
  linear_combination -(k:ℂ)^2 * oscK (-k) r * M f r * Complex.I_sq

lemma W_zero (k : ℤ) (f : V₃ → ℂ) : W k f 0 = 4*π * f 0 := by
  simp [W, Mez, Mez₁, Complex.real_smul]

private lemma const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ r, HasDerivAt f 0 r)
    (r s : ℝ) : f r = f s :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) _ _

private lemma mean_plus {k : ℤ} (h : ContDiff ℝ ∞ f)
    (he : ∀ x, helm k f x = 0) (r : ℝ) :
    M₁ f r + I*k*M f r = oscK k r * (4*π * f 0) := by
  have d (s : ℝ) : HasDerivAt (W k f) 0 s := by
    refine (W_der k h s).congr_deriv ?_
    simp [M,spherical,he]
  rw [← W_zero k f, ← const_of_hasDerivAt_zero d r 0, W,
    ← mul_assoc, oscK_mul, add_neg_cancel, oscK_zero, one_mul]

lemma mean_wave {k : ℤ} (h : ContDiff ℝ ∞ f)
    (he : ∀ x, helm k f x = 0) (r : ℝ) :
    (2 * (I*k)) * M f r = (oscK k r - oscK (-k) r) * (4*π * f 0) := by
  have he' (x) : helm (-k) f x = 0 := by simpa [helm] using he x
  rw [sub_mul, ← mean_plus h he r, ← mean_plus h he' r, Int.cast_neg]
  ring

lemma mean_lap (h : ContDiff ℝ ∞ f) (he : ∀ x, lap3 f x = 0) (r : ℝ) (hr : r ≠ 0) :
    spherical f r = 4*π * f 0 := by
  have he' (x) : helm 0 f x = 0 := by simp [helm, he]
  have d (s : ℝ) : HasDerivAt (fun t => M f t - t • (4*π * f 0)) 0 s := by
    refine ((M_der h s).sub ((hasDerivAt_id' s).smul_const (4*π * f 0))).congr_deriv ?_
    rw [one_smul, sub_eq_zero]
    simpa using mean_plus h he' s
  have hh := const_of_hasDerivAt_zero d r 0
  rw [Mez, zero_smul, sub_self, sub_eq_zero, M] at hh
  exact smul_right_injective _ hr hh

end Darboux

end

/-! # Helmholtz kernel -/

open Set Filter Asymptotics MeasureTheory Ultra
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed
open scoped Real
open Complex (I)

variable {f : Tr × V₃ → ℂ}

def cK : ℂ := -(4*π : ℂ)⁻¹
def fundamental (k : ℤ) (z : V₃) :=
  (rad z)⁻¹ • oscK (-k) (rad z)

def potential (k : ℤ) (f : Tr × V₃ → ℂ) (p : Tr × V₃) :=
  cK * ∫ z, fundamental k z * f (p.1, p.2 + z)

/-! ## Differentiation under the integral -/

private lemma fundamental_norm (k : ℤ) (z : V₃) : ‖fundamental k z‖ = (rad z)⁻¹ := by
  simp [fundamental, abs_of_nonneg, rad_nonneg]

private lemma fundamental_measurable (k : ℤ) : Measurable (fundamental k) :=
  Round.meas_rad.inv.smul ((continuous_oscK _).measurable.comp Round.meas_rad)

/-- Include the local singularity in the dominating function. -/
private lemma singular : Integrable (fun z : V₃ => (rad z)⁻¹ * wt z) := by
  have hm := Round.meas_rad (n := 3)
  have hw (z : V₃) : 0 ≤ wt z := by unfold wt; positivity
  have meas : AEStronglyMeasurable (fun z : V₃ => (rad z)⁻¹ * wt z) volume :=
    (hm.inv.mul (by unfold wt; fun_prop)).aestronglyMeasurable
  have eq (z : V₃) : ‖(rad z)⁻¹ * wt z‖ = (rad z)⁻¹ * wt z :=
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) (hw z))
  have rank : Module.finrank ℝ V₃ = 3 := by simp [V]
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : V₃) 1)]
  apply IntegrableOn.union
  · refine integrableOn_ball_of_norm_le_rpow (by omega)
      (α := 1) (by rw [rank]; norm_num) (C := 1) (.of_forall fun z => ?_) meas
    rw [eq, one_mul, Real.rpow_neg_one]
    obtain rfl | nz := eq_or_ne z 0
    · simp
    refine (mul_le_of_le_one_right (inv_nonneg.mpr (rad_nonneg _)) ?_).trans
      (inv_anti₀ (norm_pos_iff.mpr nz) (norm_le_rad z))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  · refine Integrable.mono' integrable_wt.integrableOn meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball] using hz
    rw [eq]
    exact mul_le_of_le_one_left (hw z) (inv_le_one_of_one_le₀ (hz'.trans (norm_le_rad _)))

private lemma singular_dom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℤ) {a : V₃ → E → ℂ} {x : E}
    (hm : ∀ᶠ y in 𝓝 x, Measurable (fun z => a z y))
    (h : ∀ y : Hy E, Near (𝓝 x) y → ∀ z : Hy V₃,
      AllJetAt Budget.base (wt z) (a z) y)
    (n : ℕ) :
    JetDominated volume n (fun z y => fundamental k z * a z y) x :=
  dom (hm.mono fun _ ha => ((fundamental_measurable k).mul ha).aestronglyMeasurable)
    singular (fun y hy z => AllJetAt.mul
      (.const (by simp only [fundamental_norm]; ugrow []))
      (h y hy z)) n

/-- Negligibility in a larger budget gives an ordinary jet bound with
weight. -/
private lemma wt_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {a : Hy ℝ} {z : Hy V₃} {g : Hy (E → ℂ)} {x : Hy E}
    (hz : ‖z‖ ≲[b] 1) (ha : a ≺[b] 1) (hj : AllJetAt b a g x) :
    AllJetAt Budget.base (wt z) g x :=
  fun n => ⟨(hj n).cd, by ugrow [(hj n).bound, wt_same hz, ha]⟩

private lemma shift_dom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Tr × V₃} (hq : ContDiff ℝ ∞ q) (k : ℤ) (h : Source f) (x : E) (n : ℕ) :
    JetDominated volume n
      (fun z s => fundamental k z * f ((q s).1, (q s).2 + z)) x := by
  apply singular_dom
  · exact .of_forall fun s => (h.smooth.continuous.comp (by fun_prop)).measurable
  intro s hs z
  have jq : AllJetAt Budget.base 1 q s := .of_near hq.contDiffAt hs
  have hqs := Budget.bound_base.mp jq.val
  by_cases hy : ‖(q s).2 + z‖ ≲ 1
  · have hz : ‖z‖ ≲[Budget.base] 1 := by vgrow! [hqs,hy]
    have jf : AllJetAt Budget.base 1 f ((q s).1, (q s).2 + z) :=
      jet_finite h.smooth (by vgrow [hqs,hy])
    jgrow [jq, jf, hz, wt_same hz]
  · obtain ⟨a,ha,jf⟩ := h.tiny_jet (q s).1 (by vgrow [hqs]) ((q s).2 + z) hy
    have hz : ‖z‖ ≲[Bgt ‖(q s).2 + z‖] 1 := by vgrow! [hqs, spend ‖(q s).2 + z‖]
    apply wt_jet hz ha
    jgrow [jq,jf,hz]

lemma potential_smooth (k : ℤ) (h : Source f) : ContDiff ℝ ∞ (potential k f) := by
  apply contDiff_const.mul
  exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun n =>
    (shift_dom contDiff_id k h x n).contDiffAt

/-! ## The right inverse -/

lemma polar_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V₃ → F} (h : Integrable g) :
    IntegrableOn (fun r : ℝ => r^2 • ∫ d, g (r • d) ∂σ) (Ioi 0) := by
  have h₁ : Integrable (fun r : ℝ => ∫ d, g (r • d) ∂σ) (radialLaw 3) :=
    (Round.polar.integrable_comp_of_integrable h).integral_prod_left
  rw [radialLaw, show (3:ℕ)-1 = 2 from rfl,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h₁
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using! h₁

private def shift (f : Tr × V₃ → ℂ) (t : Tr) (x z : V₃) := f (t,x+z)

private lemma W_top (k : ℤ) (h : Source f) (t : Tr) (x : V₃) :
    Tendsto (W k (shift f t x)) atTop (𝓝 0) := by
  rw [tendsto_iff_near]
  intro r hr
  let g := shift f t x
  let b := Bgt r
  have big : 1 ≺ r := by
    intro small
    obtain ⟨C,hc⟩ := bound_one_iff.mp small
    obtain ⟨_,ha,hb⟩ := (hc.and (hr.ev (eventually_gt_atTop C))).exists_point
    exact hb.not_ge ((le_abs_self _).trans ha)
  have sr : r ≲[b] 1 := spend r
  have est (d : Hy V₃) (hd : Ev (rad d = 1)) :
      ‖g (r • d)‖ ≺[b] 1 ∧ ‖fderiv ℝ g (r • d) d‖ ≺[b] 1 := by
    have sd : ‖d‖ ≐ 1 := by ugrow [rad_cmp d,hd]
    have cmp : ‖x + r • d‖ ≐ r := by vgrow! [big,sd]
    have eq : Bgt ‖x + r • d‖ = b :=
      le_antisymm (bgt_le (by ugrow [cmp,sr]))
        (bgt_le (by ugrow [cmp,spend ‖x + r • d‖]))
    obtain ⟨a,ha,jf⟩ := h.tiny_jet t (by ugrow []) (x + r • d) (by ugrow [cmp,big])
    rw [eq] at ha jf
    have jg : AllJetAt b a g (r • d) := by
      have hz : ‖r • d‖ ≲[b] 1 := by vgrow [sd,sr]
      unfold g shift
      jgrow [jf,hz]
    vgrow [jg.val, jg.fderiv.val, ha, sd]
  have s₁ : ‖spherical g r‖ ≺₀[b] 1 := int_little Round.ae_unit (integrable_const 1)
    fun d hd => by ugrow [(est d hd).1]
  have s₂ : ‖flux g r‖ ≺₀[b] 1 := int_little Round.ae_unit (integrable_const 1)
    fun d hd => by ugrow [(est d hd).2]
  change Near (𝓝 0) (W k g r)
  unfold W M₁ M
  have ho : Ev (‖oscK (-k) r‖ = 1) := .of_forall (norm_oscK ..)
  rw [near_zero]
  vgrow [s₁,s₂,sr,ho]

private lemma radial_FTC (k : ℤ) {g : V₃ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hi : Integrable (fun z => fundamental k z * helm k g z))
    (ht : Tendsto (W k g) atTop (𝓝 0)) :
    cK * (∫ z, fundamental k z * helm k g z) = g 0 := by
  have eq (r : ℝ) (hr : 0 < r) :
      r^2 • (∫ d, fundamental k (r • d) * helm k g (r • d) ∂σ) =
        oscK (-k) r * M (helm k g) r := by
    have he : (∫ d, fundamental k (r • d) * helm k g (r • d) ∂σ) =
        (r⁻¹ • oscK (-k) r) * spherical (helm k g) r := by
      rw [spherical, ← integral_const_mul]
      exact integral_congr_ae (Round.ae_unit.mono fun d hd => by
        dsimp only [fundamental]
        rw [rad_smul, hd, abs_of_pos hr, mul_one])
    rw [he, smul_mul_assoc, smul_smul, sq, mul_inv_cancel_right₀ hr.ne',
      M, mul_smul_comm]
  let derivand := fun r => oscK (-k) r * M (helm k g) r
  have ae := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono eq
  have int : IntegrableOn derivand (Ioi 0) := (polar_integrable hi).congr ae
  have val := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => W_der k hg r) int ht
  have nz : (4 * π : ℂ) ≠ 0 := by exact_mod_cast (show (4 * π : ℝ) ≠ 0 by positivity)

  rw [Round.integral_polar hi, show (3:ℕ)-1 = 2 from rfl, integral_congr_ae ae,
    val, W_zero, zero_sub, cK, neg_mul_neg, inv_mul_cancel_left₀ nz]

lemma helm_potential (k : ℤ) (h : Source f) (t : Tr) (x : V₃) :
    helm k (fun y => potential k f (t,y)) x = f (t,x) := by
  let K (z y : V₃) := fundamental k z * f (t,y+z)
  have jd (x) (n) : JetDominated volume n K x :=
    shift_dom (contDiff_const.prodMk contDiff_id) k h x n
  have sm : ContDiff ℝ ∞ (fun y => ∫ z, K z y) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      contDiffAt_infty.mpr fun n => (jd y n).contDiffAt
  have s : ContDiff ℝ ∞ (fun y => f (t,y)) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  have ss (z) : ContDiff ℝ ∞ (fun y => f (t,y+z)) :=
    s.comp (contDiff_id.add contDiff_const)
  have g : shift f t x = (fun z => f (t,z+x)) :=
    funext fun z => by rw [shift,add_comm]
  obtain ⟨hi,he⟩ := helm_int k (jd x 2)
  have eq z : helm k (K z) x = fundamental k z * helm k (shift f t x) z := by
    unfold K
    rw [g, helm_mul _ (ss z), helm_shift k s, helm_shift k s, add_comm]
  simp_rw [eq] at hi he
  exact (helm_mul k sm _ x).trans (by
    rw [he, radial_FTC k (g.symm ▸ ss x) hi (W_top k h t x), shift, add_zero])

/-! ## Splitting the defining integral at infinity -/

private def cut (v : V₃) := Real.smoothTransition (2 - 8*rad v^2)

private lemma cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_sq_rad))

private lemma cut_on {v : V₃} (h : rad v ≤ 1/4) : cut v = 1 := by
  have hsq := pow_le_pow_left₀ (rad_nonneg _) h 2
  exact Real.smoothTransition.one_of_one_le (by linarith only [hsq])

private lemma cut_off {v : V₃} (h : 1/2 ≤ rad v) : cut v = 0 := by
  have hsq := pow_le_pow_left₀ (by norm_num) h 2
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [hsq])

/-- A harmless regularized radius (only used where `rad ≥ 1/2`). -/
private def rr (v : V₃) := √(rad v ^ 2 + cut v)

private lemma rr_sq_pos (v : V₃) : 0 < rad v ^ 2 + cut v := by
  obtain rfl | hv := eq_or_ne v 0
  · rw [cut_on (by simp),rad_zero]; norm_num
  · exact add_pos_of_pos_of_nonneg (pow_pos (rad_pos_iff.mpr hv) _)
      (Real.smoothTransition.nonneg _)

private lemma rr_pos (v : V₃) : 0 < rr v := Real.sqrt_pos.mpr (rr_sq_pos v)

private lemma rr_smooth : ContDiff ℝ ∞ rr :=
  (contDiff_sq_rad.add cut_smooth).sqrt (fun v => (rr_sq_pos v).ne')

private lemma rr_far {v : V₃} (h : 1/2 ≤ rad v) : rr v = rad v := by
  rw [rr, cut_off h, add_zero, Real.sqrt_sq (rad_nonneg _)]

private def dotL : V₃ →L[ℝ] V₃ →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)).toContinuousLinearMap

private def amp (v : V₃ × V₃) := cut v.1 * (rr (v.1-v.2))⁻¹

private def slope (v : V₃ × V₃) :=
  (rr (v.1-v.2)+1)⁻¹ • ((v.1-v.2)-v.2)

private lemma amp_smooth : ContDiff ℝ ∞ amp :=
  (cut_smooth.comp contDiff_fst).mul
    ((rr_smooth.inv (fun v => (rr_pos v).ne')).comp (contDiff_fst.sub contDiff_snd))

private lemma slope_smooth : ContDiff ℝ ∞ slope :=
  (((rr_smooth.add contDiff_const).inv
    (fun v => (add_pos (rr_pos v) one_pos).ne')).comp (contDiff_fst.sub contDiff_snd)).smul
    ((contDiff_fst.sub contDiff_snd).sub contDiff_snd)

/-- Coordinates on the compactified side: `(p,t,d)`. -/
private abbrev CompactParam := ℝ × Tr × V₃

private def core (k : ℤ) (f : Tr × V₃ → ℂ) (y : V₃) (w : CompactParam) :=
  let v := (w.1 • y,w.2.2)
  (amp v • oscK (-k) (y ⬝ᵥ slope v)) * f (w.2.1, y)

private def waveCore (k : ℤ) (y : V₃) (w : CompactParam) :=
  let v := (w.1 • y,w.2.2)
  amp v • oscK (-k) (y ⬝ᵥ slope v)

private lemma waveCore_jet (k : ℤ) (y : Hy V₃) {w : Hy CompactParam} (hw : ‖w‖ ≲ 1)
    {b : Budget} (hy : ‖y‖ ≲[b] 1) : AllJetAt b 1 (waveCore k y) w := by
  by_cases hoff : Ev (1/2 < rad (w.1 • y))
  · refine AllJetAt.zero.congr (hoff.mono fun hi => ?_)
    have c : Continuous (fun z : CompactParam => rad (z.1 • y)) :=
      continuous_rad.comp (continuous_fst.smul continuous_const)
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds hi)] with z hz
    simp only [waveCore, amp, cut_off hz.le, zero_mul, zero_smul]
  have hv : ‖(w.1 • y,w.2.2)‖ ≲ 1 := by
    have le : Ev (‖w.1 • y‖ ≤ 1/2) :=
      (ev_not.mpr hoff).mono fun hi => (norm_le_rad _).trans (not_lt.mp hi)
    vgrow [hw, le]
  have jv : AllJetAt b 1 (fun z : CompactParam => (z.1 • y,z.2.2)) w := by
    jgrow [hw,hy]
  have ja := jv.comp_left (jet_finite amp_smooth hv)
  have js := jv.comp_left (jet_finite slope_smooth hv)
  have jd := (AllJetAt.const (x := w) hy).bilinear dotL js
  simp only [mul_one] at jd
  have jo := jd.comp_left (jet_osc (-k) _ _)
  simpa only [one_mul] using! ja.smul jo

private lemma core_cont (k : ℤ) (h : Source f) (w : CompactParam) :
    Continuous (fun y => core k f y w) := by
  have hv : Continuous (fun y : V₃ => (w.1 • y,w.2.2)) :=
    by fun_prop
  have hd := dotL.continuous.clm_apply (slope_smooth.continuous.comp hv)
  exact ((amp_smooth.continuous.comp hv).smul ((continuous_oscK (-k)).comp hd)).mul
    (h.smooth.continuous.comp (continuous_const.prodMk continuous_id))

private lemma core_dom (k : ℤ) (h : Source f) (w₀ : CompactParam) (n : ℕ) :
    JetDominated volume n (core k f) w₀ := by
  refine dom (.of_forall (fun w => (core_cont k h w).aestronglyMeasurable))
    integrable_wt (fun w hw y => ?_) _
  change AllJetAt Budget.base (wt y)
    (fun z => waveCore k y z * f (z.2.1, y)) w
  have hw := small hw
  by_cases hy : ‖y‖ ≲ 1
  · have jf : AllJetAt Budget.base 1 f (w.2.1,y) :=
      jet_finite h.smooth (by vgrow [hw,hy])
    have hb := Budget.bound_base.mpr hy
    jgrow [hw,hy,jf,waveCore_jet k y hw hb,wt_same hb]
  · obtain ⟨s,hs,j⟩ := h.tiny_jet w.2.1 (by vgrow [hw]) y hy
    apply wt_jet (spend ‖y‖) hs
    jgrow [hw,j,waveCore_jet k y hw (spend ‖y‖),spend ‖y‖]

/-! ## Far-source tail -/

private def tail (k : ℤ) (f : Tr × V₃ → ℂ) (z : V₃) (w : CompactParam) :=
  let p := w.1
  let y := p⁻¹ • w.2.2 + z
  ((p⁻¹ * (1-cut (p • y))) • oscK k p⁻¹) * f (w.2.1,y)

private lemma tail_zero (k : ℤ) (f : Tr × V₃ → ℂ) (z : V₃) (w : CompactParam) (hw : w.1 = 0) :
    tail k f z w = 0 := by
  simp [tail,hw]

private lemma tail_cont (k : ℤ) (h : Source f) (w : CompactParam) :
    Continuous (fun z => tail k f z w) := by
  have hc := cut_smooth.continuous
  have hf := h.smooth.continuous
  unfold tail; fun_prop

private lemma tail_smooth (k : ℤ) (h : Source f) (z : V₃) (w : CompactParam) (hw : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (tail k f z) w := by
  have hc := cut_smooth
  have hf := h.smooth
  have ho : ContDiff ℝ ∞ (oscK k) := contDiff_oscK k
  unfold tail; fun_prop (disch := assumption)

private lemma cut_jet (b : Budget) (x : Hy V₃) : AllJetAt b 1 cut x := by
  by_cases hx : ‖x‖ ≲ 1
  · exact jet_finite cut_smooth hx
  · have hoff : Ev (1/2 < rad x) := by
      have le : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad _)
      ugrow [hx,le]
    refine AllJetAt.zero.congr (hoff.mono fun hi => ?_)
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hi)]
      with y hy using cut_off hy.le

private lemma tail_rule (k : ℤ) {b : Budget} {a : Hy ℝ}
    {z : Hy V₃} {w : Hy CompactParam}
    (hz : ‖z‖ ≲[b] 1) (hw : ‖w‖ ≲ 1) (hp : w.1 ≐[b] 1)
    (hf : AllJetAt b a f (w.2.1,w.1⁻¹ • w.2.2 + z)) :
    AllJetAt b a (tail k f z) w := by
  have ji : AllJetAt b 1 (fun x => x.1⁻¹) w := by jgrow [hw,hp]
  unfold tail
  dsimp only
  jgrow [hw,hz,ji,hf,cut_jet b (w.1 • (w.1⁻¹ • w.2.2 + z)), jet_osc k b w.1⁻¹]

private lemma tail_bound (k : ℤ) (h : Source f) (z : Hy V₃)
    {w : Hy CompactParam} (hw : ‖w‖ ≲ 1) (hp : Ev (w.1 ≠ 0)) :
    AllJetAt Budget.base (w.1^2 * wt z) (tail k f z) w := by
  let y : Hy V₃ := w.1⁻¹ • w.2.2 + z
  by_cases hoff : Ev (rad (w.1 • y) < 1/4)
  · refine AllJetAt.zero.congr ((hp.and hoff).mono fun hi => ?_)
    have hp' : w.1 ≠ 0 := hi.1
    have hc : ContinuousAt (fun x : CompactParam => rad (x.1 • (x.1⁻¹ • x.2.2 + z))) w :=
      continuous_rad.continuousAt.comp (by fun_prop (disch := assumption))
    filter_upwards [hc.eventually (gt_mem_nhds hi.2)] with x hx
    have he : cut (x.1 • (x.1⁻¹ • x.2.2 + z)) = 1 := cut_on hx.le
    simp only [tail,he,sub_self,mul_zero,zero_smul,zero_mul]
  have far : 1 ≲ w.1*‖y‖ := by
    vgrow [ev_not.mpr hoff, rad_cmp (w.1 • y)]
  have hz : ‖z‖ ≲ ‖y‖ := by
    unfold y at far ⊢
    vgrow! [far,hw]
  have ep : w.1 ≲ 1 := by vgrow [hw]
  by_cases hy : ‖y‖ ≲ 1
  · have pp : w.1 ≐[Budget.base] 1 := by ugrow [hy,far,ep]
    have zz := Budget.bound_base.mpr (hz.trans hy)
    have jf : AllJetAt Budget.base 1 f (w.2.1,y) := jet_finite h.smooth (by vgrow [hw,hy])
    exact (tail_rule k zz hw pp jf).mono (by ugrow [pp,wt_same zz])
  · obtain ⟨s,hs,jf⟩ := h.tiny_jet w.2.1 (by vgrow [hw]) y hy
    have pp : w.1 ≐[Bgt ‖y‖] 1 := by ugrow [spend ‖y‖,far,ep]
    have zz : ‖z‖ ≲[Bgt ‖y‖] 1 := by ugrow [spend ‖y‖,hz]
    intro n
    have j := tail_rule k zz hw pp jf n
    exact ⟨j.cd, by ugrow [j.bound,hs,pp,wt_same zz]⟩

private lemma tail_flat (k : ℤ) (h : Source f) (z : V₃)
    (w : CompactParam) (hw : w.1 = 0) :
    ContDiffAt ℝ ∞ (tail k f z) w ∧ ∀ n, jnorm n (tail k f z) w = 0 := by
  refine extend_zero (f := tail k f z) (Z := {x : CompactParam | x.1 = 0}) isOpen_univ (fun _ _ => tail_zero _ _ _ _)
    (fun _ _ => tail_smooth _ h _ _) ?_ trivial hw
  intro x _ hx y hy hp n
  have d : ‖y - x‖ ≺ 1 := by
    simpa only [dist_eq_norm] using near_nhds_iff.mp hy
  have le : Ev (|y.1| ≤ ‖y - x‖) := by
    change x.1 = 0 at hx
    exact .of_forall (by intro; simpa [hx] using norm_fst_le (y-x))
  ugrow [d,le,(tail_bound k h z (small hy) hp n).bound]

private lemma tail_dom (k : ℤ) (h : Source f) (w : CompactParam) (n : ℕ) :
    JetDominated volume n (fun z x => fundamental k z * tail k f z x) w := by
  refine singular_dom k (.of_forall fun _ => (tail_cont k h _).measurable) ?_ _
  intro y hy z
  by_cases hp : Ev (y.1 ≠ 0)
  · have sy := small hy
    exact (tail_bound k h z sy hp).mono (by vgrow [sy])
  · intro n
    have hh := (ev_not.mpr hp).mono fun hi => tail_flat k h z y (not_not.mp hi)
    have hz : Ev (jnorm n (tail k f z) y = 0) := hh.mono fun hi => hi.2 _
    exact ⟨hh.mono (fun hi => contDiffAt_infty.mp hi.1 _), by ugrow [hz]⟩

private def face (k : ℤ) (f : Tr × V₃ → ℂ) (w : CompactParam) :=
  cK * ((∫ y, core k f y w) + ∫ z, fundamental k z * tail k f z w)

private lemma face_smooth (k : ℤ) (h : Source f) : ContDiff ℝ ∞ (face k f) :=
  contDiff_iff_contDiffAt.mpr fun w => contDiffAt_infty.mpr fun n =>
    contDiffAt_const.mul ((core_dom k h w n).contDiffAt.add (tail_dom k h w n).contDiffAt)

private lemma face_zero (k : ℤ) (t : Tr) (d : V₃) (hd : rad d = 1) :
    face k f (0,t,d) = cK * ∫ y, oscK k (d ⬝ᵥ y) * f (t,y) := by
  have rad : rr (-d) = 1 := by rw [rr_far (by rw [rad_neg,hd]; norm_num),rad_neg,hd]
  have a : amp (0,d) = 1 := by simp [amp,rad,cut_on (v := 0) (by simp)]
  have s : slope (0,d) = -d := by
    simp only [slope, zero_sub,rad]
    rw [sub_eq_add_neg, ← two_smul ℝ (-d), one_add_one_eq_two, inv_smul_smul₀ (by norm_num)]
  unfold face
  simp_rw [tail_zero _ _ _ (0,t,d) rfl, mul_zero, integral_zero, add_zero, core,
    zero_smul, a,s,dotProduct_neg,oscK_neg,neg_neg,one_smul,dotProduct_comm _ d]

private lemma phase_far {d z : V₃} {r : ℝ} (hd : rad d = 1) (hr : r ≠ 0) :
    (r • d + z) ⬝ᵥ (r⁻¹ • z - d) = (rad z - r) * (r⁻¹ * rad z + 1) := by
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, ← rad_sq z, rad_eq_one.mp hd,
    dotProduct_comm d z]
  simp only [smul_eq_mul]
  field_simp; ring

private lemma waveCore_far (k : ℤ) {d : V₃} (hd : rad d = 1) {r : ℝ}
    (hr : 0 < r) (z : V₃) (t : Tr) :
    let y := r • d + z
    let v := r⁻¹ • y
    waveCore k y (r⁻¹,t,d) =
      fundamental k z * ((r * cut v) • oscK k r) := by
  intro y v
  change (cut v * (rr (v-d))⁻¹) • oscK (-k) (y ⬝ᵥ slope (v,d)) = _
  rcases le_total (1/2) (rad v) with hv|hv
  · simp only [cut_off hv, zero_mul, mul_zero, zero_smul]
  have hz : 1/2 ≤ rad (v-d) := by
    rw [rad_sub_comm]
    refine le_trans ?_ (rad_sub_rad_le d v)
    rw [hd]; linarith only [hv]
  have e : v-d = r⁻¹ • z := by
    rw [show v = r⁻¹ • (r • d + z) from rfl, smul_add, inv_smul_smul₀ hr.ne',
      add_sub_cancel_left]
  have R : rr (v-d) = r⁻¹ * rad z := by
    rw [rr_far hz, e, rad_smul, abs_of_pos (inv_pos.mpr hr)]
  have phase : y ⬝ᵥ slope (v,d) = rad z - r := by
    have p : y ⬝ᵥ (v-d-d) = (rad z-r)*(rr (v-d)+1) := by
      rw [R,e]; exact phase_far hd hr.ne'
    rw [slope, dotProduct_smul, p, smul_eq_mul, mul_comm (rad z-r),
      inv_mul_cancel_left₀ (add_pos (rr_pos _) one_pos).ne']
  rw [phase, sub_eq_add_neg _ r, oscK_add, oscK_neg, neg_neg, R, mul_inv_rev,
    inv_inv, fundamental, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

private lemma face_far (k : ℤ) (h : Source f) (t : Tr) (r : ℝ) (hr : 0 < r)
    (d : V₃) (hd : rad d = 1) :
    potential k f (t,r • d) = r⁻¹ • (oscK (-k) r * face k f (r⁻¹,t,d)) := by
  let w := (r⁻¹,t,d)
  have add (z : V₃) :
      core k f (r • d + z) w + fundamental k z * tail k f z w =
      (r • oscK k r) * (fundamental k z * f (t,r • d + z)) := by
    change waveCore k _ (r⁻¹,t,d) * f _ + _ = _
    rw [waveCore_far k hd hr z t]
    dsimp only [tail,w]
    rw [inv_inv, ← mul_assoc (fundamental k z), ← add_mul,
      ← mul_add, ← add_smul, ← mul_add, add_sub_cancel, mul_one, mul_comm (fundamental k z),
      mul_assoc]
  change _ = r⁻¹ • (oscK (-k) r * face k f w)
  rw [face, ← integral_add_left_eq_self (fun y => core k f y w) (r • d),
    ← integral_add ((core_dom k h w 0).integrable.comp_add_left _)
      (tail_dom k h w 0).integrable]
  simp_rw [add]
  rw [integral_const_mul, mul_left_comm cK, ← mul_assoc, mul_smul_comm,
    oscK_mul, neg_add_cancel, oscK_zero, smul_mul_assoc, one_mul, inv_smul_smul₀ hr.ne']
  rfl

lemma potential_far (k : ℤ) (h : Source f) :
    ∃ B : ℝ × Tr × V₃ → ℂ, ContDiff ℝ ∞ B ∧
      (∀ t d, rad d = 1 → B (0,t,d) = cK * ∫ y, oscK k (d ⬝ᵥ y) * f (t,y)) ∧
      (∀ t (r : ℝ), 0 < r → ∀ d, rad d = 1 →
        potential k f (t,r • d) = r⁻¹ • (oscK (-k) r * B (r⁻¹,t,d))) :=
  ⟨_, face_smooth k h, face_zero k, face_far k h⟩

theorem kernel : HelmKernel where
  solve k _ hf := by
    have h := source_of_rapid hf
    obtain ⟨B,hB,_,far⟩ := potential_far k h
    refine ⟨_, B, potential_smooth k h, hB, helm_potential k h,
      fun t hz x => ?_, far⟩
    simp [potential,hz]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Polar.RB.kernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB
