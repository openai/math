module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRigidity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity.Curl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Conformal rigidity: local theory of the scale

As in Paper V (conformal rigidity at finite regularity), show that
`F* h = f⁻² g` between Einstein metrics yields the pure-trace Hessian
equation. We do this in dimension ≥ 3; then, in 4D, prove rigidity.

## Hessian equation
To handle a C² map, here we first upgrade regularity: if both metrics
are C² (even without Einstein), the scale function is C² and the
map is C³. Indeed the Christoffel symbols of `f⁻² g`, viewed as a matrix
of one-forms, have continuous weak curl by pullback from `h`. Raising an
index and applying the conformal Christoffel formula, we find the same
for all `v^j dx^k − v^k dx^j`, where `v` is the metric gradient of `f`.
Now apply the elementary analytic criterion in `Curl`.

After this regularity argument, we just use the classical Schouten law.
We get `∇²f = b g`, with `b = coeff Λ μ g f`.
See `conformal_regular` and `equation_of_conformal`.

## Rigidity
Commute the Hessian equation: `db = −(Λ/3) df` and Weyl annihilates `v`.
So where Weyl has nonzero square, `v = 0` (`trivial_kernel`). Then the
equation propagates vanishing locally; `f` is locally constant.
See `propagate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section
open scoped Est TensRing
open Filter Topology

section

/-! ## Regularity -/

variable {d : ℕ} {g h g' : X d → Mat d} {x : X d} {f : X d → ℝ} {F : X d → X d}

lemma curl_pull (hh : MetricAt 2 h (F x)) (hF : CAt 2 F x)
    (hne : (jac F x).det ≠ 0) (he : pullMetric F h =ᶠ[𝓝 x] g')
    (k j : Fin d) : CurlAt x (fun i y => christ g' y k i j) := by
  have hhreg := hh.reg
  have hc : CurlAt x (fun i y => pullChrist F y (christ h (F y)) k i j) := by
    unfold pullChrist
    refine CurlAt.sum fun a => CurlAt.mul (CurlAt.add ?_ (.of_c1 fun i => ?_)) ?_
    · -- Only term not already C¹: exact derivative
      have hp : CAt 1 (pd j F) x := hF.pd j le_rfl
      apply (CurlAt.grad (CAt.pi_iff.mp hp a)).congr
      intro i
      filter_upwards [hp.ev (by decide)] with y hy
      exact (pd_apply i hy.diff1 a).symm
    · est
      exact hh.det
    · est
  apply hc.congr
  intro i
  filter_upwards [he.eventuallyEq_nhds, hF.ev (by decide),
    hF.continuousAt.eventually ((hh.lower (show 1 ≤ 2 by decide)).ev (by decide)),
    ev_jac_det (hF.lower (by decide)) hne] with y he hF hh hne
  rw [← christ_pull hh hF hne, christ_congr he]

lemma scale_two (hd : 2 < d) (hg : MetricAt 2 g x)
    (hf : CAt 1 f x) (hne : f x ≠ 0)
    (hc : ∀ k j, CurlAt x (fun i y => christ (fun z => (f z)⁻¹ ^ 2 • g z) y k i j)) :
    CAt 2 f x := by
  let Γ := christ (fun z => (f z)⁻¹ ^ 2 • g z)
  have hconn : CAt 1 (christ g) x := christ_reg hg.reg hg.det
  have hginv : CAt 1 (fun y => (g y).inv) x := hg.inv.reg.lower (by decide)
  -- The key regularity upgrade
  have hv : CAt 1 (gradVec g f) x := by
    refine CAt.pi_iff.mpr (CurlAt.recover hd ?_)
    intro j k
    have h : CurlAt x (fun i y =>
        (∑ l, (g y).inv j l * (f y * (christ g y k i l - Γ y k i l))) -
          (g y).inv j k * pd i f y) := by
      apply CurlAt.sub
      · refine CurlAt.sum fun l => ?_
        exact ((.sub (.of_c1 fun i => by est) (hc k l) : CurlAt x _).mul hf).mul (by est)
      · exact (CurlAt.grad hf).mul (by est)
    -- Exactly vʲ dxᵏ − vᵏ dxʲ by the Christoffel formula
    apply h.congr
    intro i
    have hg1 : MetricAt 1 g x := hg.lower (by decide)
    filter_upwards [hg1.ev (by decide), hf.ev (by decide),
      hf.continuousAt.eventually_ne hne] with y hg hf hne
    simp only [plane, Γ, christ_conformal hg hf hne]
    unfold gradVec gradCov Mat.mv
    tens_ring [mul_inv_cancel₀ hne, hg.isMetric.symm, Mat.inv_mm_sum hg.det]
  have hv' : CAt 1 (gradCov f) x := by
    apply CAt.congr ((hg.reg.lower (by decide)).mv hv)
    filter_upwards [hg.ev_isMetric] with y hy
    exact (Mat.mv_inv_mv hy.det _).symm
  exact CAt.succ_of_pd ((hf.ev (by decide)).mono fun _ hy => hy.diff1) (CAt.pi_iff.mp hv')

lemma scale_one (hd : 2 < d) (hg : MetricAt 1 g x) (hg' : CAt 1 g' x)
    (hp : ∀ᶠ y in 𝓝 x, 0 < f y) (he : g' =ᶠ[𝓝 x] (fun y => (f y)⁻¹ ^ 2 • g y)) :
    CAt 1 f x := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hx : 0 < f x := hp.self_of_nhds
  have h : CAt 1 (fun y => (f y)⁻¹ ^ 2) x := by
    apply CAt.congr ((hg.reg.trace hg.det hg').div_const (d : ℝ))
    filter_upwards [he, hg.ev_isMetric] with y he hy
    rw [he, Mat.trace_smul, hy.trace_self, mul_div_cancel_right₀ _ hd']
  have hi : CAt 1 (fun y => ((f y)⁻¹ ^ 2)⁻¹) x := h.inv (by positivity)
  apply CAt.congr (hi.sqrt (by positivity))
  filter_upwards [hp] with y hy
  rw [inv_pow, inv_inv, Real.sqrt_sq hy.le]

/-- Regularity boost for conformal maps between C² metrics. -/
public lemma conformal_regular (hd : 2 < d)
    (hg : MetricAt 2 g x) (hh : MetricAt 2 h (F x)) (hF : CAt 2 F x)
    (hp : ∀ᶠ y in 𝓝 x, 0 < f y)
    (he : pullMetric F h =ᶠ[𝓝 x] (fun y => (f y)⁻¹ ^ 2 • g y)) :
    CAt 2 f x ∧ CAt 3 F x ∧ (jac F x).det ≠ 0 := by
  have hx : 0 < f x := hp.self_of_nhds
  have h₁ := scale_one hd (hg.lower (by decide))
    (pullMetric_reg hF (hh.reg.lower (by decide))) hp he
  have hJ : (jac F x).det ≠ 0 := by
    apply det_of_pullMetric (G := fun y => (f y)⁻¹ ^ 2 • g y) _ he.eq_of_nhds
    rw [Mat.det_smul]
    exact mul_ne_zero (by positivity) hg.det
  have h₂ := scale_two hd hg h₁ hx.ne' (curl_pull hh hF hJ he)
  have hm : MetricAt 2 (fun y => (f y)⁻¹ ^ 2 • g y) x :=
    hg.conformal ((h₂.inv hx.ne').pow 2) (by positivity)
  exact ⟨h₂, reg_of_pullMetric hF hm hh he, hJ⟩

/-! ## Pure-trace Hessian -/

/-- Coefficient in the pure-trace Hessian equation. -/
@[expose] public def coeff (Λ μ : ℝ) (g : X d → Mat d) (f : X d → ℝ) (x : X d) : ℝ :=
  let D := 2 * ((d : ℝ) - 1)
  f x * ((μ / D * (f x)⁻¹ ^ 2 - Λ / D) +
    (g x).inv.bil (gradCov f x) (gradCov f x) / (2 * f x ^ 2))

/-- Equation for the scale, at one point. -/
public structure Equation (Λ : ℝ) (g : X d → Mat d) (f b : X d → ℝ) (x : X d) : Prop where
  metric : MetricAt 2 g x
  einstein : ric g x = Λ • g x
  reg : CAt 2 f x
  coeff_reg : CAt 1 b x
  eqn : hess g f x = b x • g x

lemma schouten_ein {Λ : ℝ} (hd : 2 < d) (hg : (g x).IsMetric)
    (hr : ric g x = Λ • g x) :
    schouten g x = (Λ / (2 * ((d : ℝ) - 1))) • g x := by
  rw [schouten, scal, hr, Mat.trace_smul, hg.trace_self, ← sub_smul, smul_smul]
  congr 1
  have hd' : 2 < (d : ℝ) := by exact_mod_cast hd
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd₂ := sub_ne_zero.mpr hd'.ne'
  field_simp
  ring

/-- The pure-trace Hessian equation for conformally related Einstein metrics. -/
public lemma equation_of_conformal {Λ μ : ℝ} (hd : 2 < d)
    (hg : MetricAt 2 g x) (hh : MetricAt 2 h (F x))
    (rg : ric g x = Λ • g x) (rh : ric h (F x) = μ • h (F x))
    (hF : CAt 2 F x)
    (hp : ∀ᶠ y in 𝓝 x, 0 < f y)
    (he : pullMetric F h =ᶠ[𝓝 x] (fun y => (f y)⁻¹ ^ 2 • g y)) :
    Equation Λ g f (coeff Λ μ g f) x := by
  obtain ⟨hf, hF', hJ⟩ := conformal_regular hd hg hh hF hp he
  have hne := hp.self_of_nhds.ne'
  refine ⟨hg, rg, hf, ?_, ?_⟩
  · have hv := gradCov_reg (k := 1) hf
    have hf₁ : CAt 1 f x := hf.lower (by decide)
    exact hf₁.mul ((((CAt.const _).mul ((hf₁.inv hne).pow _)).sub (CAt.const _)).add
      ((hg.inv.reg.lower (by decide) |>.bil hv hv).div ((CAt.const _).mul (hf₁.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hne))))
  · have q := schouten_pull hh hF' hJ
    rw [schouten_ein hd hh.isMetric rh, Mat.smul_pull, ← pullMetric, he.eq_of_nhds,
      schouten_congr he, schouten_conformal hd hg hf hne, schouten_ein hd hg.isMetric rg,
      add_comm] at q
    rw [← smul_inv_smul₀ hne (hess g f x),
      eq_sub_of_add_eq (sub_eq_iff_eq_add.mp q)]
    unfold coeff
    module

end

/-! ## Algebraic lemma -/

variable {v : X 4}

lemma repeat_index : ∀ e a b c d : Fin 4,
    e = a ∨ e = b ∨ e = c ∨ e = d ∨ a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  intro e a b c d
  by_contra h
  have : [e, a, b, c, d].Nodup := by simpa [and_assoc] using h
  simpa using this.length_le_card

/-- Alternating four-tensor with nontrivial kernel vanishes. -/
lemma top_form (hne : v ≠ 0) {W : Arr4 4}
    (hs : ∀ a b c d, W a b c d = -W b a c d)
    (hr : ∀ a b c d, W a b c d = -W b c d a)
    (hv : ∀ b c d, ∑ a, v a * W a b c d = 0) (a b c d : Fin 4) :
    W a b c d = 0 := by
  by_contra h
  apply hne
  funext i
  have ortho (u : X 4) : (∑ e, v e * u e) * W a b c d = 0 := by
    have expand (e : Fin 4) : u e * W a b c d =
        u a * W e b c d + u b * W a e c d + u c * W a b e d + u d * W a b c e := by
      -- u ∧ W = 0 since two of the five indices agree
      rcases repeat_index e a b c d with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals tens_ring [hs, hr]
    tens_ring [hs, hr, expand, hv]
  have := (mul_eq_zero.mp (ortho (fun e => if e = i then 1 else 0))).resolve_right h
  simpa using this

/-- In dimension four, a trace-free curvature tensor with nonzero square
has trivial kernel (as the map inserting a vector in the first slot).
No algebraic Bianchi identity required. -/
public lemma trivial_kernel {g : Mat 4} {R : Arr4 4}
    (hs : ∀ a b c d, R a b c d = -R b a c d)
    (hp : ∀ a b c d, R a b c d = R c d a b)
    (hr : ∀ b d, ∑ a, ∑ c, g.inv a c * R a b c d = 0)
    (hk : g.pair4 R R ≠ 0)
    (hv : ∀ b c d, ∑ a, v a * R a b c d = 0) : v = 0 := by
  by_contra h
  -- Wedge any two of the curvature 2-forms. The result is zero by horizontality.
  have wedge (i j k l : Fin 4) : ∀ a b c d,
      R a b i j * R c d k l +
      R a c i j * R d b k l +
      R a d i j * R b c k l +
      R c d i j * R a b k l +
      R d b i j * R a c k l +
      R b c i j * R a d k l = 0 := by
    refine top_form h ?_ ?_ ?_
    · intros; tens_ring [hs]
    · intros; tens_ring [hs]
    · intros; tens_ring [hs, hv]
  -- Contract (a,k) (b,l) (c,i) (d,j).
  -- Of the six terms only Kretschmann survives: the others involve Ricci.
  apply hk
  unfold Mat.pair4 Mat.pair
  tens_ring [hs, hp, hr, wedge]

/-! ## Commutation -/

variable {g : X 4 → Mat 4} {f b : X 4 → ℝ} {Λ : ℝ} {x : X 4}

/-- Differential system for (coefficient, gradient). -/
def rhs (Λ : ℝ) (g : X 4 → Mat 4) (i : Fin 4) (p : X 4 × (ℝ × X 4)) : ℝ × X 4 :=
  (-Λ / 3 * p.2.2 i, fun j => p.2.1 * g p.1 i j + ∑ k, christ g p.1 k i j * p.2.2 k)

lemma Equation.grad_reg (h : Equation Λ g f b x) : CAt 1 (gradCov f) x :=
  gradCov_reg h.reg

lemma Equation.rhs_reg (h : Equation Λ g f b x) (i : Fin 4) :
    CAt 1 (rhs Λ g i) (x, b x, gradCov f x) := by
  have hg := h.metric.reg
  unfold rhs
  est
  exact h.metric.det

lemma Equation.nabla (h : Equation Λ g f b x) :
    nabla1 g (gradCov f) x = b x • g x :=
  (nabla1_gradCov g h.reg).trans h.eqn

lemma Equation.system (h : Equation Λ g f b x) (i : Fin 4) :
    pd i (gradCov f) x = (rhs Λ g i (x, b x, gradCov f x)).2 := by
  funext j
  exact sub_eq_iff_eq_add.mp (congrFun (congrFun h.nabla i) j)

lemma commute (he : ∀ᶠ y in 𝓝 x, Equation Λ g f b y) (i j k : Fin 4) :
    pd i b x * g x j k - pd j b x * g x i k =
      -∑ a, gradVec g f x a * riem g x a k i j := by
  have h := he.self_of_nhds
  -- Enough regularity to commute
  have hr : CAt 2 (gradCov f) x := by
    apply CAt.succ_of_pd (k := 1) (he.mono fun _ hy => hy.grad_reg.diff1)
    intro l
    exact CAt.congr
      (((h.rhs_reg l).chain (f := fun y => (y, b y, gradCov f y))
        (contDiffAt_id.prodMk (h.coeff_reg.prodMk h.grad_reg))).snd)
      (he.mono fun _ hy => hy.system l)
  -- covariant derivative of b g
  have expand l m n : nabla2 g (nabla1 g (gradCov f)) x l m n =
      pd l b x * g x m n := by
    have hg : MetricAt 1 g x := h.metric.lower (by decide)
    have tz : nabla2 g g x l m n = (0 : ℝ) := by rw [nabla2_metric hg]; rfl
    rw [nabla2_congr .rfl (he.mono fun _ hy => hy.nabla)]
    unfold nabla2 at tz ⊢
    rw [pd_smul _ h.coeff_reg.diff1 hg.reg.diff1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    tens_ring [tz]
  rw [← expand, ← expand, nabla1_comm h.metric hr]
  unfold gradVec Mat.mv
  tens_ring [curvature_riem h.metric.det, h.metric.isMetric.inv.symm]

lemma Equation.weyl (h : Equation Λ g f b x) (a k i j : Fin 4) :
    riem g x a k i j = StableAttractors.weyl g x a k i j +
      Λ / 3 * (g x a i * g x k j - g x a j * g x k i) := by
  simp only [StableAttractors.weyl, Pi.sub_apply, kulkarni, schouten_ein (by decide) h.metric.isMetric h.einstein,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma annihilate (he : ∀ᶠ y in 𝓝 x, Equation Λ g f b y) (i j k : Fin 4) :
    (pd i b x + Λ / 3 * gradCov f x i) * g x j k -
      (pd j b x + Λ / 3 * gradCov f x j) * g x i k =
      -∑ a, gradVec g f x a * weyl g x a k i j := by
  have h := he.self_of_nhds
  have hg := h.metric.isMetric
  have grad (i) : gradCov f x i = ∑ a, g x i a * gradVec g f x a :=
    congrFun (Mat.mv_inv_mv hg.det _).symm i
  have q := commute he i j k
  simp only [h.weyl] at q
  rw [grad, grad]
  tens_ring [q, hg.symm]

lemma coeff_pd (he : ∀ᶠ y in 𝓝 x, Equation Λ g f b y) (i : Fin 4) :
    pd i b x + Λ / 3 * gradCov f x i = 0 := by
  have h := he.self_of_nhds
  have hg := h.metric.isMetric
  let E i := pd i b x + Λ / 3 * gradCov f x i
  change E i = 0
  calc
    _ = (∑ j, ∑ k, (g x).inv j k *
        (E i * g x j k - E j * g x i k)) / 3 := by
      tens_ring [hg.symm, hg.inv.symm, Mat.mm_inv_sum hg.det]
    _ = 0 := by
      simp only [E, annihilate he]
      tens_ring [hg.inv.symm, weyl_skew_left h.metric, weyl_exchange h.metric,
        trace_weyl (by decide) h.metric]

lemma grad_zero (he : ∀ᶠ y in 𝓝 x, Equation Λ g f b y)
    (hk : kretsch g x ≠ 8 * Λ ^ 2 / 3) : gradCov f x = 0 := by
  have h := he.self_of_nhds
  have hg := h.metric.isMetric
  have hw : (g x).pair4 (weyl g x) (weyl g x) ≠ 0 := by
    intro hw
    apply hk
    unfold kretsch Mat.pair4 Mat.pair at *
    simp only [h.weyl]
    tens_ring [hw, hg.symm, hg.inv.symm, Mat.mm_inv_sum hg.det, weyl_skew_left h.metric,
      weyl_exchange h.metric, trace_weyl (by decide) h.metric]
  have hv : gradVec g f x = 0 := by
    apply trivial_kernel (weyl_skew_left h.metric)
      (weyl_exchange h.metric) (trace_weyl (by decide) h.metric) hw
    intro k i j
    simpa [coeff_pd he] using (annihilate he i j k).symm
  rw [← Mat.mv_inv_mv h.metric.det (gradCov f x), ← gradVec, hv, Mat.mv_zero]

/-! ## Local propagation -/

/-- If a solution of a total differential system hits an equilibrium,
it stays there locally. -/
lemma equilibrium {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X 4 → E} (r : Fin 4 → X 4 × E → E)
    (hc : ∀ i, CAt 1 (r i) (x, u x))
    (he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y ∧ ∀ i, pd i u y = r i (y, u y))
    (hz : ∀ᶠ y in 𝓝 x, ∀ i, r i (y, u x) = 0) :
    u =ᶠ[𝓝 x] fun _ => u x := by
  rw [← nhdsWithin_univ]
  refine RoundAt.determined (Set.mem_univ _) (roundAt_of_mem univ_mem) rfl hc ?_ ?_
  · exact he.filter_mono nhdsWithin_le_nhds
  · rw [nhdsWithin_univ]
    filter_upwards [hz] with y hy
    exact ⟨differentiableAt_const _, fun i => by rw [pd_const, hy]⟩

lemma const_local (he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ ∀ i, pd i f y = 0) :
    f =ᶠ[𝓝 x] fun _ => f x :=
  equilibrium (fun _ _ => 0) (fun _ => CAt.const _) he (.of_forall fun _ _ => rfl)

/-- Seed where the Weyl contraction is nonzero; then propagate by closure. -/
public lemma propagate {c : ℝ} (he : ∀ᶠ y in 𝓝 x, Equation Λ g f b y)
    (h : (kretsch g x ≠ 8 * Λ ^ 2 / 3 ∧ f x = c) ∨
      (∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] fun _ => c)) :
    f =ᶠ[𝓝 x] fun _ => c := by
  have e := he.self_of_nhds
  rcases h with ⟨hk, rfl⟩ | h
  · apply const_local
    have k := kretsch_reg (k := 0) e.metric.reg e.metric.det
    filter_upwards [he.eventually_nhds, k.continuousAt.eventually_ne hk] with y hy hk
    exact ⟨hy.self_of_nhds.reg.diff (by decide), fun i => congrFun (grad_zero hy hk) i⟩
  let u y := (b y, gradCov f y)
  have h0 : u x = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq
      (e.coeff_reg.prodMk e.grad_reg).continuousAt tendsto_const_nhds
    refine (h.and_eventually he).mono fun y hy => Prod.ext ?_ ?_
    · have t := congrArg (g y).trace hy.2.eqn
      rw [hess_congr .rfl hy.1, hess_const, Mat.trace_smul, hy.2.metric.isMetric.trace_self] at t
      simpa using t.symm
    · funext i
      exact (pd_congr i hy.1).trans (pd_const ..)
  have hu : u =ᶠ[𝓝 x] fun _ => u x := by
    refine equilibrium (rhs Λ g) e.rhs_reg ?_ ?_
    · filter_upwards [he.eventually_nhds] with y hy
      have q := hy.self_of_nhds
      refine ⟨q.coeff_reg.diff1.prodMk q.grad_reg.diff1, fun i => ?_⟩
      rw [pd_prod _ q.coeff_reg.diff1 q.grad_reg.diff1]
      refine Prod.ext ?_ (q.system i)
      change pd i b y = -Λ / 3 * gradCov f y i
      linarith only [coeff_pd hy i]
    · rw [h0]
      exact .of_forall fun y i => by simp [rhs]; rfl
  have hx : f =ᶠ[𝓝 x] fun _ => f x := by
    apply const_local
    filter_upwards [he, hu] with y e hy
    exact ⟨e.reg.diff (by decide), fun i => congrFun (congrArg Prod.snd (hy.trans h0)) i⟩
  obtain ⟨_, he', hy⟩ := (h.and_eventually hx).exists
  exact (hy.symm.trans he'.eq_of_nhds) ▸ hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity
