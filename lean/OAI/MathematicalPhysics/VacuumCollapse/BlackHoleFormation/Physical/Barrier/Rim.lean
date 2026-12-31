module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Tools
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Viscosity transfer and viability in a face chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances
open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

open SmoothBranching

/-!
## Viscosity screen condition
-/

section

/-- A support-type curvature condition for an interior point of a closed
future. The Hessian of any test minimal there must have a nonnegative
direction on every screen transverse to the gradient. -/
@[expose] public def Screen (g : V 4 → Mat 4 4) (R : Set (V 4)) (x : V 4) : Prop :=
  ∀ u : V 4 → ℝ, ContDiffAt ℝ 2 u x → (∀ᶠ y in 𝓝 x, y ∈ R → u x ≤ u y) →
  ∀ d : V 4 →L[ℝ] ℝ, d (Coord.gradUp g u x) ≠ 0 →
    ∃ v : V 4, ‖v‖ = 1 ∧ d v = 0 ∧ fderiv ℝ u x v = 0 ∧
      0 ≤ bil (Coord.hessian g u x) v v

end

/-!
## One-sided local divisibility estimate on a regular face
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω F : E → ℝ} {x v : E}

private def Rising (v : E) (F : E → ℝ) (y : E) : Prop :=
  DifferentiableAt ℝ F y ∧ 0 < fderiv ℝ F y v

private lemma rising (h : ContDiffAt ℝ 1 F x) (hd : 0 < fderiv ℝ F x v) :
    ∀ᶠ y in 𝓝 x, Rising v F y := by
  have hd' := ((h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).eventually
    (lt_mem_nhds hd)
  filter_upwards [h.eventually (by decide), hd'] with y hy hd
  exact ⟨hy.differentiableAt one_ne_zero, hd⟩

private lemma segment_inc {a : ℝ} (h : ∀ t ∈ Icc a 0, Rising v F (x + t • v)) :
    ContinuousOn (fun t => F (x + t • v)) (Icc a 0) ∧
      StrictMonoOn (fun t => F (x + t • v)) (Icc a 0) := by
  have d (t) (ht : t ∈ Icc a 0) : HasDerivAt (fun s => F (x + s • v))
      (fderiv ℝ F (x + t • v) v) t := by
    have hv := ((hasDerivAt_id' t).smul_const v).const_add x
    rw [one_smul] at hv
    exact (h t ht).1.hasFDerivAt.comp_hasDerivAt _ hv
  have hc := fun t ht => (d t ht).continuousAt.continuousWithinAt (s := Icc a 0)
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc ..) hc fun t ht => ?_⟩
  have ht' := interior_subset ht
  rw [(d t ht').deriv]
  exact (h t ht').2

private lemma compare (z : Ω x = 0) (hΩ : ∀ᶠ y in 𝓝 x, Rising v Ω y)
    (hF : ∀ᶠ y in 𝓝 x, Rising v F y) (h : ∀ᶠ y in 𝓝 x, Ω y = 0 → F y = 0) :
    ∀ᶠ y in 𝓝 x, 0 ≤ Ω y → 0 ≤ F y := by
  have hc : Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (𝓝 (x, 0)) (𝓝 x) := by
    simpa using! (continuousAt_fst.add (continuousAt_snd.smul
      (continuousAt_const (y := v)))).tendsto (x := (x, (0 : ℝ)))
  obtain ⟨s, hs, u, hu, hu'⟩ := mem_nhds_prod_iff.mp (hc.eventually (hΩ.and (hF.and h)))
  obtain ⟨a, b, -, hab, hu⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  obtain ⟨ha, hb⟩ := Icc_mem_nhds_iff.mp hab
  have hu'' (y) (hy : y ∈ s) (t) (ht : t ∈ Icc a 0) :
      Rising v Ω (y + t • v) ∧ Rising v F (y + t • v) ∧
        (Ω (y + t • v) = 0 → F (y + t • v) = 0) :=
    @hu' (y, t) ⟨hy, hu ⟨ht.1, ht.2.trans hb.le⟩⟩
  have la := left_mem_Icc.mpr ha.le
  have ra := right_mem_Icc.mpr ha.le
  have atx := hu'' x (mem_of_mem_nhds hs)
  have neg := (segment_inc (fun t ht => (atx t ht).1)).2 la ra ha
  simp only [zero_smul, add_zero, z] at neg
  have cn : ContinuousAt (fun y => Ω (y + a • v)) x :=
    (atx a la).1.1.continuousAt.comp (f := fun y => y + a • v)
      (continuousAt_id.add continuousAt_const)
  filter_upwards [hs, cn.eventually (gt_mem_nhds neg)] with y hy hneg hyΩ
  have aty := hu'' y hy
  obtain ⟨t, ht, htΩ⟩ := intermediate_value_Icc ha.le
    (segment_inc (fun t ht => (aty t ht).1)).1 ⟨le_of_lt hneg, by simpa using hyΩ⟩
  have hle := (segment_inc (fun r hr => (aty r hr).2.1)).2.monotoneOn ht ra ht.2
  simpa [(aty t ht).2.2 htΩ] using hle

/-- A C¹ function vanishing on a regular face is locally dominated by its
defining function. One-sided estimate. -/
lemma dominance (z : Ω x = 0) (hΩ : ContDiffAt ℝ 1 Ω x)
    (hd : fderiv ℝ Ω x ≠ 0) (hF : ContDiffAt ℝ 1 F x)
    (h : ∀ᶠ y in 𝓝 x, Ω y = 0 → F y = 0) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 ≤ Ω y → |F y| ≤ C * Ω y := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ Ω x v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ Ω x w ≠ 0 :=
      not_forall.mp (fun h => hd (ContinuousLinearMap.ext h))
    exact ⟨(fderiv ℝ Ω x w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  obtain ⟨C, hC⟩ := exists_gt |fderiv ℝ F x v|
  have aux (r : ℝ) (hr : 0 < C + r * fderiv ℝ F x v) :
      ∀ᶠ y in 𝓝 x, 0 ≤ Ω y → 0 ≤ C * Ω y + r * F y := by
    refine compare (v := v) z (rising hΩ (by rw [hv]; exact one_pos))
      (rising ((contDiffAt_const.mul hΩ).add (contDiffAt_const.mul hF)) ?_) ?_
    · have dh := (((hΩ.differentiableAt one_ne_zero).hasFDerivAt.const_mul C).fun_add
        ((hF.differentiableAt one_ne_zero).hasFDerivAt.const_mul r)).fderiv
      rw [dh]
      simpa [hv] using hr
    · exact h.mono fun y hy hz => by simp [hz, hy hz]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hC
  use C
  filter_upwards [aux 1 (by linarith), aux (-1) (by linarith)] with y hp hn hy
  exact abs_le.mpr ⟨by linarith only [hp hy], by linarith only [hn hy]⟩

end

/-!
## Penalizing a strict boundary minimum
-/

section

variable {R : Set (V 4)} {Ω f : V 4 → ℝ} {x : V 4}

/-- Perturb by a squared relative discrepancy. -/
def tilt (f Ω : V 4 → ℝ) (a : ℝ) : V 4 → ℝ :=
  f + (a ^ 2)⁻¹ • penalty Ω a

/-- Coefficient added in front of dΩ. -/
def tiltCoeff (a s : ℝ) : ℝ :=
  (a ^ 2)⁻¹ * (2 * (s - a))

/-- Minimizers of tilted tests in the positive region, with asymptotic control
of the differential. -/
theorem touch (hR : IsClosed R) (hx : x ∈ closure {y | y ∈ R ∧ 0 < Ω y})
    (hz : Ω x = 0) (hΩ : ContDiffAt ℝ 2 Ω x) (hf : ContDiffAt ℝ 2 f x)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ R → Ω y = 0 → f y ≤ f x → y = x) :
    ∃ (l : Ultrafilter (V 4)) (q : V 4 → V 4) (a : V 4 → ℝ),
      Tendsto q l (𝓝 x) ∧
      Tendsto (fun i => Ω (q i) * tiltCoeff (a i) (Ω (q i))) l (𝓝 0) ∧
      ∀ᶠ i in l, q i ∈ R ∧ 0 < Ω (q i) ∧
        ∀ᶠ y in 𝓝 (q i), y ∈ R → tilt f Ω (a i) (q i) ≤ tilt f Ω (a i) y := by
  obtain ⟨l, hl, hlx⟩ := mem_closure_iff_ultrafilter.mp hx
  have osc := hf.continuousAt.eventually (Ioo_mem_nhds
    (sub_lt_self (f x) zero_lt_one) (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨K, hc, hxK, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr ((hmin.and osc).and
      ((hΩ.eventually (by decide)).and (hf.eventually (by decide)))))
  have hon := sub.trans interior_subset
  have hi : ∀ᶠ i in l, i ∈ K ∩ R ∧ 0 < Ω i := by
    filter_upwards [hl, hlx (mem_interior_iff_mem_nhds.mp hxK)] with i hi iK
    exact ⟨⟨iK, hi.1⟩, hi.2⟩
  obtain ⟨_, hne, -⟩ := hi.exists
  have hK := hc.inter_right hR
  have cont (i) : ContinuousOn (tilt f Ω (Ω i)) (K ∩ R) := by
    intro y hy
    obtain ⟨hyΩ, hyf⟩ := (hon hy.1).2
    exact (cd_combo hyf (cd_penalty hyΩ _) _).continuousAt.continuousWithinAt
  choose q qK qm using fun i => hK.exists_isMinOn ⟨_, hne⟩ (cont i)
  obtain ⟨z, ⟨zK, zR⟩, hzq⟩ := compact_limit (l := l) hK (Eventually.of_forall qK)
  let r i := Ω (q i) / Ω i
  have est : ∀ᶠ i in l, f (q i) + (r i - 1) ^ 2 ≤ f i := by
    filter_upwards [hi] with i hi
    have h := qm i hi.1
    have eq : (r i - 1) ^ 2 = ((Ω i) ^ 2)⁻¹ * (Ω (q i) - Ω i) ^ 2 := by
      rw [show r i - 1 = (Ω (q i) - Ω i) / Ω i by rw [sub_div, div_self hi.2.ne'],
        div_pow, div_eq_inv_mul]
    simpa [tilt, penalty, ← eq] using h
  have bdd : ∀ᶠ i in l, r i ∈ Icc (-3) 3 := by
    filter_upwards [hi, est] with i hi he
    have b := (hon hi.1.1).1.2.2
    have c := (hon (qK i).1).1.2.1
    constructor
    · linarith only [b, c, he, sq_nonneg (r i)]
    · linarith only [b, c, he, sq_nonneg (r i - 2)]
  obtain ⟨ρ, -, hr⟩ := compact_limit isCompact_Icc bdd
  have lim := le_of_tendsto_of_tendsto
    (((hon zK).2.2.continuousAt.tendsto.comp hzq).add ((hr.sub_const 1).pow 2))
    (hf.continuousAt.tendsto.mono_left hlx) est
  have zΩ : Ω z = 0 := by
    have e := tendsto_nhds_unique_of_eventuallyEq
      ((hon zK).2.1.continuousAt.tendsto.comp hzq)
      (hr.mul (hΩ.continuousAt.tendsto.mono_left hlx))
      (hi.mono fun i hi => (div_mul_cancel₀ _ hi.2.ne').symm)
    rwa [hz, mul_zero] at e
  have zx := (hon zK).1.1 zR zΩ ((le_add_of_nonneg_right (sq_nonneg _)).trans lim)
  subst z
  have hr₁ : ρ = 1 := by nlinarith only [lim]
  subst ρ
  refine ⟨l, q, Ω, hzq, ?_, ?_⟩
  · have ht := hr.mul ((hr.sub_const 1).const_mul 2)
    rw [sub_self, mul_zero, mul_zero] at ht
    refine ht.congr' (hi.mono fun i hi => ?_)
    dsimp [tiltCoeff, r]
    field_simp [hi.2.ne']
  · filter_upwards [hi, hr.eventually (lt_mem_nhds zero_lt_one),
      hzq.eventually (isOpen_interior.eventually_mem hxK)] with i hi hpos hm
    refine ⟨(qK i).2, (div_pos_iff_of_pos_right hi.2).mp hpos, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hm] with y yK yR
    exact qm i ⟨yK, yR⟩

end

/-!
## Boundary condition by touching the reachable set

Transfer the screen condition through conformal rescaling. Near a regular
null face the rescaled gradient of Ω is null up to squared norm O(Ω).
At minimizers of a singularly penalized test we choose the screen dΩ = 0;
there the large Hessian contribution proportional to dΩ ⊗ dΩ drops out.
-/

section

open SmoothBranching.Coord

/-- Good chart conditions near the rim of a future set. -/
public structure Rim (g h : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (R : Set (V 4)) (x : V 4) :
    Prop where
  cd : ContDiffAt ℝ 2 Ω x
  metric : IsMetricAt 1 h x
  lorentz : Lorentz (h x)
  conformal : 0 < Ω x → IsMetricAt 1 g x ∧ h x = Ω x ^ 2 • g x
  null : Ω x = 0 → bil (h x) (gradUp h Ω x) (gradUp h Ω x) = 0 ∧ gradUp h Ω x ≠ 0
  approx : x ∈ R → x ∈ closure {y | y ∈ R ∧ 0 < Ω y}
  screen : x ∈ R → 0 < Ω x → Screen g R x

variable {g h : V 4 → Mat 4 4} {Ω f : V 4 → ℝ} {R : Set (V 4)} {x : V 4}

namespace Rim
open SmoothBranching.Extensions

public lemma cd_grad (H : Rim g h Ω R x) : ContDiffAt ℝ 1 (gradUp h Ω) x :=
  H.metric.inv_contDiffAt.matrix_mulVec
    (row.contDiff.comp_contDiffAt x (H.cd.fderiv_right le_rfl))

private lemma bound (H : ∀ᶠ y in 𝓝 x, Rim g h Ω R y) (z : Ω x = 0) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 ≤ Ω y → |fderiv ℝ Ω y (gradUp h Ω y)| ≤ C * Ω y := by
  have hx := H.self_of_nhds
  refine dominance z (hx.cd.of_le (by decide)) (fun e => (hx.null z).2 ?_)
    ((hx.cd.fderiv_right le_rfl).clm_apply hx.cd_grad) ?_
  · rw [grad_eq, e, map_zero, Matrix.mulVec_zero]
  · filter_upwards [H] with y hy zy
    rw [← row_dot, ← hy.lorentz.bil_raise_left]
    exact (hy.null zy).1

private lemma pos (H : Rim g h Ω R x) (z : Ω x = 0)
    (hp : 0 < fderiv ℝ f x (gradUp h Ω x))
    {v : V 4} (hv : v ≠ 0) (e : fderiv ℝ Ω x v = 0) (e' : fderiv ℝ f x v = 0) :
    0 < bil (h x) v v := by
  refine dual_pos H.lorentz (p := row (fderiv ℝ Ω x)) (q := -row (fderiv ℝ f x))
    ?_ ?_ ((row_dot _ _).trans e) ?_ hv
  · rw [← H.lorentz.bil_raise]; exact (H.null z).1
  · rw [bil_neg_left, ← H.lorentz.bil_raise, H.lorentz.bil_raise_left, row_dot]
    exact neg_neg_of_pos hp
  · rw [neg_dotProduct, row_dot, e', neg_zero]

variable [ConformalAPI]

private lemma conformal_screen (H : ∀ᶠ y in 𝓝 x, Rim g h Ω R y)
    (hx : x ∈ R) (hz : 0 < Ω x)
    {u : V 4 → ℝ} (hu : ContDiffAt ℝ 2 u x) (hm : ∀ᶠ y in 𝓝 x, y ∈ R → u x ≤ u y)
    (hp : 0 < fderiv ℝ u x (gradUp h Ω x)) :
    ∃ v : V 4, ‖v‖ = 1 ∧ fderiv ℝ Ω x v = 0 ∧ fderiv ℝ u x v = 0 ∧
      bil (h x) v v * fderiv ℝ u x (gradUp h Ω x) ≤ Ω x * bil (hessian h u x) v v := by
  have hh := H.self_of_nhds
  obtain ⟨hg, he⟩ := hh.conformal hz
  have hd : fderiv ℝ Ω x (gradUp g u x) ≠ 0 := by
    rw [← row_dot, ← hh.lorentz.bil_raise_left, ← grad_eq, hh.lorentz.bil_comm, he,
      smul_bil, grad_eq g u, bil_raise_left hg.isSymm hg.det_ne, row_dot]
    exact (mul_pos (pow_pos hz 2) hp).ne'
  obtain ⟨v, hv, ev, ev', hv'⟩ := hh.screen hx hz _ hu hm _ hd
  refine ⟨v, hv, ev, ev', ?_⟩
  have ee : ∀ᶠ y in 𝓝 x, h y = Ω y ^ 2 • g y := by
    filter_upwards [H, hh.cd.continuousAt.eventually (lt_mem_nhds hz)] with y hy py
    exact (hy.conformal py).2
  have eq := congrArg (fderiv ℝ u x) (ConformalAPI.conformal_christApply
    hh.metric hg (hh.cd.of_le (by decide)) hz.ne' ee v v)
  simp only [ev, zero_smul, add_zero, map_smul, map_sub, map_zero, smul_eq_mul] at eq
  rw [bil_hessian hu] at hv' ⊢
  linarith only [eq, mul_nonneg hz.le hv']

private def dir (h : V 4 → Mat 4 4) (Ω f : V 4 → ℝ) (x : V 4) (b : ℝ) :=
  fderiv ℝ f x (gradUp h Ω x) + b * fderiv ℝ Ω x (gradUp h Ω x)

private lemma tilted (H : ∀ᶠ y in 𝓝 x, Rim g h Ω R y) (hf : ContDiffAt ℝ 2 f x)
    (hx : x ∈ R) (hz : 0 < Ω x) {a b : ℝ} (hb : b = tiltCoeff a (Ω x))
    (hm : ∀ᶠ y in 𝓝 x, y ∈ R → tilt f Ω a x ≤ tilt f Ω a y)
    (hp : 0 < dir h Ω f x b) :
    ∃ v ∈ Metric.sphere (0 : V 4) 1, fderiv ℝ Ω x v = 0 ∧ fderiv ℝ f x v = 0 ∧
      bil (h x) v v * dir h Ω f x b ≤
        Ω x * bil (hessian h f x) v v + (Ω x * b) * bil (hessian h Ω x) v v := by
  have hΩ := H.self_of_nhds.cd
  have cd := cd_penalty hΩ a
  have d (v) : fderiv ℝ (tilt f Ω a) x v =
      fderiv ℝ f x v + b * fderiv ℝ Ω x v := by
    rw [tilt, d_combo hf cd, d_penalty hΩ, smul_smul, hb]
    rfl
  rw [dir, ← d] at hp
  obtain ⟨v, hv, ev, ev', hv'⟩ :=
    conformal_screen H hx hz (u := tilt f Ω a) (cd_combo hf cd _) hm hp
  rw [d, ev, mul_zero, add_zero] at ev'
  refine ⟨v, by simpa using hv, ev, ev', ?_⟩
  rw [dir, ← d]
  refine hv'.trans_eq ?_
  rw [tilt, hess_combo hf cd, hess_penalty hΩ, ev, hb, tiltCoeff, mul_add]
  ring

open scoped Matrix.Norms.Elementwise in
private lemma strict (H : ∀ᶠ y in 𝓝 x, Rim g h Ω R y)
    (hR : IsClosed R) (hx : x ∈ R) (hz : Ω x = 0) (hf : ContDiffAt ℝ 2 f x)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ R → Ω y = 0 → f y ≤ f x → y = x) :
    fderiv ℝ f x (gradUp h Ω x) ≤ 0 := by
  by_contra! hp
  have Hx := H.self_of_nhds
  obtain ⟨l, q, a, hq, ht, hmin⟩ := touch hR (Hx.approx hx) hz Hx.cd hf hmin
  let b i := tiltCoeff (a i) (Ω (q i))
  have dirlim : Tendsto (fun i => dir h Ω f (q i) (b i)) l
      (𝓝 (fderiv ℝ f x (gradUp h Ω x))) := by
    have h₁ := ((hf.continuousAt_fderiv (by decide)).clm_apply Hx.cd_grad.continuousAt
      ).tendsto.comp hq
    rw [← add_zero (fderiv ..)]
    apply h₁.add
    obtain ⟨C, hC⟩ := bound H hz
    have h₂ := ht.abs.const_mul C
    rw [abs_zero, mul_zero] at h₂
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₂)
    filter_upwards [hmin, hq.eventually hC] with i hi hC
    rw [Function.comp_apply, abs_mul, abs_mul, abs_of_pos hi.2.1,
      ← mul_assoc, mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_left (hC hi.2.1.le) (abs_nonneg _)
  have hv := (hmin.and ((dirlim.eventually (lt_mem_nhds hp)).and
    (hq.eventually (H.eventually_nhds.and (hf.eventually (by decide)))))).mono fun i hi =>
      tilted hi.2.2.1 hi.2.2.2 hi.1.1 hi.1.2.1 rfl hi.1.2.2 hi.2.1
  obtain ⟨v, hv, V', hV, hV'⟩ := compact_select (isCompact_sphere _ _) hv
  have ne : v ≠ 0 := by
    rintro rfl
    simp at hv
  have annihilate {u : V 4 → ℝ} (hu : ContDiffAt ℝ 2 u x)
      (he : ∀ᶠ i in l, fderiv ℝ u (q i) (V' i) = 0) : fderiv ℝ u x v = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (((continuous_fst.clm_apply continuous_snd).tendsto (fderiv ℝ u x, v)).comp
        (((hu.continuousAt_fderiv (by decide)).tendsto.comp hq).prodMk_nhds hV))
      tendsto_const_nhds he
  have pos := Hx.pos hz hp ne (annihilate Hx.cd (hV'.mono fun _ h => h.1))
    (annihilate hf (hV'.mono fun _ h => h.2.1))
  have hc := (Hx.metric.christ_contDiffAt (s := 0) (by decide)).continuousAt.tendsto.comp hq
  have lim := le_of_tendsto_of_tendsto
    (((Hx.metric.contDiffAt.continuousAt.tendsto.comp hq).bil hV hV).mul dirlim)
    (((Hx.cd.continuousAt.tendsto.comp hq).mul ((tendsto_hess hq hf hc).bil hV hV)).add
      (ht.mul ((tendsto_hess hq Hx.cd hc).bil hV hV)))
    (hV'.mono fun _ h => h.2.2)
  rw [hz, zero_mul, zero_mul, add_zero] at lim
  exact (mul_pos pos hp).not_ge lim

/-- On the reachable rim, any test with a local minimum points nonpositively
along the null generator. -/
public theorem boundary (H : ∀ᶠ y in 𝓝 x, Rim g h Ω R y)
    (hR : IsClosed R) (hx : x ∈ R) (hz : Ω x = 0) (hf : ContDiffAt ℝ 2 f x)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ R → Ω y = 0 → f x ≤ f y) :
    fderiv ℝ f x (gradUp h Ω x) ≤ 0 := by
  have hc : ContDiffAt ℝ 2 (cost x) x := cd_cost.contDiffAt
  have h : ∀ᶠ y in 𝓝 x, y ∈ R → Ω y = 0 → (f + cost x) y ≤ (f + cost x) x → y = x := by
    filter_upwards [hmin] with y hy yR yz hy'
    rw [Pi.add_apply, Pi.add_apply, cost_self] at hy'
    by_contra ne
    exact (add_lt_add_of_le_of_lt (hy yR yz) (cost_pos ne)).not_ge hy'
  have hh := strict H hR hx hz (f := f + cost x) (hf.add hc) h
  rwa [fderiv_add (hf.differentiableAt (by decide)) (hc.differentiableAt (by decide)),
    d_cost_self, add_zero] at hh

end Rim

end

/-!
## Propagation by an elementary viability argument

Backward invariance under a C¹ field with Nagumo-type condition on tests.
Allows curves with velocity any nonnegative multiple (not necessarily
bounded or continuous).
-/

section

variable {n : ℕ} {G : V n → V n} {x₀ : V n}

private lemma weight (hG : ContDiffAt ℝ 1 G x₀) (hne : G x₀ ≠ 0) :
    ∃ p : V n →L[ℝ] ℝ, ∃ s ∈ 𝓝 x₀, ∀ x ∈ s, ∀ y ∈ s,
      fderiv ℝ (cost x) y (G y) ≤ 0 →
      0 ≤ p (G x) * cost y x + fderiv ℝ (cost y) x (G x) := by
  obtain ⟨K, s, hs, hlip⟩ := hG.exists_lipschitzOnWith
  let C := ‖@dot n‖ * (K : ℝ)
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg (@dot n)) K.coe_nonneg
  let p := ((2 * C + 1) / dot (G x₀) (G x₀)) • dot (G x₀)
  have h : 2 * C < p (G x₀) := by
    rw [smul_apply, smul_eq_mul, div_mul_cancel₀ _ (dot_pos hne).ne']
    exact lt_add_of_pos_right _ one_pos
  refine ⟨p, s ∩ {x | 2 * C ≤ p (G x)}, inter_mem hs
    ((p.continuous.continuousAt.comp hG.continuousAt).eventually (le_mem_nhds h)),
    fun x hx y hy hh => ?_⟩
  have hb : -(dot (x - y) (G x - G y)) ≤ C * dot (x - y) (x - y) := calc
    _ ≤ ‖dot (x - y) (G x - G y)‖ := neg_le_abs _
    _ ≤ ‖@dot n‖ * ‖x - y‖ * (K * ‖x - y‖) := (dot.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_left (hlip.norm_sub_le hx.1 hy.1)
        (mul_nonneg (norm_nonneg (@dot n)) (norm_nonneg _)))
    _ = C * ‖x - y‖ ^ 2 := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le _) hC
  have hp : 2 * C ≤ p (G x) := hx.2
  rw [map_sub (dot _)] at hb
  rw [d_cost, ← neg_sub x y, map_neg, neg_apply] at hh
  rw [d_cost, cost]
  linarith only [hb, hh, mul_le_mul_of_nonneg_right hp
    ((sq_nonneg _).trans (norm_sq_le (x - y)))]

private lemma perturb {X : Type} [TopologicalSpace X] {D : Set X} {x : X} {f k : X → ℝ}
    (hD : IsCompact D) (hx : x ∈ D) (hf : ContinuousOn f D) (hk : ContinuousOn k D)
    (hu : ∀ y ∈ D, f y ≤ f x → y = x) {P : X → Prop} (hP : ∀ᶠ y in 𝓝[D] x, P y) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y ∈ D, P y ∧ IsMinOn (fun z => f z + δ * k z) D y := by
  let l := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have ht : Tendsto id (l : Filter ℝ) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left ((Ultrafilter.of_le (𝓝[>] (0 : ℝ))).trans nhdsWithin_le_nhds)
  choose y hy ym using fun δ : ℝ => hD.exists_isMinOn ⟨x, hx⟩
    (hf.add ((continuousOn_const (c := δ)).mul hk))
  have mem : D ∈ l.map y := Ultrafilter.mem_map.mpr (Eventually.of_forall hy)
  obtain ⟨z, hz, hz'⟩ := hD.ultrafilter_le_nhds' _ mem
  have ty : Tendsto y l (𝓝[D] z) := le_inf hz' (le_principal_iff.mpr mem)
  have lim := le_of_tendsto_of_tendsto'
    (((hf z hz).tendsto.comp ty).add (ht.mul ((hk z hz).tendsto.comp ty)))
    ((ht.mul_const (k x)).const_add (f x))
    (fun δ => ym δ hx)
  simp only [zero_mul, add_zero] at lim
  rw [hu z hz lim] at ty
  have pos : ∀ᶠ δ in (l : Filter ℝ), 0 < δ := Ultrafilter.of_le (𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
  obtain ⟨δ, hδ, h⟩ := (pos.and (ty.eventually hP)).exists
  exact ⟨δ, hδ, _, hy δ, h, ym δ⟩

variable {a b t : ℝ}

private lemma derivative_nonpos {f : ℝ → ℝ} {d : ℝ} (ht : t ∈ Ioc a b)
    (hd : HasDerivWithinAt f d (Icc a b) t) (hm : IsMinOn f (Icc a b) t) : d ≤ 0 := by
  have h := Icc_mem_nhdsLT_of_mem ht
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t from lt_irrefl t)).mp
    (hd.mono_of_mem_nhdsWithin h))
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm hs))
    (sub_nonpos.mpr (le_of_lt hs'))

/-- If a forward integral curve reaches K at its right endpoint and K has
the local test property there, then the curve hits K earlier as well. -/
public theorem earlier {K : Set (V n)} {c : ℝ → V n} (hab : a < b)
    (hc : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ HasDerivWithinAt c (r • G (c t)) (Icc a b) t)
    (hK : IsCompact K) (hb : c b ∈ K) (hG : ContDiffAt ℝ 1 G (c b)) (hne : G (c b) ≠ 0)
    (htest : ∀ᶠ y in 𝓝 (c b), y ∈ K →
      ∀ f : V n → ℝ, ContDiffAt ℝ 2 f y → IsMinOn f K y → fderiv ℝ f y (G y) ≤ 0) :
    ∃ t ∈ Ico a b, c t ∈ K := by
  by_contra! hfirst
  obtain ⟨p, s, hs, hw⟩ := weight hG hne
  let D := Icc a b ×ˢ K
  let w t := Real.exp (p (c t))
  let f (q : ℝ × V n) := w q.1 * cost q.2 (c q.1)
  have cont : ContinuousOn c (Icc a b) := by
    intro t ht
    obtain ⟨_, -, hd⟩ := hc t ht
    exact hd.continuousWithinAt
  have cont' : ContinuousOn (fun q => c q.1) D := cont.comp continuousOn_fst fun _ h => h.1
  have cf : ContinuousOn f D := by
    have h := cont'.sub continuousOn_snd
    exact (p.continuous.comp_continuousOn cont').rexp.mul (continuousOn_const.mul
      ((dot.continuous.comp_continuousOn h).clm_apply h))
  have uniq : ∀ q ∈ D, f q ≤ f (b, c b) → q = (b, c b) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩ h
    dsimp [f] at h
    rw [cost_self, mul_zero] at h
    have eq : c t = y := by
      by_contra ne
      exact (mul_pos (Real.exp_pos _) (cost_pos ne)).not_ge h
    subst y
    obtain rfl : t = b := ht.2.eq_or_lt.resolve_right fun hn => hfirst t ⟨ht.1, hn⟩ hy
    rfl
  have endp : (b, c b) ∈ D := ⟨right_mem_Icc.mpr hab.le, hb⟩
  have ev₁ := continuousOn_fst _ endp
  have ev₂ := continuousOn_snd _ endp
  obtain ⟨δ, hδ, ⟨t, y⟩, ⟨ht, hy⟩, ⟨ht', hct, hy', test⟩, hm⟩ :=
    perturb (isCompact_Icc.prod hK) endp cf continuousOn_fst uniq
      ((ev₁.eventually (lt_mem_nhds hab)).and
        (((cont' _ endp).eventually hs).and (ev₂.eventually ((eventually_mem_set.mpr hs).and htest))))
  have min (t') (ht' : t' ∈ Icc a b) (y') (hy' : y' ∈ K) :
      w t * cost y (c t) + δ * t ≤ w t' * cost y' (c t') + δ * t' :=
    @hm (t', y') ⟨ht', hy'⟩
  have wp : 0 < w t := Real.exp_pos _
  have my : IsMinOn (cost (c t)) K y := by
    intro z hz
    change cost (c t) y ≤ cost (c t) z
    rw [cost_comm _ y, cost_comm _ z]
    exact le_of_mul_le_mul_left (le_of_add_le_add_right (min t ht z hz)) wp
  have pos := hw _ hct _ hy' (test hy _ cd_cost.contDiffAt my)
  obtain ⟨r, hr, hd⟩ := hc t ht
  have dw := (p.hasFDerivAt.comp_hasDerivWithinAt _ hd).exp
  have dc := ((cd_cost (x := y)).contDiffAt.differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivWithinAt _ hd
  have neg := derivative_nonpos ⟨ht', ht.2⟩
    ((dw.mul dc).add ((hasDerivWithinAt_id _ _).const_mul δ))
    (fun z hz => min z hz y hy)
  simp only [Function.comp_apply, map_smul, smul_eq_mul] at neg
  dsimp [w] at wp
  linarith only [mul_nonneg wp.le (mul_nonneg hr pos), neg, hδ]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
