module

public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Continuing stress in complex energy

Analytic machinery for the E packet lemma (SB Ab1.3).

* Dual synthesis lemma (`dual_approx`, `annulus_approx`)
* Stress kernel `wave` and middle subtraction (`Bounds.focus`)
* Energy estimates at the double, using an explicit `primitive`
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet

set_option autoImplicit false
noncomputable section

open scoped RealArith

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open scoped FastInstances

section Lift

variable {X : Type} [TopologicalSpace X] {U : Set ℂ} {f : ℂ → X → ℂ}

structure Holo (U : Set ℂ) (f : ℂ → X → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (U ×ˢ univ)
  diff : ∀ x, DifferentiableOn ℂ (f · x) U

def bundle (f : ℂ → X → ℂ) (z : ℂ) : C(X, ℂ) :=
  ContinuousMap.mkD (f z) 0

lemma Holo.bval (hf : Holo U f) {z} (hz : z ∈ U) (x) :
    bundle f z x = f z x :=
  ContinuousMap.mkD_apply_of_continuous <| hf.cont.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, trivial⟩)

/-- Holomorphy with values in continuous functions, by the Cauchy formula on evaluations. -/
lemma Holo.lift [CompactSpace X] (hf : Holo U f) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (bundle f) U := by
  have hc := ContinuousMap.continuousOn_of_continuousOn_uncurry (s := U) (bundle f)
    (hf.cont.congr (fun p hp => hf.bval hp.1 p.2))
  intro z hz
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  have ct := hc.mono (sphere_subset_closedBall.trans hs)
  have ha := (hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr.le⟩)
    (ct.circleIntegrable hr.le) hr).analyticAt
  change AnalyticAt ℂ (fun w => (2*Real.pi*Complex.I)⁻¹ •
    ∮ a in C(z, r), (a-w)⁻¹ • bundle f a) z at ha
  refine ha.congr (eventually_of_mem (ball_mem_nhds z hr) ?_)
  intro w hw
  have hi : ContinuousOn (fun a => (a-w)⁻¹ • bundle f a) (sphere z r) := by
    refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).smul ct
    rintro a ha
    apply sub_ne_zero.mpr
    rintro rfl
    exact (mem_ball.mp hw).ne ha
  apply ContinuousMap.ext
  intro x
  let L : C(X, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have hd : DifferentiableOn ℂ (fun a => L (bundle f a)) U :=
    (hf.diff x).congr (fun _ hu => hf.bval hu x)
  apply (show ∀ a b, L a = L b → a x = b x from fun _ _ h => h)
  dsimp only
  rw [map_smul, circleIntegral, ← L.intervalIntegral_comp_comm (hi.circleIntegrable hr.le).out]
  simp only [map_smul]
  exact (hd.mono (closure_ball_subset_closedBall.trans hs)).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

variable {g : ℂ → X → ℂ}

lemma Holo.mul (hf : Holo U f) (hg : Holo U g) :
    Holo U (fun z x => f z x * g z x) :=
  ⟨hf.cont.mul hg.cont, fun x => (hf.diff x).mul (hg.diff x)⟩

lemma Holo.add (hf : Holo U f) (hg : Holo U g) :
    Holo U (fun z x => f z x + g z x) :=
  ⟨hf.cont.add hg.cont, fun x => (hf.diff x).add (hg.diff x)⟩

lemma Holo.prod {Y : Type} [TopologicalSpace Y] (hf : Holo U f)
    {m : Y → X} (hm : Continuous m) :
    Holo U (fun z x => f z (m x)) :=
  ⟨hf.cont.comp ((continuous_fst.prodMk (hm.comp continuous_snd)).continuousOn)
    (fun _ h => ⟨h.1, trivial⟩), fun _ => hf.diff _⟩

lemma Holo.snd {m : X → ℂ} (hm : Continuous m) : Holo U (fun _ x => m x) :=
  ⟨(hm.comp continuous_snd).continuousOn, fun _ => differentiableOn_const _⟩

lemma Holo.const (c : ℂ) : Holo U (fun _ (_ : X) => c) :=
  .snd continuous_const

lemma Holo.fst : Holo U (fun z (_ : X) => z) :=
  ⟨continuous_fst.continuousOn, fun _ => differentiableOn_id⟩

lemma Holo.div (hf : Holo U f) (hg : Holo U g) (hs : ∀ z ∈ U, ∀ x, g z x ≠ 0) :
    Holo U (fun z x => f z x / g z x) :=
  ⟨hf.cont.div hg.cont (fun _ h => hs _ h.1 _),
   fun x => (hf.diff x).div (hg.diff x) (fun _ h => hs _ h _)⟩

lemma Holo.sq (hf : Holo U f) : Holo U (fun z x => f z x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

lemma Holo.exp (hf : Holo U f) : Holo U (fun z x => Complex.exp (f z x)) :=
  ⟨hf.cont.cexp, fun x => (hf.diff x).cexp⟩

lemma Holo.sqrt (hf : Holo U f) (hs : ∀ z ∈ U, ∀ x, f z x ∈ Complex.slitPlane) :
    Holo U (fun z x => Complex.sqrt (f z x)) :=
  ⟨Complex.continuousOn_sqrt.comp hf.cont (fun _ h => hs _ h.1 _),
   fun x => Complex.differentiableOn_sqrt.comp (hf.diff x) (fun _ h => hs _ h _)⟩

lemma holo_of_bundle [CompactSpace X] {F : ℂ → C(X, ℂ)} (hF : DifferentiableOn ℂ F U)
    (h : ∀ z ∈ U, ∀ x, f z x = F z x) :
    Holo U f where
  cont := ((hF.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).eval continuousOn_snd)
    |>.congr (fun _ hz => h _ hz.1 _)
  diff x := ((ContinuousMap.evalCLM ℂ (M := ℂ) x).differentiable.comp_differentiableOn hF).congr
    (fun _ hz => h _ hz x)

lemma Holo.integral {a b c : ℝ} {m : ℂ → ℝ → ℂ}
    (hm : Holo U (fun z (x : Icc a b) => m z x))
    (hU : IsOpen U) (hc : c ∈ Icc a b) :
    Holo U (fun z (x : Icc a b) => ∫ y in c..x, m z y) := by
  have hab := hc.1.trans hc.2
  let P := projIcc a b hab
  have hi (v : C(Icc a b, ℂ)) u w : IntervalIntegrable (fun y => v (P y)) volume u w :=
    (v.continuous.comp continuous_projIcc).intervalIntegrable _ _
  let L : C(Icc a b, ℂ) →ₗ[ℂ] C(Icc a b, ℂ) := {
    toFun := fun v => ⟨fun x => ∫ y in c..x, v (P y),
      (intervalIntegral.continuous_primitive (hi v) c).comp continuous_subtype_val⟩
    map_add' := fun v w => ContinuousMap.ext (fun _ =>
      intervalIntegral.integral_add (hi v ..) (hi w ..))
    map_smul' := fun z v => ContinuousMap.ext (fun _ =>
      intervalIntegral.integral_const_mul z (fun y => v (P y))) }
  have hb v : ‖L v‖ ≤ (b-a) * ‖v‖ := by
    rw [mul_comm]
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hab))).mpr ?_
    intro x
    have ht : |x.val - c| ≤ b - a := by
      rw [abs_le]; constructor <;> rarith [hc.1, hc.2, x.property.1, x.property.2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (norm_nonneg v))
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => v.norm_coe_le_norm (P y))
  apply holo_of_bundle ((L.mkContinuous _ hb).differentiable.comp_differentiableOn
    (hm.lift hU).differentiableOn)
  intro z hz x
  change _ = ∫ y in c..x, bundle (fun z (t : Icc a b) => m z t) z (P y)
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [hm.bval hz]
  dsimp only [P]
  rw [projIcc_of_mem hab (uIcc_subset_Icc hc x.property hy)]

end Lift

section Dual

def half : Set ℂ := {z | 0 < z.re}

lemma open_half : IsOpen half :=
  isOpen_lt continuous_const Complex.continuous_re

def Test (B : Set ℝ) (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ x ∉ B, g x = 0

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {F : ℂ → Y} {u v : ℝ}

lemma cont_real (hF : AnalyticOnNhd ℂ F half) (hu : 0 < u) :
    ContinuousOn (fun x : ℝ => F x) (Icc u v) :=
  hF.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun _ h => hu.trans_le h.1)

private def span (B : Set ℝ) (F : ℂ → Y)
    (hi : ∀ g, Test B g → IntegrableOn (fun x => g x • F x) B) :
    Submodule ℂ Y where
  carrier := {y | ∃ g, Test B g ∧ ∫ x in B, g x • F x = y}
  zero_mem' := ⟨fun _ => 0, ⟨contDiff_const, fun _ _ => rfl⟩, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x + g x, ⟨hf.1.add hg.1,
      fun x h => by simp only [hf.2 x h, hg.2 x h, add_zero]⟩,
      ?_⟩
    simp only [add_smul]
    exact integral_add (hi f hf) (hi g hg)
  smul_mem' := by
    rintro z _ ⟨f, hf, rfl⟩
    refine ⟨fun x => z * f x, ⟨contDiff_const.mul hf.1,
      fun x h => by simp only [hf.2 x h, mul_zero]⟩, ?_⟩
    simp only [mul_smul, integral_smul]

private lemma zero_half {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f half)
    (hu : 0 < u) (hv : u < v)
    (h : ∀ g, Test (Icc u v) g → ∫ x in Icc u v, g x • f x = 0) :
    EqOn f 0 half := by
  have ch := (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
  apply hf.eqOn_zero_of_preconnected_of_frequently_eq_zero ch (show (u:ℂ) ∈ half from hu)
  have ht : Tendsto Complex.ofReal (𝓝[>] u) (𝓝[≠] (u:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      Complex.continuous_ofReal.continuousWithinAt
      (eventually_mem_nhdsWithin.mono (fun _ h' => Complex.ofReal_injective.ne (mem_Ioi.mp h').ne'))
  suffices hh : EqOn (fun x : ℝ => f x) 0 (Ioo u v) from
    ht.frequently (eventually_of_mem (Ioo_mem_nhdsGT hv) (fun _ hx => hh hx)).frequently
  have hc := (cont_real hf hu (v := v)).mono Ioo_subset_Icc_self
  apply Measure.eqOn_Ioo_of_ae_eq volume _ hc continuousOn_const
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrableOn measurableSet_Ioo)
  intro g hg _ hs
  have van x (hx : x ∉ Icc u v) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hx (Ioo_subset_Icc_self (hs h')))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc u v)]
  · simp only [← Complex.coe_smul]
    exact h _ ⟨Complex.ofRealCLM.contDiff.comp hg,
      fun x hx => by simp only [van x hx, Complex.ofReal_zero]⟩
  · intro x hx
    rw [van x hx, zero_smul]

/-- Approximation by smooth averages, via duality and analytic continuation. -/
lemma dual_approx [CompleteSpace Y] (hF : AnalyticOnNhd ℂ F half) (hu : 0 < u) (hv : u < v)
    {y : Y} {ε : ℝ}
    (h : ∀ L : Y →L[ℂ] ℂ, (∀ x, ‖L x‖ ≤ ‖x‖) → (∀ z ∈ half, L (F z) = 0) → ‖L y‖ < ε) :
    ∃ g, Test (Icc u v) g ∧ ‖(∫ x in Icc u v, g x • F x) - y‖ < ε := by
  have hi g (hg : Test (Icc u v) g) : IntegrableOn (fun x => g x • F x) (Icc u v) :=
    (hg.1.continuous.continuousOn.smul (cont_real hF hu (v := v))).integrableOn_Icc
      (μ := volume)
  let M := span (Icc u v) F hi
  obtain ⟨ℓ, hℓ, he⟩ := exists_dual_vector'' ℂ (M.mkQL y)
  let L := ℓ.comp M.mkQL
  have hb x : ‖L x‖ ≤ ‖x‖ := by
    have ha := ℓ.le_of_opNorm_le hℓ (M.mkQL x)
    rw [one_mul] at ha
    exact ha.trans (Submodule.Quotient.norm_mk_le M x)
  have hs : AnalyticOnNhd ℂ (fun z => L (F z)) half :=
    fun _ hz => (L.analyticAt _).comp (hF _ hz)
  have hz : EqOn (fun z => L (F z)) 0 half := by
    apply zero_half hs hu hv
    intro g hg
    have hm : M.mkQL (∫ x in Icc u v, g x • F x) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr ⟨g, hg, rfl⟩
    have hc := L.integral_comp_comm (hi g hg)
    simp only [map_smul] at hc
    rw [hc, show L = ℓ.comp M.mkQL from rfl, ContinuousLinearMap.comp_apply, hm, map_zero]
  have hh : ‖ℓ (M.mkQL y)‖ < ε := h L hb (fun _ hw => hz hw)
  rw [he, RCLike.norm_ofReal, abs_norm] at hh
  obtain ⟨a, ha, hb⟩ := Submodule.Quotient.norm_mk_lt (M.mkQL y) (sub_pos.mpr hh)
  rw [add_sub_cancel] at hb
  have hm : y - a ∈ M := (Submodule.Quotient.mk_eq_zero M).mp (by
    change M.mkQL _ = _
    rw [map_sub, show M.mkQL a = _ from ha, sub_self])
  obtain ⟨g, hg, hg'⟩ := hm
  exact ⟨g, hg, by rw [hg', sub_sub_cancel_left, norm_neg]; exact hb⟩

private lemma annulus {g : ℂ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : DifferentiableOn ℂ g (closedBall 0 2))
    (hi : ∀ z, ‖z‖ = 1/2 → ‖g z‖ ≤ A)
    (ho : ∀ z, ‖z‖ = 2 → ‖g z‖ ≤ B) :
    ‖g 1‖ ^ 2 ≤ A * B := by
  let K := (fun z : ℂ => ‖z‖) ⁻¹' Icc (1/2) 2
  have hc : IsClosed K := isClosed_Icc.preimage continuous_norm
  have hs : K ⊆ closedBall 0 2 := fun z hz => mem_closedBall_zero_iff.mpr hz.2
  have hb := isBounded_closedBall.subset hs
  have hp z (hz : z ∈ K) : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  have hd : DifferentiableOn ℂ (fun z => g z * g z⁻¹) (closure K) := by
    rw [hc.closure_eq]
    refine (hg.mono hs).mul (hg.comp (differentiableOn_id.inv
      (fun z hz => norm_pos_iff.mp (hp z hz))) ?_)
    intro z hz
    rw [mem_closedBall_zero_iff, norm_inv, inv_eq_one_div, div_le_iff₀ (hp z hz)]
    rarith [hz.1]
  have hm : (1:ℂ) ∈ closure K := subset_closure (by norm_num [K])
  suffices h : ‖g 1 * g 1⁻¹‖ ≤ A * B by rwa [inv_one, norm_mul, ← sq] at h
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hb hd.diffContOnCl _ hm
  intro z hz
  rw [norm_mul]
  have hz' := continuous_norm.frontier_preimage_subset _ hz
  rw [frontier_Icc (by norm_num)] at hz'
  change ‖z‖ = 1/2 ∨ ‖z‖ = 2 at hz'
  rcases hz' with h | h
  · exact mul_le_mul (hi _ h) (ho _ (by rw [norm_inv, h]; norm_num)) (norm_nonneg _) hA
  · rw [mul_comm A]
    exact mul_le_mul (ho _ h) (hi _ (by rw [norm_inv, h]; norm_num)) (norm_nonneg _) hB

lemma annulus_approx [CompleteSpace Y] (hF : AnalyticOnNhd ℂ F half)
    (hu : 0 < u) (hv : u < v) {A B ε : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hle : A * B < ε^2)
    {G : ℂ → Y} (hd : DifferentiableOn ℂ G (closedBall 0 2))
    (hi : ∀ z, ‖z‖ = 1/2 → ∃ w ∈ half, ∃ c : ℂ, ‖G z - c • F w‖ ≤ A)
    (ho : ∀ z, ‖z‖ = 2 → ‖G z‖ ≤ B)
    {w} (hw : w ∈ half) (c : ℂ) :
    ∃ g, Test (Icc u v) g ∧ ‖(∫ x in Icc u v, g x • F x) - (c • F w - G 1)‖ < ε := by
  apply dual_approx hF hu hv
  intro L hb h
  rw [map_sub, map_smul, h w hw, smul_zero, zero_sub, norm_neg]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt ?_ hle
  refine annulus hA hB (L.differentiable.comp_differentiableOn hd) ?_
    (fun z hz => (hb _).trans (ho z hz))
  intro z hz
  obtain ⟨e, he, d, hh⟩ := hi z hz
  have hl := (hb _).trans hh
  rw [map_sub, map_smul, h e he, smul_zero, sub_zero] at hl
  exact hl

end Dual

/-! ## The stress kernel -/

structure Medium where
  L : ℝ
  t : ℝ → ℝ
  p : ℝ
  k : ℝ
  b : ℝ

def disc (E : ℂ) (t : ℝ) : ℂ := Complex.sqrt (E^2 + (t:ℂ)^2)
def plus (E : ℂ) (t : ℝ) : ℂ := E + disc E t

def rate (k : ℝ) (E : ℂ) (t : ℝ) : ℂ :=
  2 / (disc E t * plus E t) + (k:ℂ) * Complex.I / disc E t

def vec (E : ℂ) (t : ℝ) : Fin 3 → ℂ :=
  ![(-2)*E^2, (-2)*E / plus E t, 2*E]

namespace Medium
variable (m : Medium)

abbrev X := (Icc 0 m.L) × Fin 3 × Fin 3

structure Regular : Prop where
  mid : m.b ∈ Ioo 0 m.L
  pos : 0 < m.p
  cont : ContinuousOn m.t (Icc 0 m.L)

def weight (x : ℝ) : ℝ := (m.L-x)^m.p

def flow (c : ℝ) (E : ℂ) (x : ℝ) : ℂ :=
  ∫ y in c..x, rate m.k E (m.t y)

/-- Weighted stress wave at a single energy. -/
def wave (c : ℝ) (E : ℂ) (x : ℝ) (i j : Fin 3) : ℂ :=
  (m.weight x * Complex.exp (m.flow c E x)) *
  (E / disc E (m.t x)) * vec E (m.t x) i * vec E (m.t x) j

end Medium

lemma disc_sq (E : ℂ) (t : ℝ) : disc E t ^ 2 = E^2 + (t:ℂ)^2 := by
  unfold disc
  generalize E^2 + (t:ℂ)^2 = z
  by_cases hz : z = 0
  · simp [hz]
  rw [sqrt_eq_exp hz, pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hz]

lemma disc_re (E : ℂ) (t : ℝ) : 0 ≤ (disc E t).re := by
  rw [disc, Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity

structure Clean (E : ℂ) (t : ℝ) : Prop where
  slit : E^2 + (t:ℂ)^2 ∈ Complex.slitPlane
  plus_ne : plus E t ≠ 0

section
variable {t : ℝ} {E : ℂ}

lemma base_im (E : ℂ) (t : ℝ) :
    (E^2 + (t:ℂ)^2).im = 2 * E.re * E.im := by
  simp [pow_two]; rarith

lemma base_re (E : ℂ) (t : ℝ) :
    (E^2 + (t:ℂ)^2).re = E.re^2 - E.im^2 + t^2 := by simp [pow_two]

lemma clean_half (h : E ∈ half) (t) : Clean E t := by
  change 0 < E.re at h
  constructor
  · by_cases hi : E.im = 0
    · left
      rw [base_re, hi]
      rarith [h*h, sq_nonneg t]
    · right
      rw [base_im]
      exact mul_ne_zero (mul_ne_zero (by norm_num) h.ne') hi
  · have hh : 0 < (plus E t).re := add_pos_of_pos_of_nonneg h (disc_re E t)
    intro he
    rw [he] at hh
    exact lt_irrefl _ hh

lemma Clean.re_pos (h : Clean E t) : 0 < (disc E t).re := by
  refine (disc_re E t).lt_of_ne ?_
  intro he
  have hs := h.slit
  rw [← disc_sq, pow_two] at hs
  rcases hs with h | h
  · rw [Complex.mul_re, ← he] at h
    rarith [h, sq_nonneg (disc E t).im]
  · exact h (by simp [← he])

lemma Clean.disc_ne (h : Clean E t) : disc E t ≠ 0 := by
  have hh := h.re_pos
  intro he
  rw [he] at hh
  exact lt_irrefl _ hh

lemma Clean.cont (h : Clean E t) (k) : ContinuousAt (rate k E) t := by
  have hc : ContinuousAt (disc E) t :=
    (Complex.differentiableAt_sqrt h.slit).continuousAt.comp (f := fun y : ℝ => E^2 + (y:ℂ)^2)
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.pow 2))
  exact (continuousAt_const.div (hc.mul (continuousAt_const.add hc))
    (mul_ne_zero h.disc_ne h.plus_ne)).add (continuousAt_const.div hc h.disc_ne)

end

section
variable {X : Type} [TopologicalSpace X] {U : Set ℂ}
  {e : ℂ → ℂ} {t : X → ℝ}

private lemma holo_e (he : DifferentiableOn ℂ e U) :
    Holo U (fun z (_ : X) => e z) :=
  ⟨he.continuousOn.comp continuousOn_fst (fun _ h => h.1), fun _ => he⟩

variable (he : DifferentiableOn ℂ e U) (ht : Continuous t)
    (hs : ∀ z ∈ U, ∀ x, Clean (e z) (t x))

include he ht hs in
private lemma holo_disc : Holo U (fun z x => disc (e z) (t x)) :=
  ((holo_e he).sq.add (.sq (.snd (Complex.continuous_ofReal.comp ht)))).sqrt
    (fun z h x => (hs z h x).slit)

include he ht hs

private lemma holo_plus : Holo U (fun z x => plus (e z) (t x)) :=
  (holo_e he).add (holo_disc he ht hs)

private lemma holo_rate (k) : Holo U (fun z x => rate k (e z) (t x)) :=
  ((Holo.const _).div ((holo_disc he ht hs).mul (holo_plus he ht hs))
    (fun z h x => mul_ne_zero (hs z h x).disc_ne (hs z h x).plus_ne)).add
    ((Holo.const _).div (holo_disc he ht hs) (fun z h x => (hs z h x).disc_ne))

private lemma holo_vec {i : X → Fin 3} (hi : Continuous i) :
    Holo U (fun z x => vec (e z) (t x) (i x)) := by
  have ha (j : Fin 3) : Holo U (fun z x => vec (e z) (t x) j) := by
    fin_cases j
    · exact (Holo.const _).mul (holo_e he).sq
    · exact ((Holo.const _).mul (holo_e he)).div (holo_plus he ht hs)
        (fun z h x => (hs z h x).plus_ne)
    · exact (Holo.const _).mul (holo_e he)
  refine ⟨?_, fun x => (ha (i x)).diff _⟩
  intro p hp
  have hc := (hi.comp continuous_snd).continuousAt (x := p)
  have ht : ∀ᶠ q in 𝓝 p, i q.2 = i p.2 :=
    hc ((isOpen_discrete {i p.2}).mem_nhds rfl)
  exact ((ha (i p.2)).cont p hp).congr_of_eventuallyEq
    ((ht.mono (fun _ h => congrArg _ h)).filter_mono nhdsWithin_le_nhds) rfl

end

namespace Medium
variable {m : Medium}

lemma Regular.W_cont (hm : m.Regular) : Continuous m.weight :=
  (continuous_const.sub continuous_id).rpow_const (fun _ => .inr hm.pos.le)

lemma Regular.holo (hm : m.Regular) {a b c : ℝ}
    (hsub : Icc a b ⊆ Icc 0 m.L) (hc : c ∈ Icc a b)
    {U : Set ℂ} (hU : IsOpen U) {e : ℂ → ℂ} (he : DifferentiableOn ℂ e U)
    (hs : ∀ z ∈ U, ∀ x ∈ Icc a b, Clean (e z) (m.t x))
    {r : m.X → Icc a b} (hr : Continuous r) :
    Holo U (fun z v => m.wave c (e z) (r v) v.2.1 v.2.2) := by
  have ht := (hm.cont.mono hsub).domRestrict
  have hs' z h (x : Icc a b) := hs z h x x.property
  have hp : Holo U (fun z (x : Icc a b) => m.flow c (e z) x) :=
    Holo.integral (m := fun z x => rate m.k (e z) (m.t x))
      (holo_rate he ht hs' m.k) hU hc
  have hw := Holo.snd (U := U) (Complex.continuous_ofReal.comp
    (hm.W_cont.comp (continuous_subtype_val.comp hr)))
  have hd := (holo_e he).div ((holo_disc he ht hs').prod hr)
    (fun z h v => (hs' z h (r v)).disc_ne)
  refine (((hw.mul (hp.prod hr).exp).mul hd).mul ?_).mul ?_
  · exact holo_vec he (ht.comp hr) (fun z h v => hs' z h (r v))
      (continuous_fst.comp continuous_snd)
  · exact holo_vec he (ht.comp hr) (fun z h v => hs' z h (r v))
      (continuous_snd.comp continuous_snd)

lemma Regular.length (hm : m.Regular) : 0 < m.L := hm.mid.1.trans hm.mid.2

lemma Regular.holo_zero (hm : m.Regular) :
    Holo half (fun z (v : m.X) => m.wave 0 z v.1 v.2.1 v.2.2) :=
  hm.holo Subset.rfl (left_mem_Icc.mpr hm.length.le) open_half differentiableOn_id
    (fun _ hz _ _ => clean_half hz _) continuous_fst

lemma Regular.cont_rate (hm : m.Regular) {K : Set ℝ} (hk : K ⊆ Icc 0 m.L)
    {E : ℂ} (hs : ∀ x ∈ K, Clean E (m.t x)) :
    ContinuousOn (fun x => rate m.k E (m.t x)) K :=
  fun x hx => ((hs x hx).cont _).comp_continuousWithinAt (hm.cont.mono hk x hx)

lemma Regular.flow_add (hm : m.Regular) {a b c : ℝ} {E : ℂ} (he : E ∈ half)
    (ha : a ∈ Icc 0 m.L) (hb : b ∈ Icc 0 m.L) (hc : c ∈ Icc 0 m.L) :
    m.flow a E b + m.flow b E c = m.flow a E c := by
  have ht := hm.cont_rate Subset.rfl (fun _ _ => clean_half he _)
  exact intervalIntegral.integral_add_adjacent_intervals
    ((ht.mono (uIcc_subset_Icc ha hb)).intervalIntegrable)
    ((ht.mono (uIcc_subset_Icc hb hc)).intervalIntegrable)

lemma Regular.scale (hm : m.Regular) {a b x : ℝ} {E : ℂ} (he : E ∈ half)
    (ha : a ∈ Icc 0 m.L) (hb : b ∈ Icc 0 m.L) (hx : x ∈ Icc 0 m.L) (i j) :
    Complex.exp (m.flow a E b) * m.wave b E x i j = m.wave a E x i j := by
  unfold wave
  rw [← hm.flow_add he ha hb hx, Complex.exp_add]
  ac_rfl

lemma Regular.cont_wave (hm : m.Regular) {x : ℝ} (hx : x ∈ Icc 0 m.L)
    {u : ℝ} (hu : 0 < u) (v i j) :
    ContinuousOn (fun y : ℝ => m.wave 0 y x i j) (Icc u v) :=
  (hm.holo_zero.diff (⟨x, hx⟩, i, j)).continuousOn.comp
    Complex.continuous_ofReal.continuousOn (fun _ hy => hu.trans_le hy.1)
end Medium

/-! ## Subtracting a middle wave

We want `wave` from 0 evaluated at a complex energy close to the imaginary
axis where this wave is concentrated in a thin layer **plus** an unwanted
tail in the middle region. To remove the tail:

* Normalize waves based at `b`. On an inner circle of energies (deeper
  inside the right half-plane), these waves are negligible outside the middle.
* The **middle wave**, obtained by clamping x to the middle interval,
  extends with norm control to a larger disk of energies.
* Therefore the middle wave is approximately synthesizable from real
  energies in the prescribed band, even **between** the circles: apply
  `annulus_approx`, which works by testing against a functional annihilating
  the real-energy stresses; use analytic continuation to annihilate on
  the half-plane; then maximum principle on the annulus.
* Thus we can subtract the middle wave and synthesize the layer.
-/

def arc (h : ℝ) (z : ℂ) : ℂ :=
  ((h^20:ℝ):ℂ) + ((h^10:ℝ):ℂ)*Complex.I + (1-z)*((h^10:ℝ):ℂ)/4

namespace Medium

def packet (m : Medium) (K : Set ℝ) (g : ℝ → ℂ) (x : ℝ) (i j : Fin 3) : ℂ :=
  ∫ e in K, g e * m.wave 0 e x i j

def Focus (m : Medium) (K : Set ℝ) (h : ℝ) : Prop :=
  ∃ g, Test K g ∧ ∀ x ∈ Icc 0 m.L, ∀ i j,
    (x ≤ h^19 → ‖m.packet K g x i j - m.wave 0 (arc h 1) x i j‖ ≤ h^250) ∧
    (h^19 ≤ x → ‖m.packet K g x i j‖ ≤ h^250)

/-- Sufficient bounds for synthesis. `A` tiny; `B` large. -/
structure Bounds (m : Medium) (h A B ε : ℝ) : Prop where
  pos : 0 < h
  gap : h^19 < h
  mid : m.b ∈ Icc h (m.L-h)
  clean : ∀ z : ℂ, ‖z‖ < 3 → ∀ x ∈ Icc h (m.L-h), Clean (arc h z) (m.t x)
  right : ∀ z : ℂ, ‖z‖ = 1/2 ∨ z = 1 → arc h z ∈ half
  inner : ∀ z : ℂ, ‖z‖ = 1/2 → ∀ x ∈ Icc 0 m.L, x ∉ Ioo h (m.L-h) →
    ∀ i j, ‖m.wave m.b (arc h z) x i j‖ ≤ A
  tip : ∀ x ∈ Icc (h^19) m.L, x ∉ Ioo h (m.L-h) →
    ∀ i j, ‖m.wave m.b (arc h 1) x i j‖ ≤ A
  outer : ∀ z : ℂ, ‖z‖ = 2 → ∀ x ∈ Icc h (m.L-h),
    ∀ i j, ‖m.wave m.b (arc h z) x i j‖ ≤ B
  amp : ‖Complex.exp (m.flow 0 (arc h 1) m.b)‖ ≤ B
  a_pos : 0 < A
  b_pos : 0 < B
  eps_pos : 0 < ε
  gap₁ : (A+A)*B < ε^2
  gap₂ : B*(ε+(A+A)) ≤ h^250

variable {m : Medium} {h A B ε u v : ℝ}

private lemma proj_boundary {x l r : ℝ} (hl : l ≤ r) (hx : x ∉ Ioo l r) :
    (projIcc l r hl x).val ∉ Ioo l r := by
  -- max l (min r x)
  by_contra hf
  change max l (min r x) ∈ Ioo l r at hf
  obtain ⟨h₁, h₂⟩ := hf
  rw [lt_max_iff, lt_min_iff] at h₁
  rw [max_lt_iff, min_lt_iff] at h₂
  exact hx ⟨(h₁.resolve_left (lt_irrefl _)).2, h₂.2.resolve_left (lt_irrefl _)⟩

private lemma clamp_est {x l r : ℝ} (hl : l ≤ r) (f : ℝ → ℂ) (ha : 0 ≤ A)
    (h₁ : x ∉ Ioo l r → ‖f x‖ ≤ A) (h₂ : ∀ y ∈ Icc l r, y ∉ Ioo l r → ‖f y‖ ≤ A) :
    ‖f (projIcc l r hl x) - f x‖ ≤ A+A := by
  by_cases hx : x ∈ Ioo l r
  · rw [projIcc_of_mem hl (Ioo_subset_Icc_self hx)]
    simpa using add_nonneg ha ha
  exact (norm_sub_le ..).trans (add_le_add (h₂ _ (projIcc _ _ hl x).property
    (proj_boundary hl hx)) (h₁ hx))

private lemma packet_norm {F : ℂ → C(m.X, ℂ)}
    (hf : AnalyticOnNhd ℂ F half)
    (hf' : ∀ z ∈ half, ∀ p, F z p = m.wave 0 z p.1 p.2.1 p.2.2)
    (hu : 0 < u) {g : ℝ → ℂ} (hg : Test (Icc u v) g) (p : m.X) (y : C(m.X, ℂ)) :
    ‖m.packet (Icc u v) g p.1 p.2.1 p.2.2 - y p‖ ≤
    ‖(∫ e in Icc u v, g e • F e) - y‖ := by
  refine le_trans (le_of_eq ?_) (ContinuousMap.norm_coe_le_norm _ p)
  let L : C(m.X, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ p
  have he : m.packet (Icc u v) g p.1 p.2.1 p.2.2 = L (∫ e in Icc u v, g e • F e) := by
    rw [← L.integral_comp_comm]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro e he
      change _ = _ * F e p
      rw [hf' _ (hu.trans_le he.1)]
    · exact (hg.1.continuous.continuousOn.smul (cont_real hf hu)).integrableOn_Icc
  rw [he]; rfl

private lemma prelim (hm : m.Regular) (hu : 0 < u) (hv : u < v)
    (hb : m.Bounds h A B ε) (hl : h ≤ m.L-h) :
    ∃ g, Test (Icc u v) g ∧ ∀ x ∈ Icc 0 m.L, ∀ i j,
      ‖m.packet (Icc u v) g x i j -
        (m.wave m.b (arc h 1) x i j - m.wave m.b (arc h 1) (projIcc _ _ hl x) i j)‖ ≤ ε := by
  have hk : Icc h (m.L-h) ⊆ Icc 0 m.L :=
    Icc_subset_Icc hb.pos.le (sub_le_self _ hb.pos.le)
  let F := bundle (fun z (p : m.X) => m.wave 0 z p.1 p.2.1 p.2.2)
  have hf : AnalyticOnNhd ℂ F half := hm.holo_zero.lift open_half
  let c z := Complex.exp (m.flow m.b z 0)
  have hs z (hz : z ∈ half) (p : m.X) :
      (c z • F z) p = m.wave m.b z p.1 p.2.1 p.2.2 := by
    change c z * bundle _ _ _ = _
    rw [hm.holo_zero.bval hz]
    exact hm.scale hz (hk hb.mid) (left_mem_Icc.mpr hm.length.le) p.1.property ..
  have he : Differentiable ℂ (arc h) :=
    (differentiable_const _).add ((((differentiable_const _).sub differentiable_id).mul
      (differentiable_const _)).div_const _)
  let G := bundle (fun z (p : m.X) => m.wave m.b (arc h z) (projIcc _ _ hl p.1) p.2.1 p.2.2)
  have hg := hm.holo hk hb.mid (U := ball 0 3) isOpen_ball
    he.differentiableOn (fun z hz => hb.clean z (mem_ball_zero_iff.mp hz))
    (r := fun p => projIcc _ _ hl p.1)
    (continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst))
  have hd : DifferentiableOn ℂ G (closedBall 0 2) :=
    (hg.lift isOpen_ball).differentiableOn.mono (closedBall_subset_ball (by norm_num))
  have hg' z (hz : ‖z‖ < 3) p :
      G z p = m.wave m.b (arc h z) (projIcc _ _ hl p.1) p.2.1 p.2.2 :=
    hg.bval (mem_ball_zero_iff.mpr hz) p
  have ho z (hz : ‖z‖ = 2) : ‖G z‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hb.b_pos.le).mpr
    intro p
    rw [hg' z (by rw [hz]; norm_num)]
    exact hb.outer z hz _ (projIcc _ _ hl _).property ..
  have ha := add_nonneg hb.a_pos.le hb.a_pos.le
  have hi z (hz : ‖z‖ = 1/2) : ∃ w ∈ half, ∃ d : ℂ, ‖G z - d • F w‖ ≤ A + A := by
    have hz' := hb.right z (.inl hz)
    refine ⟨_, hz', c (arc h z), (ContinuousMap.norm_le _ ha).mpr ?_⟩
    intro p
    rw [ContinuousMap.sub_apply, hg' z (by rw [hz]; norm_num), hs _ hz']
    exact clamp_est hl (fun x => m.wave m.b (arc h z) x p.2.1 p.2.2) hb.a_pos.le
      (fun hh => hb.inner _ hz _ p.1.property hh ..)
      (fun _ hy hh => hb.inner _ hz _ (hk hy) hh ..)
  have hw := hb.right 1 (.inr rfl)
  obtain ⟨g, ht, hg⟩ := annulus_approx hf hu hv ha hb.b_pos.le hb.eps_pos hb.gap₁ hd hi ho hw
    (c (arc h 1))
  refine ⟨g, ht, fun x hx i j => ?_⟩
  have h := (packet_norm hf (fun _ => hm.holo_zero.bval) hu ht (⟨x, hx⟩, i, j) _).trans hg.le
  rw [ContinuousMap.sub_apply, hs _ hw, hg' _ (by norm_num)] at h
  exact h

lemma Bounds.focus (hm : m.Regular) (hu : 0 < u) (hv : u < v)
    (hb : m.Bounds h A B ε) : m.Focus (Icc u v) h := by
  have hl := hb.mid.1.trans hb.mid.2
  obtain ⟨g, ht, hg⟩ := prelim hm hu hv hb hl
  let c := Complex.exp (m.flow 0 (arc h 1) m.b)
  refine ⟨fun x => c * g x, ⟨contDiff_const.mul ht.1, fun x hx => by simp [ht.2 x hx]⟩, ?_⟩
  intro x hx i j
  have he : m.packet (Icc u v) (fun y => c * g y) x i j = c * m.packet (Icc u v) g x i j := by
    simp only [packet, mul_assoc, integral_const_mul]
  rw [he]
  let f y := m.wave m.b (arc h 1) y i j
  let z := projIcc _ _ hl x
  have hh y (hy : y ∈ Icc h (m.L-h)) (ho : y ∉ Ioo h (m.L-h)) : ‖f y‖ ≤ A :=
    hb.tip y ⟨hb.gap.le.trans hy.1, hy.2.trans (sub_le_self _ hb.pos.le)⟩ ho i j
  have hmain (Y : ℂ) (hY : ‖f x - f z - Y‖ ≤ A+A) :
      ‖c * m.packet (Icc u v) g x i j - c * Y‖ ≤ h^250 := by
    rw [← mul_sub, norm_mul]
    apply le_trans _ hb.gap₂
    refine mul_le_mul hb.amp ?_ (norm_nonneg _) hb.b_pos.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f x - f z) _).trans
      (add_le_add (hg x hx i j) hY)
  constructor
  · intro hx'
    rw [← hm.scale (hb.right 1 (.inr rfl)) (left_mem_Icc.mpr hm.length.le)
      (Ioo_subset_Icc_self hm.mid) hx]
    apply hmain
    rw [sub_sub_cancel_left, norm_neg]
    refine (hh z z.property (proj_boundary hl ?_)).trans (le_add_of_nonneg_right hb.a_pos.le)
    exact fun hx'' => (hx'.trans hb.gap.le).not_gt hx''.1
  · intro hx'
    have hf := clamp_est hl f hb.a_pos.le
      (fun h' => hb.tip x ⟨hx', hx.2⟩ h' i j) hh
    simpa using hmain 0 (by rwa [sub_zero, norm_sub_rev])

end Medium

/-! ## Safe energies and the double-horizon rate primitive

Here `r=h^5`; energy scales as `r²`. On the arc, we use either positive
real part or large t. We need control of real parts (only) of the rate
integral; a closed-form primitive in t is particularly useful. -/

structure Core (r : ℝ) (E : ℂ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  im : r^2/4 ≤ E.im
  norm : ‖E‖ ≤ 3*r^2

structure Safe (r : ℝ) (E : ℂ) (t : ℝ) : Prop extends Core r E where
  nn : 0 ≤ t
  ok : r^4 ≤ E.re ∨ 100*r^2 ≤ t

lemma disc_sub (E : ℂ) {t : ℝ} (ht : 0 ≤ t) : ‖disc E t - t‖ ≤ ‖E‖ := by
  have he : (disc E t - t)*(disc E t + t) = E^2 := by
    rw [mul_comm, ← sq_sub_sq, disc_sq, add_sub_cancel_right]
  have h : ‖disc E t - t‖ ≤ ‖disc E t + t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.ofReal_im, Complex.ofReal_re]
    rarith [ht * disc_re E t]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_pow E, ← he, norm_mul, pow_two]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

namespace Safe

variable {r t : ℝ} {E : ℂ} (h : Safe r E t)
include h

private lemma sq_pos : 0 < r^2 := pow_pos h.pos _
private lemma im_pos : 0 < E.im := by rarith [h.im, h.sq_pos]
private lemma sub : ‖disc E t - t‖ ≤ 3*r^2 := (disc_sub E h.nn).trans h.norm

private lemma disc_near : |(disc E t).re - t| ≤ 3*r^2 :=
  (Complex.abs_re_le_norm _).trans h.sub

private lemma re : - (3*r^2) ≤ E.re :=
  (abs_le.mp ((Complex.abs_re_le_norm _).trans h.norm)).1

private lemma big_disc (hb : 100*r^2 ≤ t) : 90*r^2 ≤ ‖disc E t‖ :=
  le_trans (by rarith [hb, h.sq_pos, (abs_le.mp h.disc_near).1]) (Complex.re_le_norm _)

private lemma big_plus (hb : 100*r^2 ≤ t) : 90*r^2 ≤ (plus E t).re := by
  rw [plus, Complex.add_re]
  rarith [hb, h.sq_pos, h.re, (abs_le.mp h.disc_near).1]

lemma clean : Clean E t := by
  rcases h.ok with ha|hb
  · exact clean_half ((pow_pos h.pos _).trans_le ha) _
  refine ⟨Or.inl ?_, ?_⟩
  · rw [base_re]
    have hi : E.im < t := lt_of_le_of_lt ((Complex.im_le_norm E).trans h.norm)
      (by rarith [hb, h.sq_pos])
    have hh := (sq_lt_sq₀ h.im_pos.le h.nn).mpr hi
    rarith [hh, sq_nonneg E.re]
  · have hh : 0 < (plus E t).re := by rarith [h.big_plus hb, h.sq_pos]
    intro he
    rw [he] at hh
    exact lt_irrefl _ hh

private lemma disc_im_pos (ha : r^4 ≤ E.re) : 0 < (disc E t).im := by
  have hh : 0 < ((disc E t)^2).im := by
    rw [disc_sq, base_im]
    exact mul_pos (mul_pos (by norm_num) ((pow_pos h.pos _).trans_le ha)) h.im_pos
  rw [pow_two, Complex.mul_im] at hh
  exact pos_of_mul_pos_right (by rarith [hh]) h.clean.re_pos.le

lemma disc_lower : r^3/2 ≤ ‖disc E t‖ := by
  rcases h.ok with ha|hb
  · rw [← sq_le_sq₀ (by have := h.pos; positivity) (norm_nonneg _), ← norm_pow, disc_sq]
    refine le_trans ?_ (Complex.im_le_norm _)
    rw [base_im]
    have hh := mul_le_mul ha h.im (by positivity) ((pow_nonneg h.pos.le _).trans ha)
    rarith [hh, pow_pos h.pos 6]
  · exact le_trans (by rarith [h.le*h.sq_pos, h.sq_pos]) (h.big_disc hb)

lemma plus_lower : r^2/4 ≤ ‖plus E t‖ := by
  rcases h.ok with ha|hb
  · refine le_trans ?_ (Complex.im_le_norm _)
    rw [plus, Complex.add_im]
    exact h.im.trans (le_add_of_nonneg_right (h.disc_im_pos ha).le)
  · refine le_trans ?_ (Complex.re_le_norm _)
    rarith [h.big_plus hb, h.sq_pos]

private lemma pitch : -(1/10) ≤ (E / disc E t).re := by
  rcases h.ok with ha|hb
  · refine le_trans (b := 0) (by norm_num) ?_
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    exact add_nonneg (div_nonneg (mul_nonneg ((pow_nonneg h.pos.le _).trans ha)
      h.clean.re_pos.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg h.im_pos.le (h.disc_im_pos ha).le) (sq_nonneg _))
  · apply (abs_le.mp _).1
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h.clean.disc_ne)]
    rarith [h.norm, h.big_disc hb, h.sq_pos]

lemma rate_upper (k : ℝ) (hk : |k| *r ≤ 1/100) :
    t^2 * (rate k E t).re ≤ 5/2 := by
  let d := disc E t
  let V := (d-t) - E^2/d
  have hd : d ≠ 0 := h.clean.disc_ne
  have he : ‖E^2/d‖ ≤ 18*r := by
    rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hd)]
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h.norm 2
    change _ ≤ _ * ‖disc E t‖
    rarith [h₂, h.pos*h.disc_lower]
  have hv : ‖V‖ ≤ 21*r := (norm_sub_le ..).trans (by
    have : ‖d-t‖ ≤ 3*r^2 := h.sub
    rarith [this, he, h.pos*h.le])
  have hsq : (t:ℂ)^2 = d^2 - E^2 := by unfold d; rw [disc_sq]; ring
  have hr : ((t^2 : ℝ):ℂ) * rate k E t =
      2*(1-E/d) + (k:ℂ) * (Complex.I * (V+t)) := by
    rw [Complex.ofReal_pow, hsq, rate, mul_add]
    change _ * (2/(d*(E+d))) + _ * (_ / d) = _
    congr 1
    · have hp : E+d ≠ 0 := h.clean.plus_ne
      field_simp
      ring
    · unfold V
      field_simp
      ring
  have re := congrArg Complex.re hr
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.one_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.add_im]
    at re
  have ha : |k*V.im| ≤ 21/100 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hv)
      (abs_nonneg _)).trans ?_
    rarith [hk]
  have hp : -(1/10) ≤ (E/d).re := h.pitch
  rarith [re, hp, (abs_le.mp ha).1]

end Safe

def primitive (k : ℝ) (E : ℂ) (t : ℝ) : ℝ :=
  (-4 / (plus E t + t) +
    (k:ℂ) * Complex.I * Complex.log (disc E t + t)).re

namespace Safe

variable {r t : ℝ} {E : ℂ} (h : Safe r E t)
include h

private lemma plus_pos : 0 < (plus E t).re := by
  rcases h.ok with ha|hb
  · exact add_pos ((pow_pos h.pos _).trans_le ha) h.clean.re_pos
  · rarith [h.big_plus hb, h.sq_pos]

private lemma plus_ne : plus E t + t ≠ 0 := by
  have hh : 0 < (plus E t + t).re := add_pos_of_pos_of_nonneg h.plus_pos h.nn
  intro he
  rw [he] at hh
  exact lt_irrefl _ hh

private lemma plus_far : (t+r^2)/8 ≤ ‖plus E t + t‖ := by
  have hr : t ≤ ‖plus E t + t‖ :=
    le_trans (by rw [Complex.add_re, Complex.ofReal_re]; rarith [h.plus_pos]) (Complex.re_le_norm _)
  have hh : ‖plus E t‖ ≤ ‖plus E t + t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_im, Complex.ofReal_re]
    rarith [h.nn*h.plus_pos, sq_nonneg t]
  rarith [hh, hr, h.plus_lower, h.nn]

private lemma plus_close : ‖plus E t + t‖ ≤ 8*(t+r^2) := by
  have et : ‖(t:ℂ)‖ = t := (Complex.norm_real _).trans (abs_of_nonneg h.nn)
  refine (norm_add_le ..).trans ?_
  rw [et]
  have hh := norm_add_le E (disc E t)
  have hd := norm_sub_norm_le (disc E t) (t:ℂ)
  unfold plus
  rarith [hd, et, hh, h.nn, h.sq_pos, h.norm, h.sub]

omit h in
private lemma separate (k : ℝ) :
    |primitive k E t - (-4 / (plus E t + t)).re| ≤ 4*|k| := by
  rw [primitive, Complex.add_re, add_sub_cancel_left, Complex.mul_re, Complex.mul_re,
    Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, abs_neg, Complex.log_im, abs_mul]
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_arg_le_pi _).trans Real.pi_le_four) (abs_nonneg _)

lemma primitive_abs (k : ℝ) : |primitive k E t| ≤ 4*|k| + 32/(t+r^2) := by
  refine (norm_le_norm_sub_add (primitive k E t) (-4 / (plus E t + t)).re).trans
    (add_le_add (separate k) ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_div_iff₀ (norm_pos_iff.mpr h.plus_ne)
    (add_pos_of_nonneg_of_pos h.nn h.sq_pos)]
  rarith [h.plus_far]

lemma re_sum_pos : 0 < t + E.re := by
  rcases h.ok with ha|hb
  · rarith [h.nn, ha, pow_pos h.pos 4]
  · rarith [h.re, hb, h.sq_pos]

omit h in
private lemma real_part (z : ℂ) : (-4/z).re = -(4*z.re/‖z‖^2) := by
  rw [Complex.div_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero,
    zero_mul, zero_div, add_zero, neg_mul, neg_div, Complex.normSq_eq_norm_sq]

lemma primitive_upper (k : ℝ) :
    primitive k E t ≤ 4*|k| - (t+E.re)/(16*(t+r^2)^2) := by
  let z := plus E t + t
  have hh : (t+E.re)/(16*(t+r^2)^2) ≤ -(-4/z).re := by
    rw [real_part]
    rw [neg_neg]
    have hr : t+E.re ≤ z.re := by
      unfold z plus
      rw [Complex.add_re, Complex.add_re, Complex.ofReal_re]
      rarith [h.clean.re_pos]
    have hp := add_pos_of_nonneg_of_pos h.nn h.sq_pos
    have hz := norm_pos_iff.mpr h.plus_ne
    have hc : ‖z‖^2 ≤ (8*(t+r^2))^2 := pow_le_pow_left₀ hz.le h.plus_close _
    change _ ≤ (4*z.re)/‖z‖^2
    rw [div_le_div_iff₀ (by positivity) (pow_pos hz _)]
    rarith [h.re_sum_pos*hc, hr*sq_nonneg (t+r^2)]
  unfold z at hh
  rarith [hh, (abs_le.mp (separate (E:=E) (t:=t) k)).2]

omit h in
private lemma cast_diff (x : ℝ) : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt.congr_deriv (Complex.ofReal_one)

private lemma disc_diff : HasDerivAt (disc E) ((t:ℂ)/disc E t) t := by
  have h₀ := ((cast_diff t).pow 2).const_add (E^2)
  obtain ⟨v, hd⟩ : ∃ v, HasDerivAt (disc E) v t :=
    ⟨_, HasDerivAt.scomp (h:=fun y : ℝ => E^2+(y:ℂ)^2) t
       (Complex.hasDerivAt_sqrt h.clean.slit) h₀⟩
  apply hd.congr_deriv
  rw [eq_div_iff h.clean.disc_ne]
  have hd₂ := hd.pow 2
  have hh := (hd₂.congr_of_eventuallyEq (.of_forall (fun x => (disc_sq E x).symm))).unique h₀
  norm_num at hh
  linear_combination hh / 2

lemma primitive_deriv (k : ℝ) :
    HasDerivAt (primitive k E) (rate k E t).re t := by
  have dp : HasDerivAt (plus E) ((t:ℂ)/disc E t) t := h.disc_diff.const_add _
  have h₁ := (hasDerivAt_const t (-4:ℂ)).div (dp.add (cast_diff t)) h.plus_ne
  have hs : disc E t + t ∈ Complex.slitPlane :=
    .inl (add_pos_of_pos_of_nonneg h.clean.re_pos h.nn)
  have h₂ := ((h.disc_diff.add (cast_diff t)).clog_real hs).const_mul ((k:ℂ)*Complex.I)
  have hd := h.clean.disc_ne
  have hp := h.clean.plus_ne
  have hq := h.plus_ne
  have hz := Complex.slitPlane_ne_zero hs
  refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((h₁.add h₂).congr_deriv (show _ = rate k E t from ?_))
  dsimp only [rate, Pi.add_apply]
  congr 1
  · field_simp
    unfold plus
    linear_combination 2*disc_sq E t
  · field_simp
    ring

end Safe

lemma disc_zero {E : ℂ} (he : E ∈ half) : disc E 0 = E := by
  have hs := disc_sq E 0
  simp only [Complex.ofReal_zero, sq, mul_zero, add_zero] at hs
  have ha := (clean_half he 0).plus_ne
  have hh : plus E 0 * (disc E 0 - E) = 0 := by
    unfold plus
    linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)

lemma primitive_lower_zero {r : ℝ} {E : ℂ} (hc : Core r E) (he : E.re = r^4) (k : ℝ) :
    -(4*|k|+32) ≤ primitive k E 0 := by
  have hh := (abs_le.mp (Safe.separate (E:=E) (t:=0) k)).1
  have hp : 0 < E.re := he.symm ▸ pow_pos hc.pos _
  rw [Complex.ofReal_zero, add_zero, Safe.real_part, plus, disc_zero hp, ← two_mul, norm_mul,
    Complex.norm_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hh
  have ht : (r^2/4)^2 ≤ ‖E‖^2 :=
    pow_le_pow_left₀ (by positivity) (hc.im.trans (Complex.im_le_norm E)) _
  have hu : 4*(2*E.re)/(2*‖E‖)^2 ≤ 32 := by
    have := hp.trans_le (Complex.re_le_norm E)
    rw [div_le_iff₀ (by positivity)]
    rarith [ht, he]
  rarith [hh, hu]

lemma arc_re (h : ℝ) (z : ℂ) : (arc h z).re = h^20 + (1-z.re)*h^10/4 := by
  simp only [arc, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]
  rarith

lemma arc_im (h : ℝ) (z : ℂ) : (arc h z).im = h^10 - z.im*h^10/4 := by
  simp only [arc, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
  rarith

lemma arc_core {h : ℝ} (hh : 0 < h) (hl : h ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    Core (h^5) (arc h z) := by
  have hp := pow_pos hh 10
  refine ⟨pow_pos hh _, pow_le_one₀ hh.le hl, ?_, ?_⟩
  · rw [arc_im]
    rarith [(Complex.im_le_norm z).trans hz * hp]
  · refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (pow_nonneg hh.le _)]
    have ha := norm_sub_le (1:ℂ) z
    rw [norm_one] at ha
    rarith [ha*hp, hz*hp, pow_le_one₀ (n:=10) hh.le hl *hp]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
