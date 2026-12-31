module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Paneitz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green formula on the round sky

Invert the Paneitz operator on the complement of affine modes.
Regularize the kernel (1-t) log(1-t) by replacing 1 by a slightly larger
constant; direct computation gives the equation for this kernel.
Pass to the limit weakly; the delta term emerges by simple positivity
and concentration. The resulting Green convolution is smooth by rotating
the integration variable, and gives the strong inverse by self-adjointness.
We use normalized round probability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped SmoothAt TensorLinear

open _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "Scalar" => V 3 → ℝ
local notation "μ" => sph.prob 2

variable {f g : Scalar} {n b : V 3} {s : ℝ}

/-! ## Parameter integration -/

lemma sky_co : ContinuousOn f sky ↔ Continuous (fun x => f (incl x)) := by
  let lift (n : sky) : sph 2 := ⟨n, rad_eq_one.mp n.2⟩
  have c : Continuous lift := continuous_subtype_val.subtype_mk _
  exact ⟨fun h => h.comp_continuous cont_incl sky_incl, fun h =>
    continuousOn_iff_continuous_domRestrict.mpr (h.comp c)⟩

def averageCL : C(sph 2, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (integ f.continuous) (integ g.continuous)
      map_smul' := fun a f => integral_smul a f }
    1 (fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ _
      simpa only [probReal_univ, mul_one, one_mul] using
        norm_integral_le_of_norm_le_const («μ» := μ)
          (Eventually.of_forall (f.norm_coe_le_norm)))

lemma M_continuous {X : Type*} [TopologicalSpace X] {f : X → Scalar}
    (h : Continuous (fun p : X × sph 2 => f p.1 (incl p.2))) :
    Continuous (fun x => M (f x)) := by
  let c : C(X, C(sph 2, ℝ)) := ContinuousMap.curry ⟨_, h⟩
  refine (averageCL.continuous.comp c.continuous).congr (fun x => ?_)
  exact (M_eq (f := f x) (sky_co.mpr (c x).continuous)).symm

lemma M_prod {F : V 3 → Scalar}
    (h : Continuous (fun p : sph 2 × sph 2 => F (incl p.1) (incl p.2))) :
    M (fun n => M (F n)) = ∫ x, ∫ y, F (incl x) (incl y) ∂μ ∂μ := by
  rw [M_eq (sky_co.mpr (M_continuous (f := fun x => F (incl x)) h))]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  exact M_eq (sky_co.mpr (h.comp (continuous_const.prodMk continuous_id)))

lemma M_swap {F : V 3 → Scalar}
    (h : Continuous (fun p : sph 2 × sph 2 => F (incl p.1) (incl p.2))) :
    M (fun n => M (F n)) = M (fun b => M (fun n => F n b)) := by
  rw [M_prod h, M_prod (F := fun b n => F n b) (h.comp continuous_swap)]
  exact integral_integral_swap
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma M_param {F : V 3 → Scalar} (hf : ContinuousOn f sky)
    (h : ∀ y ∈ sky, ContDiffAt ℝ ∞ (Function.uncurry F) (n, y))
    (hc : ∀ᶠ x in 𝓝 n, ContinuousOn (F x) sky) :
    ContDiffAt ℝ ∞ (fun x => M (fun y => f y * F x y)) n := by
  let c : C(sph 2, ℝ) := ⟨_, sky_co.mp hf⟩
  let g x : C(sph 2, ℝ) := ContinuousMap.mkD (fun y => F x (incl y)) 0
  have d : ContDiffAt ℝ ∞ g n :=
    contDiffAt_mkD (γ := ⟨incl, cont_incl⟩) (r₀ := Function.uncurry F)
      (fun y => h _ (sky_incl y)) (by decide)
  have d' : ContDiffAt ℝ ∞ (fun x => averageCL (c * g x)) n :=
    averageCL.contDiff.comp_contDiffAt n (contDiffAt_const.mul d)
  apply d'.congr_of_eventuallyEq
  filter_upwards [hc] with x hx
  dsimp [g]
  rw [ContinuousMap.mkD_of_continuous (sky_co.mp hx)]
  exact M_eq (hf.mul hx)

lemma M_abs_le (hf : ContinuousOn f sky) (hg : ContinuousOn g sky)
    (h : ∀ n ∈ sky, |f n| ≤ g n) : |M f| ≤ M g := by
  have a := M_nonneg (hg.add hf) fun n hn => by
    change 0 ≤ g n + f n; linarith [(abs_le.mp (h n hn)).1]
  have d := M_nonneg (hg.sub hf) fun n hn => sub_nonneg.mpr (abs_le.mp (h n hn)).2
  rw [map_add] at a
  rw [map_sub] at d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma compact_sky : IsCompact sky := isCompact_rad_eq _

/-- Positive kernels concentrating at a sky point reproduce its value. -/
lemma M_concentrate {K : ℝ → Scalar} (hb : b ∈ sky) (hf : ContinuousOn f sky)
    (hc : ∀ s > 1, ContinuousOn (K s) sky)
    (hpos : ∀ s > 1, ∀ n ∈ sky, 0 ≤ K s n)
    (hoff : ∀ n ∈ sky, n ≠ b →
      Tendsto (Function.uncurry K) (𝓝[>] 1 ×ˢ 𝓝[sky] n) (𝓝 0))
    (ht : Tendsto (fun s => M (K s)) (𝓝[>] 1) (𝓝 1)) :
    Tendsto (fun s => M (fun n => f n * K s n)) (𝓝[>] 1) (𝓝 (f b)) := by
  have main : Tendsto (fun s => M (fun n => (f n - f b) * K s n)) (𝓝[>] 1) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
    have u : ∀ᶠ s in 𝓝[>] 1, ∀ n ∈ sky,
        |(f n - f b) * K s n| ≤ ε / 3 * (1 + K s n) := by
      apply compact_sky.eventually_forall_within; intro n hn
      by_cases e : n = b
      · subst n
        filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin,
          tendsto_snd.eventually eventually_mem_nhdsWithin,
          tendsto_snd.eventually ((hf b hb).eventually
            (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity)))]
          with p hp hq hf'
        have z := hpos _ hp _ hq
        rw [abs_mul, abs_of_nonneg z]
        rw [Real.dist_eq] at hf'
        exact mul_le_mul hf'.le (by linarith) z (by positivity)
      · exact (Tendsto.eventually_lt
          ((((hf n hn).tendsto.comp tendsto_snd).sub_const (f b)).mul (hoff n hn e)).abs
          (((hoff n hn e).const_add 1).const_mul (ε / 3)) (by simp; positivity)).mono
            (fun _ h => h.le)
    filter_upwards [u, eventually_mem_nhdsWithin,
      ht.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
      with s hs hs' h2
    rw [Real.dist_eq, sub_zero]
    apply (M_abs_le ((hf.sub continuousOn_const).mul (hc s hs'))
      (continuousOn_const.mul (continuousOn_const.add (hc s hs'))) hs).trans_lt
    change M (fun n => ε / 3 * (1 + K s n)) < ε
    rw [M_smul, M_add, M_const]
    nlinarith
  have z := main.add (ht.const_mul (f b))
  simpa only [← M_smul, ← M_add, sub_mul, sub_add_cancel, mul_one, zero_add] using z

/-! ## Regularized Green and Poisson kernels -/

lemma lap_chain {F G : ℝ → ℝ} {H : ℝ}
    (hn : n ∈ sky) (hf : Sm f)
    (hd : Sm (F ∘ f))
    (h : ∀ n ∈ sky, HasDerivAt F (G (f n)) (f n)) (h' : HasDerivAt G H (f n)) :
    lap (F ∘ f) n = G (f n) * lap f n + H * (grad f n ⬝ᵥ grad f n) := by
  let X n := (G (f n)) • grad f n
  have eq : EqOn (grad (F ∘ f)) X sky := by
    intro m hm; funext i
    rw [grad, da3, (h m hm).hasFDerivAt.comp _ (hf.df hm).hasFDerivAt |>.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change da3 i f m * G (f m) = G (f m) * _
    exact mul_comm _ _
  have d (i) : da3 i (grad (F ∘ f)) n =
      (H * grad f n i) • grad f n + G (f n) • da3 i (grad f) n := by
    apply da3_congr_tan hn eq i ⟨hd.grad.df hn, rfl⟩
    exact ((HasTan.of_diff (hf.df hn)).chain h').smul (HasTan.of_diff (hf.grad.df hn))
  simp only [lap, Div, d]
  tensor_linear

def discr (s : ℝ) (b : V 3) := s ^ 2 - b ⬝ᵥ b
def K (s : ℝ) (b n : V 3) := discr s b / aff s b n ^ 2
def Z (s : ℝ) (b n : V 3) := discr s b ^ 2 / aff s b n ^ 3
def G (s : ℝ) (b n : V 3) := aff s b n * Real.log (aff s b n)

lemma G_symm (s b n) : G s b n = G s n b := by
  unfold G aff; rw [dotProduct_comm]

lemma aff_pos (h : rad b < s) (hn : n ∈ sky) : 0 < aff s b n := by
  refine sub_pos.mpr (lt_of_le_of_lt ?_ h)
  change rad n = 1 at hn
  simpa only [hn, mul_one] using dotProduct_le b n

lemma sm_log (h : rad b < s) : Sm (Real.log ∘ aff s b) :=
  fun _ hn => (sm_aff s b _ hn).log (aff_pos h hn).ne'

lemma sm_G (h : rad b < s) : Sm (G s b) :=
  fun _ hn => (sm_aff s b _ hn).mul (sm_log h _ hn)

lemma lap_log (h : rad b < s) (hn : n ∈ sky) :
    lap (Real.log ∘ aff s b) n = K s b n - 1 := by
  have hp := (aff_pos h hn).ne'
  rw [lap_chain hn (sm_aff s b) (sm_log h)
      (fun _ hm => Real.hasDerivAt_log (aff_pos h hm).ne')
      (hasDerivAt_inv hp),
      lap_aff s b hn, grad_aff_sq s b hn]
  unfold K discr
  field_simp
  unfold aff
  ring

private def W (s d x : ℝ) := 2 * s * Real.log x + 4 * s - 3 * x - d * x⁻¹

private lemma shift_G (h : rad b < s) :
    EqOn (shifted (G s b)) (W s (discr s b) ∘ aff s b) sky := by
  intro n hn
  let f x := x * Real.log x
  have d (x) (hx : x ≠ 0) : HasDerivAt f (Real.log x + 1) x := by
    simpa [hx] using! (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)
  have hp := (aff_pos h hn).ne'
  change lap (f ∘ aff s b) n + _ = _
  rw [lap_chain hn (sm_aff s b) (F := f) (G := fun x => Real.log x + 1) (sm_G h)
      (fun _ hm => d _ (aff_pos h hm).ne') ((Real.hasDerivAt_log hp).add_const 1),
      lap_aff s b hn, grad_aff_sq s b hn]
  unfold G W discr; simp only [Function.comp_apply]
  field_simp
  unfold aff; ring

lemma paneitz_G (h : rad b < s) (hn : n ∈ sky) :
    paneitz (G s b) n = 2 * (Z s b n - (s + 3 * (b ⬝ᵥ n))) := by
  let d := discr s b
  have hw : Sm (W s d ∘ aff s b) := by
    intro n hn
    have := sm_aff s b n hn
    unfold W Function.comp
    smooth_at
    all_goals exact (aff_pos h hn).ne'
  rw [paneitz, lap_congr (sm_G h).shift hw (shift_G h) hn]
  let g (x : ℝ) := 2 * s * x⁻¹ - 3 + d * (x⁻¹) ^ 2
  have dg (x) (hx : x ≠ 0) : HasDerivAt (W s d) (g x) x := by
    have z := ((((Real.hasDerivAt_log hx).const_mul (2 * s)).add_const (4 * s)).sub
      ((hasDerivAt_id' x).const_mul 3)).sub ((hasDerivAt_inv hx).const_mul d)
    exact z.congr_deriv (by unfold g; field_simp; ring)
  have hp := (aff_pos h hn).ne'
  have h2 (x) (hx : x ≠ 0) :
      HasDerivAt g (-2 * s / x ^ 2 - 2 * d / x ^ 3) x := by
    have z := (((hasDerivAt_inv hx).const_mul (2 * s)).sub_const 3).add
      (((hasDerivAt_inv hx).pow 2).const_mul d)
    exact z.congr_deriv (by norm_num; field_simp; ring)
  rw [lap_chain hn (sm_aff s b) hw
        (fun _ hm => dg _ (aff_pos h hm).ne') (h2 _ hp),
      lap_aff s b hn, grad_aff_sq s b hn]
  unfold g Z d discr
  field_simp
  unfold aff; ring

lemma M_K (h : rad b < s) : M (K s b) = 1 := by
  have z : M (lap (Real.log ∘ aff s b)) = M (fun n => K s b n - 1) :=
    M_congr (fun _ => lap_log h)
  rw [M_lap (sm_log h), M_sub, M_const] at z; exact sub_eq_zero.mp z.symm

lemma green_regular (h : rad b < s) (hf : Sm f) :
    M (fun n => G s b n * paneitz f n) =
      2 * (M (fun n => f n * Z s b n) - s * M f - 3 * (b ⬝ᵥ sp (mom f))) := by
  rw [M_paneitz (sm_G h) hf]
  simp only [dotProduct, mom_sp, ← M_smul, ← M_sum, ← M_sub]
  apply M_congr
  intro n hn; rw [paneitz_G h hn]
  tensor_linear

lemma M_Z (h : rad b < s) : M (Z s b) = s := by
  have z : M (paneitz (G s b)) = 2 * (M (Z s b) - M (aff s ((-3 : ℝ) • b))) := by
    rw [← M_sub, ← M_smul]; apply M_congr
    intro n hn; rw [paneitz_G h hn, aff, smul_dotProduct, smul_eq_mul]; ring
  rw [paneitz, M_lap (sm_G h).shift, M_aff] at z
  linarith

lemma discr_nonneg (h : rad b < s) : 0 ≤ discr s b := by
  rw [discr, ← rad_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (rad_nonneg _) h.le _)

lemma K_nonneg (h : rad b < s) (n) : 0 ≤ K s b n :=
  div_nonneg (discr_nonneg h) (sq_nonneg _)

lemma co_K (h : rad b < s) : ContinuousOn (K s b) sky :=
  continuousOn_const.div ((sm_aff s b).co.pow 2)
    (fun _ hn => pow_ne_zero _ (aff_pos h hn).ne')

lemma aff_off (hb : b ∈ sky) (hn : n ∈ sky) (he : n ≠ b) : 0 < aff 1 b n := by
  have p := pow_pos (rad_pos_iff.mpr (sub_ne_zero.mpr he)) 2
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    rad_eq_one.mp hn, rad_eq_one.mp hb, dotProduct_comm n b] at p
  unfold aff; linarith

lemma discr_limit (hb : b ∈ sky) :
    Tendsto (fun s => discr s b) (𝓝[>] 1) (𝓝 0) := by
  have i : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa [discr, rad_eq_one.mp hb] using (i.pow 2).sub_const (b ⬝ᵥ b)

lemma aff_limit (b n) :
    Tendsto (fun p : ℝ × V 3 => aff p.1 b p.2)
      (𝓝[>] 1 ×ˢ 𝓝[sky] n) (𝓝 (aff 1 b n)) :=
  (tendsto_fst.mono_right nhdsWithin_le_nhds).sub
    (((show Continuous (fun n => b ⬝ᵥ n) by unfold dotProduct; fun_prop).tendsto n).comp
      (tendsto_snd.mono_right nhdsWithin_le_nhds))

lemma K_concentrates (hb : b ∈ sky) (hf : ContinuousOn f sky) :
    Tendsto (fun s => M (fun n => f n * K s b n)) (𝓝[>] 1) (𝓝 (f b)) := by
  have lt : ∀ s > 1, rad b < s := fun _ h => lt_of_eq_of_lt hb h
  apply M_concentrate hb hf
  · exact fun _ hs => co_K (lt _ hs)
  · exact fun _ hs n _ => K_nonneg (lt _ hs) n
  · intro n hn he
    simpa only [zero_div] using!
      ((discr_limit hb).comp tendsto_fst).div ((aff_limit b n).pow 2)
        (pow_ne_zero _ (aff_off hb hn he).ne')
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      (fun _ hs => (M_K (lt _ hs)).symm))

lemma Z_concentrates (hb : b ∈ sky) (hf : ContinuousOn f sky) :
    Tendsto (fun s => M (fun n => f n * Z s b n)) (𝓝[>] 1) (𝓝 (f b)) := by
  have lt : ∀ s > 1, rad b < s := fun _ h => lt_of_eq_of_lt hb h
  apply M_concentrate hb hf
  · intro s hs
    exact continuousOn_const.div ((sm_aff s b).co.pow 3)
      (fun _ hn => pow_ne_zero _ (aff_pos (lt _ hs) hn).ne')
  · exact fun _ hs _ hn => div_nonneg (sq_nonneg _) (pow_nonneg (aff_pos (lt _ hs) hn).le _)
  · intro n hn he
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using!
      (((discr_limit hb).pow 2).comp tendsto_fst).div ((aff_limit b n).pow 3)
        (pow_ne_zero _ (aff_off hb hn he).ne')
  · exact (tendsto_id'.mpr nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono (fun _ hs => (M_Z (lt _ hs)).symm))

lemma continuous_G {X : Type*} [TopologicalSpace X] {s : X → ℝ} {b n : X → V 3}
    (hs : Continuous s) (hb : Continuous b) (hn : Continuous n) :
    Continuous (fun x => G (s x) (b x) (n x)) := by
  have c : Continuous (fun x => aff (s x) (b x) (n x)) := by
    unfold aff dotProduct
    fun_prop
  exact Real.continuous_mul_log.comp c

/-- Green formula; the singular kernel itself is continuous. -/
lemma green (hb : b ∈ sky) (hf : Sm f) :
    M (fun n => G 1 b n * paneitz f n) =
      2 * (f b - M f - 3 * (b ⬝ᵥ sp (mom f))) := by
  have c : Continuous (fun s => M (fun n => G s b n * paneitz f n)) :=
    M_continuous ((continuous_G continuous_fst continuous_const
      (cont_incl.comp continuous_snd)).mul ((sky_co.mp hf.paneitz.co).comp continuous_snd))
  have i : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  have t := (((Z_concentrates hb hf.co).sub (i.mul_const (M f))).sub_const
      (3 * (b ⬝ᵥ sp (mom f)))).const_mul 2
  rw [one_mul] at t
  exact tendsto_nhds_unique_of_eventuallyEq ((c.tendsto 1).comp i) t
    (eventually_mem_nhdsWithin.mono (fun _ h => green_regular (lt_of_eq_of_lt hb h) hf))

/-! ## Inversion -/

lemma M_rot (A : V 3 →ₗ[ℝ] V 3) (ha : ∀ n, rad (A n) = rad n) (hf : ContinuousOn f sky) :
    M (fun n => f (A n)) = M f := by
  have g : ContinuousOn (fun n => f (A n)) sky :=
    hf.comp A.continuous_of_finiteDimensional.continuousOn
      (fun n hn => (ha n).trans hn)
  rw [M_eq g, M_eq hf, sph.prob, integral_smul_measure, integral_smul_measure,
    sph.mp_incl.integral_comp sph.me_incl (fun n => f (A n)),
    sph.mp_incl.integral_comp sph.me_incl f]
  have h := Round.orthogonal A ha
  rw [← integral_map h.measurable.aemeasurable, h.map_eq]
  rw [h.map_eq]; exact (Round.integrable hf).aestronglyMeasurable

private def turn (v : V 3) : V 3 →ₗ[ℝ] V 3 where
  toFun x := (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v - x
  map_add' := by intros; tensor_linear
  map_smul' := by intros; rw [RingHom.id_apply]; tensor_linear

private lemma turn_dot {v : V 3} (hv : v ⬝ᵥ v ≠ 0) (x y) :
    turn v x ⬝ᵥ turn v y = x ⬝ᵥ y := by
  simp only [turn, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm x v]
  field_simp
  ring

def potential (f : Scalar) (n) :=
  M (fun b => G 1 (dir n) b * f b)

lemma sm_potential (hf : Sm f) : Sm (potential f) := by
  intro n hn
  let v x := n + dir x
  have ne : n ≠ 0 := rad_pos_iff.mp (by rw [show rad n = 1 from hn]; norm_num)
  have d : ContDiffAt ℝ ∞ v n := contDiffAt_const.add (contDiffAt_dir ne)
  have c : ContinuousAt (fun x => v x ⬝ᵥ v x) n := by
    suffices ContDiffAt ℝ ∞ (fun x => v x ⬝ᵥ v x) n from this.continuousAt
    smooth_at
  have hne : v n ⬝ᵥ v n ≠ 0 := by
    simp [v, dir_eq hn, add_dotProduct, dotProduct_add, rad_eq_one.mp hn]
  let A x := turn (v x)
  have rot {x} (h : v x ⬝ᵥ v x ≠ 0) (y) : rad (A x y) = rad y := by
    rw [← sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _), rad_sq, rad_sq]
    exact turn_dot h y y
  have w (x) : ContinuousOn (G 1 x) sky :=
    (continuous_G continuous_const continuous_const continuous_id).continuousOn
  have hM : ContDiffAt ℝ ∞ (fun x => M (fun y => G 1 n y * f (A x y))) n := by
    apply M_param (F := fun x y => f (A x y)) (w n)
    · intro y hy
      refine (hf _ ((rot hne y).trans hy)).comp (f := fun p : V 3 × V 3 => A p.1 p.2) (n, y) ?_
      simp only [A, turn, LinearMap.coe_mk, AddHom.coe_mk]
      smooth_at
      exact hne
    · filter_upwards [c.eventually_ne hne] with x hx
      exact hf.co.comp (A x).continuous_of_finiteDimensional.continuousOn
        (fun y hy => (rot hx y).trans hy)
  apply hM.congr_of_eventuallyEq
  filter_upwards [c.eventually_ne hne, eventually_ne_nhds ne] with x hx hx'
  have eq : A x n = dir x := by
    have r : 2 * (v x ⬝ᵥ n) / (v x ⬝ᵥ v x) = 1 := by
      apply (div_eq_one_iff_eq hx).mpr
      simp only [v, add_dotProduct, dotProduct_add, dotProduct_comm n (dir x),
        rad_eq_one.mp hn, rad_eq_one.mp (rad_dir hx')]
      ring
    change (2 * (v x ⬝ᵥ n) / (v x ⬝ᵥ v x)) • v x - n = _
    rw [r, one_smul]; exact add_sub_cancel_left ..
  unfold potential
  rw [← eq, ← M_rot (A x) (rot hx)]
  · apply M_congr; intro y _; unfold G aff A; rw [turn_dot hx]
  · exact (w _).mul hf.co

lemma paneitz_potential (hf : Sm f) (hm : mom f = 0) (hn : n ∈ sky) :
    paneitz (potential f) n = 2 * f n := by
  have hp := sm_potential hf
  let g x := paneitz (potential f) x - 2 * f x
  have hg : Sm g := fun _ hx => (hp.paneitz _ hx).sub (contDiffAt_const.mul (hf _ hx))
  have test :
      M (fun n => g n * paneitz (potential f) n) = M (fun n => g n * (2 * f n)) := by
    rw [M_paneitz hg hp]
    let F n b := f b * (G 1 b n * paneitz g n)
    trans M (fun n => M (F n))
    · apply M_congr; intro n hn
      rw [potential, dir_eq hn, mul_comm, ← M_smul]
      apply M_congr; intro b _
      rw [G_symm]
      unfold F; ring
    rw [M_swap]
    · let a := aff (M g) ((-3 : ℝ) • sp (mom g))
      have z : 2 * M (fun n => a n * f n) = 0 := by rw [M_aff_zero hm, mul_zero]
      rw [← sub_zero (M (fun n => g n * (2 * f n))), ← z, ← M_smul, ← M_sub]
      apply M_congr; intro b hb
      unfold F a aff
      rw [M_smul, green hb hg, smul_dotProduct, smul_eq_mul, dotProduct_comm b]
      ring
    · exact ((sky_co.mp hf.co).comp continuous_snd).mul
        ((continuous_G continuous_const (cont_incl.comp continuous_snd)
          (cont_incl.comp continuous_fst)).mul
            ((sky_co.mp hg.paneitz.co).comp continuous_fst))
  apply sub_eq_zero.mp
  refine M_test_zero hg.co ?_ hn
  rw [← sub_eq_zero, ← M_sub] at test
  simpa only [← mul_sub] using! test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere
