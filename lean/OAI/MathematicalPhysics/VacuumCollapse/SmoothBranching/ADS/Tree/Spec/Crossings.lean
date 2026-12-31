module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Off-forward formulas

We work off the forward locus. The cone integral away from that locus
reduces to the integral of a single real rotation against the
phase-projected data. For (main minus cone), the axis integral, we use
the ability to rotate at both ends: the integral reduces to a Haar
average, for which we can then omit the projection altogether.

More precisely:

* `form_cone`: off forward, as an integral with density `leafDensity`
  (we use an integrability premise there). The rotation `hinge`
  rotates just the imaginary columns.
* `axis_limit`: off forward, the main minus cone form is given by a
  Haar average on the lifted space `Gate` of unitary mixing factors,
  with a cutoff. The regularization has no effect in the limit since
  after folding we are back to an absolutely convergent integral.
  In applications, compact supports will allow simply removing it
  before summing the signs in the axial formula.
* `Gate.pass_readout`: scalar integrand in that Haar integral;
  here the only contribution from the fiber second derivative is
  the spin offset from differentiating a cosine to the eighth power.

These are kerneled formulas (on test functions), although expressed
here as matrix elements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped FastComplex
open Spin

attribute [local irreducible] spn

variable {f g : PairFn} {F G : FibFn}

/-! ## Spike elements -/

def repWeight (p q : S3) (t s : Signs) : ℂ :=
  if sector t = sector s then
    qmat (if sector t then p.1 else q.1) (pole t) (pole s) ^ 8
  else 0

theorem repWeight_eq (p q t s) :
    (rep false p * rep true q) (corner t) (corner s) = repWeight p q t s := by
  rw [rep, rep, ← blocks_mul, blocks_apply]
  unfold repWeight
  change (if sector t = sector s then
    (block false p (sector t) * block true q (sector t)) (corner t).2 (corner s).2 else 0) = _
  split
  · cases sector t <;> simp [block, spin_corner]
  · rfl

theorem spike_element (p q s f C t) :
    R false p (R true q (spike s f)) C (corner t) =
      repWeight p q t s * f (flips s (rot true q (rot false p C))) := by
  rw [R, R, spike, mulVec_mulVec, mulVec_single, ← repWeight_eq]
  rfl

/-! ## Separation

A convenient sufficient condition: the smaller absolute radial
momenta are different on the two sides. This persists under phases,
exchange and mirrors.
-/

def small (C : Pr) : ℝ := min |rad C.1| |rad C.2|

@[simp] theorem small_phases (t C) : small (phases t C) = small C := by
  simp [small, phases, rad_phase]

@[simp] theorem small_flips (s C) : small (flips s C) = small C := by
  simp [small, flips]

@[simp] theorem small_swap (C : Pr) : small C.swap = small C := min_comm ..

theorem small_ne {X : Quad} (h : Good X) : small X.1 ≠ small X.2 := by
  have p (i j : Fin 4) (hn : i ≠ j) := (h.transverse hn).rad_ne
  rw [small, small, min_def, min_def]
  split <;> split
  · exact p 0 2 (by decide)
  · exact p 0 3 (by decide)
  · exact p 1 2 (by decide)
  · exact p 1 3 (by decide)

def Separated (f g : PairFn) : Prop :=
  ∀ C D, f C ≠ 0 → g D ≠ 0 → small C ≠ small D

def Away (F G : FibFn) : Prop := ∀ C, G C ≠ 0 → F C = 0

private theorem vanish_ch {r} (hf : ∀ C, small C = r → f C = 0)
    (C) (h : small C = r) : projectCh f C = 0 := by
  simp [projectCh, projectAs, twist, hf (phases _ _) ((small_phases _ C).trans h)]

private theorem vanish_proj {r} (hf : ∀ C, small C = r → f C = 0)
    (C) (h : small C = r) : project f C = 0 := by
  simp [project, symmetrize, exchange, vanish_ch hf _ h,
    vanish_ch hf _ ((small_swap C).trans h)]

private theorem vanish_lift {C} (hf : ∀ D, small D = small C → f D = 0) :
    liftPair f C = 0 := by
  have h (s) := vanish_proj hf _ (small_flips s C)
  funext i
  simp [liftPair, embed, h]

theorem Separated.away (h : Separated f g)
    (hv : ∀ C, (∀ D, small D = small C → g D = 0) → G C = 0) :
    Away (liftPair f) G := by
  intro C hn
  apply vanish_lift
  intro C' he
  by_contra hne
  apply hn
  exact hv C (fun D hd ↦ by_contra fun hD ↦ h C' D hne hD (he.trans hd.symm))

theorem Separated.lift (h : Separated f g) : Away (liftPair f) (liftPair g) :=
  h.away (fun _ ↦ vanish_lift)

def tipSpike (f : PairFn) : FibFn := spike noFlips (projectCh f)

theorem Separated.tip (h : Separated f g) : Away (liftPair f) (tipSpike g) :=
  h.away (fun C he ↦ by simp [tipSpike, spike, vanish_ch he C rfl])

theorem Away.ip_zero (h : Away F G) : ip G F = 0 := by
  have e (C) : star (G C) ⬝ᵥ F C = 0 := by
    by_cases hG : G C = 0
    · simp [hG]
    · simp [h C hG]
  simp [ip, e]

theorem Away.field (h : Away F G) (hF : Rapid F) (hG : Rapid G)
    (d r) : Away (gen d r F) G := by
  intro C hn
  have he : F =ᶠ[𝓝 C] 0 :=
    (hG.continuous.continuousAt.eventually_ne hn).mono h
  rw [gen_eq _ _ hF, he.fderiv_eq, h C hn]
  simp

theorem Away.cas [SchAPI] (h : Away F G) (hF : Rapid F) (hG : Rapid G)
    (d) : Away (Cas d F) G := by
  intro C hn
  have e (r) : genSq d r F C = 0 :=
    (h.field hF hG d r).field (rapid_gen _ _ hF) hG _ _ C hn
  simp [Cas, e]

/-! ## Cone density -/

def hinge (t : ℝ) (C : Pr) : Pr :=
  rot true (arc (-t) 0) (rot false (arc t 0) C)

def leaf (f g : PairFn) (t : ℝ) : ℂ :=
  (Real.cos (t/2) ^ 8 : ℝ) • ip2 g (f ∘ hinge t)

def leafDensity (f g : PairFn) (t : ℝ) : ℂ :=
  (8 / Real.sin t ^ 3 : ℝ) • leaf f g t

theorem hinge_add (t u C) : hinge (t+u) C = hinge u (hinge t C) := by
  simp only [hinge, neg_add, arc_add]
  rw [rot_comm_xy, rot_mul, rot_mul]

theorem hinge_pi (C) : hinge π C = flips (true,true) C := by
  rw [hinge, arc_neg]; exact rot_flipAll C

theorem hinge_back (t C) :
    hinge (π - t) C = flips (true,true) (hinge (-t) C) := by
  rw [sub_eq_add_neg, add_comm, hinge_add, hinge_pi]

section
variable [SchAPI]

omit [SchAPI] in
theorem R_comm_xy (p q F) : R false p (R true q F) = R true q (R false p F) :=
  R_comm _ false p q

theorem ip_hinge (t) (hF : Rapid F) (hG : Rapid G)
    (h : WeightZero F) (k : WeightZero G) :
    ip G (A false t (A true t F)) =
      ip G (R false (arc t 0) (R true (arc (-t) 0) F)) := by
  rw [k.ip_meridian (h.avg hF true t) hG (rapid_A _ _ hF) false t 0]
  rw [← A_neg, obs_A ((obs_ip hG).toRapObs.comp (op_R _ _)) _ _ hF]
  have e (p : S3) (r) :
      ip G (R false p (R true (arc (-t) r) F)) =
        ip G (R false p (R true (arc (-t) 0) F)) := by
    obtain ⟨a,b,E⟩ := exists_turn_of_height (show height (arc (-t) r) = height (arc (-t) 0)
      by rw [height_arc, height_arc])
    rw [E, R_mul, h, R_mul]
    conv_lhs => enter [1]; rw [← k true a]
    rw [R_comm_xy, ip_R_R]
  exact (integral_congr_ae (.of_forall (e _))).trans (by simp)

theorem spike_hinge (t) (hf : Rapid f) (hg : Rapid g)
    (h : Charged weights f) (k : Charged weights g) (s) :
    ip (spike noFlips g) (A false t (A true t (spike s f))) =
      if s = noFlips then leaf f g t else
      if s = (true,true) then leaf f g (π-t) else 0 := by
  have e (u) :
      ip (spike noFlips g) (A false u (A true u (spike s f))) =
        repWeight (arc u 0) (arc (-u) 0) noFlips s * ip2 g (f ∘ flips s ∘ hinge u) := by
    rw [ip_hinge _ (rapid_spike hf _) (rapid_spike hg _) (weight_spike h _) (weight_spike k _),
      ip_spike, ← ip2_smul_right]
    congr 1
    funext C
    rw [spike_element]
    rfl
  split
  · subst s
    rw [e, leaf, Complex.real_smul, Complex.ofReal_pow]
    change qa (arc (-t) 0) ^ 8 * ip2 g (f ∘ hinge t) = _
    rw [qa_arc, neg_div, Real.cos_neg]
  split
  · subst s
    rw [← A_neg true t, ← A_neg false t, e, leaf, Complex.real_smul, Complex.ofReal_pow,
      funext (hinge_back t), sub_div, Real.cos_pi_div_two_sub]
    change qb (arc (- -t) 0) ^ 8 * _ = _
    rw [neg_neg, qb_arc, cis_zero, mul_one]; rfl
  · rename_i h1 h2
    rw [e, repWeight, ite_eq_right, zero_mul]
    rcases s with ⟨_|_,_|_⟩
    · exact (h1 rfl).elim
    · decide
    · decide
    · exact (h2 rfl).elim

theorem rapid_tip (hf : Rapid f) : Rapid (tipSpike f) :=
  rapid_spike (rapid_projectCh hf) _

theorem Away.cone_density (h : Away F G) (hF : Rapid F) (hG : Rapid G) (t) :
    ip G (coneDensity t F) = (8 / Real.sin t ^ 3 : ℝ) • ip G (A false t (A true t F)) := by
  rw [obs_cone_density (obs_ip hG).toRapObs hF, h.ip_zero,
    (h.cas hF hG false).ip_zero, (h.cas hF hG true).ip_zero,
    add_zero, smul_zero, add_zero, sub_zero]

theorem tip_density (hf : Rapid f) (hg : Rapid g) (h : Separated f g) (t) :
    (2:ℝ) • ip (tipSpike g) (coneDensity t (liftPair f)) =
      leafDensity (project f) (projectCh g) t + leafDensity (project f) (projectCh g) (π-t) := by
  rw [h.tip.cone_density (rapid_lift hf) (rapid_tip hg)]
  have ho := (((obs_ip (rapid_tip hg)).toRapObs.comp (op_A false t)).comp (op_A true t))
  rw [liftPair, obs_embed ho (rapid_project hf)]
  simp only [tipSpike, spike_hinge t (rapid_project hf) (rapid_projectCh hg)
    (charged_project hf.continuous) (charged_projectCh hg.continuous)]
  rw [signs_sum]
  simp [noFlips, leafDensity, Real.sin_pi_sub]
  ring

omit [SchAPI] in
theorem integral_fold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ → E} (hk : IntervalIntegrable k volume 0 π) :
    ∫ t in (0:ℝ)..π/2, k t + k (π - t) = ∫ t in (0:ℝ)..π, k t := by
  have h₁ : IntervalIntegrable k volume 0 (π/2) := hk.mono_set (by
    apply Set.uIcc_subset_uIcc <;> rw [Set.uIcc_of_le Real.pi_pos.le] <;>
      constructor <;> rarith [Real.pi_pos])
  have h₂ : IntervalIntegrable k volume (π/2) π := hk.mono_set (by
    apply Set.uIcc_subset_uIcc <;> rw [Set.uIcc_of_le Real.pi_pos.le] <;>
      constructor <;> rarith [Real.pi_pos])
  have e : π - π/2 = π/2 := by rarith
  have h₃ := h₂.symm.comp_sub_left π
  rw [sub_self, e] at h₃
  rw [intervalIntegral.integral_add h₁ h₃, intervalIntegral.integral_comp_sub_left,
    sub_zero, e, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- Cone formula; with the `projectCh` (unsymmetrized) second argument.
The integrability premise can be checked at application. -/
theorem form_cone (hf : Rapid f) (hg : Rapid g) (h : Separated f g)
    (hi : IntervalIntegrable (leafDensity (project f) (projectCh g)) volume 0 π) :
    form coneOp f g = ∫ t in (0:ℝ)..π, leafDensity (project f) (projectCh g) t := by
  have hF := rapid_lift hf
  have ho := fixed_ip (admissible_cone.rapid hF) (admissible_cone.invariant hF (invariant_lift hf))
  rw [form, coneOp, compress, ip_spike_drop, ← ip_conj _ (spike _ g),
    ← ho.spike_ch hg, ip_conj]
  rw [← tipSpike, obs_cone (obs_ip (rapid_tip hg)).toRapObs hF, ← intervalIntegral.integral_smul,
    ← integral_fold hi]
  exact intervalIntegral.integral_congr fun t _ ↦ tip_density hf hg h t

/-! ## Isolating the axis -/

theorem map_Cas {T : FibOp} (hT : RapOp T) {d d'} (hF : Rapid F)
    (h : ∀ t, T (A d t F) = A d' t (T F)) :
    T (Cas d F) = Cas d' (T F) := by
  funext C
  rw [cas_eq ((rapObs_eval C).comp hT) _ hF, cas_eq (rapObs_eval C) _ (hT.rapid hF)]
  simp only [h]

theorem swap_rem (hF : Rapid F) (d t) :
    Swap (remainderOp d t F) = remainderOp (!d) t (Swap F) := by
  have ho := tame_Swap.toRapOp
  rw [remainderOp, remainderOp, ho.add ((rapid_A d t hF).sub hF) ((rapid_Cas d hF).smul _),
    ho.sub (rapid_A d t hF) hF, ho.smul _ (rapid_Cas _ hF), swap_A d t hF,
    map_Cas ho hF (fun u ↦ swap_A d u hF)]

theorem turn_Cas (hF : Rapid F) (d d' u) :
    R d' (turn u) (Cas d F) = Cas d (R d' (turn u) F) :=
  map_Cas (op_R ..) hF (fun t ↦ R_turn_A d d' u t hF)

theorem x_Cas (hF : Rapid F) (p) :
    R false p (Cas true F) = Cas true (R false p F) :=
  map_Cas (op_R ..) hF (fun t ↦ R_A true p t hF)

theorem WeightZero.cas (h : WeightZero F) (hF : Rapid F) (d) :
    WeightZero (Cas d F) :=
  fun d' u ↦ by rw [turn_Cas hF, h]

def axisProfile (F G : FibFn) (t : ℝ) : ℂ :=
  (2:ℝ) • ((Real.sin t ^ 2) • ip G (A false t (Cas true F))
    - (4:ℝ) • ip G (A false t F))

def axisDensity (F G : FibFn) (t : ℝ) : ℂ :=
  (Real.sin t ^ 3)⁻¹ • axisProfile F G t

theorem axis_density (hF : Rapid F) (hG : Rapid G)
    (h : Invariant F) (k : Invariant G) (ha : Away F G) (t) :
    axisDensity F G t = ip G (mainDensity t F) - ip G (coneDensity t F) := by
  have e : ip G (A true t (remainderOp false t F)) = ip G (A false t (remainderOp true t F)) := by
    rw [← ip_Swap_Swap, k.swap, swap_A _ _ (rapid_rem _ _ hF), swap_rem hF, h.swap]
    rfl
  have ho := (obs_ip hG).toRapObs
  have ho' := ho.comp (op_A false t)
  rw [obs_main_density ho hF, ha.cone_density hF hG, e, remainderOp,
    ho'.add ((rapid_A true t hF).sub hF) ((rapid_Cas true hF).smul _),
    ho'.sub (rapid_A _ _ hF) hF, ho'.smul _ (rapid_Cas _ hF)]
  unfold axisDensity axisProfile
  module

theorem axis_integral (hf : Rapid f) (hg : Rapid g) (ha : Separated f g) :
    Integrable (axisDensity (liftPair f) (liftPair g)) (volume.restrict (Set.Ioc 0 (π/2))) ∧
    (∫ t in Set.Ioc 0 (π/2), axisDensity (liftPair f) (liftPair g) t) =
      form mainOp f g - form coneOp f g := by
  have hF := rapid_lift hf
  have hG := rapid_lift hg
  have ho := (obs_ip hG).toRapObs
  have i₁ := ho.integrable (Vanish.main.integral hF)
  have i₂ := ho.integrable (Vanish.cone.integral hF)
  rw [funext (axis_density hF hG (invariant_lift hf) (invariant_lift hg) ha.lift)]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, mainOp, coneOp, admissible_main.form_eq hf hg,
      admissible_cone.form_eq hf hg, obs_main ho hF, obs_cone ho hF]
  simp only [intervalIntegral.integral_of_le (show 0 ≤ π/2 by positivity)]

theorem continuous_profile (hF : Rapid F) (hG : Rapid G)
    (h : WeightZero F) (k : WeightZero G) : Continuous (axisProfile F G) :=
  (continuous_const (y := (2:ℝ))).smul
    (((Real.continuous_sin.pow 2).smul
      (k.ip_smooth (h.cas hF true) hG (rapid_Cas _ hF) false).continuous).sub
        ((continuous_const (y := (4:ℝ))).smul (k.ip_smooth h hG hF false).continuous))

end

/-! ## Haar average

The circle direction is parametrized by an angle as before.
-/

abbrev Gate := ℝ × S3

namespace Gate

def haar : Measure Gate := angle.prod prob3

instance : IsProbabilityMeasure haar :=
  inferInstanceAs (IsProbabilityMeasure (angle.prod prob3))

theorem aeCompact : AECompact haar :=
  aeCompact_angle.prod ⟨Set.univ, isCompact_univ, .of_forall (fun _ ↦ Set.mem_univ _)⟩

def mul (x y : Gate) : Gate := (x.1 + y.1, x.2 * y.2)

local instance : SeparatelyContinuousMul S3 where
  continuous_const_mul {p} := continuous_induced_rng.mpr
    ((leftQ p.1).continuous_of_finiteDimensional.comp continuous_subtype_val)
  continuous_mul_const {p} := continuous_induced_rng.mpr
    ((rightQ p.1).continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem continuous_left (x) : Continuous (mul x) :=
  (continuous_const.add continuous_fst).prodMk (continuous_snd.const_mul _)

theorem continuous_right (x) : Continuous (fun y ↦ mul y x) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.mul_const _)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : Gate → E}

theorem integral (h : Continuous k) :
    (∫ x, k x ∂haar) = ∫ t, ∫ p, k (t,p) ∂prob3 ∂angle :=
  integral_prod _ (aeCompact.integrable h)

private theorem shift (hk : ∀ t p, k (t + 2*π, p) = k (t,p)) (u) :
    (∫ t, ∫ p, k (t + u,p) ∂prob3 ∂angle) = ∫ t, ∫ p, k (t,p) ∂prob3 ∂angle :=
  integral_angle_add (f := fun t ↦ ∫ p, k (t,p) ∂prob3)
    (fun t ↦ integral_congr_ae (.of_forall (hk t))) u

theorem integral_left (h : Continuous k) (hk : ∀ t p, k (t + 2*π, p) = k (t,p)) (x) :
    (∫ y, k (mul x y) ∂haar) = ∫ y, k y ∂haar := by
  rw [integral (h.comp' (continuous_left x)), integral h, ← shift hk x.1]
  apply integral_congr_ae (.of_forall (fun t ↦ ?_))
  rw [add_comm t x.1]
  exact (S3.prob_mp_mul_left x.2).integral_comp (Homeomorph.mulLeft _).measurableEmbedding
    (fun p ↦ k (x.1+t,p))

theorem integral_right (h : Continuous k) (hk : ∀ t p, k (t + 2*π, p) = k (t,p)) (x) :
    (∫ y, k (mul y x) ∂haar) = ∫ y, k y ∂haar := by
  rw [integral (h.comp' (continuous_right x)), integral h, ← shift hk x.1]
  exact integral_congr_ae (.of_forall fun t ↦
    (S3.prob_mp_mul_right x.2).integral_comp (Homeomorph.mulRight _).measurableEmbedding
      (fun p ↦ k (t+x.1,p)))

end

end Gate

theorem continuous_height : Continuous height := by
  have h : Continuous (fun p : S3 ↦ qmat p.1) :=
    lin_qmat.continuous.comp continuous_subtype_val
  exact ((h.matrix_elem 0 0).norm.pow 2).sub ((h.matrix_elem 0 1).norm.pow 2)

theorem height_turn_mul (a p) : height (turn a * p) = height p := by
  simp -proj [height, qa_mul, qb_mul]

theorem height_mul_turn (a p) : height (p * turn a) = height p := by
  simp -proj [height, qa_mul, qb_mul]

theorem height_j_mul (p) : height (j * p) = -height p := by
  simp -proj [height, qa_mul, qb_mul]

theorem height_mul_j (p) : height (p * j) = -height p := by
  simp -proj [height, qa_mul, qb_mul]

theorem turn_period (a) : turn (a + 2*π) = turn a :=
  quat_ext (by simp -proj [cis_add]) (by simp -proj)

namespace Gate

def z (x : Gate) : ℝ := 1 - height x.2 ^ 2

def play (x : Gate) (F : FibFn) : FibFn :=
  R false x.2 (R true (turn x.1) F)

def pass (w : ℝ → ℝ) (x : Gate) (F : FibFn) : FibFn :=
  (2 * w (z x)) • (z x • play x (Cas true F) - (4:ℝ) • play x F)

def filterOp (w : ℝ → ℝ) (F : FibFn) : FibFn :=
  fun C ↦ ∫ x, pass w x F C ∂haar

theorem play_mul (x y F) : play (mul x y) F = play x (play y F) := by
  change R false (x.2 * y.2) (R true (turn (x.1 + y.1)) F) = _
  rw [turn_add, R_mul, R_mul, R_comm_xy y.2]
  rfl

theorem ip_play (x F G) : ip (play x F) (play x G) = ip F G := by
  unfold play
  rw [ip_R_R, ip_R_R]

theorem continuous_z : Continuous z :=
  continuous_const.sub ((continuous_height.comp continuous_snd).pow 2)

theorem z_mem (x) : z x ∈ Set.Icc 0 1 := by
  have h := height_mem x.2
  unfold z
  exact ⟨by rarith [(h.1) * (h.2)], sub_le_self _ (sq_nonneg _)⟩

theorem play_period (t p F) : play (t+2*π,p) F = play (t,p) F := by
  simp [play, turn_period]

theorem pass_period (t p w F) : pass w (t+2*π,p) F = pass w (t,p) F := by
  rw [pass, pass, play_period, play_period]
  rfl

theorem continuous_play (hF : Continuous F) (C) :
    Continuous (fun x ↦ play x F C) := by
  simp only [play, R, rot_turn_y]
  have hr : Continuous (fun x : Gate ↦ phases (x.1,x.1) (rot false x.2 C)) :=
    (contDiff_phases (n := ∞)).continuous.comp
      ((continuous_fst.prodMk continuous_fst).prodMk ((continuous_rot ..).comp continuous_snd))
  exact ((continuous_rep false).comp continuous_snd).matrix_mulVec
    (((continuous_rep true).comp (continuous_turn.comp continuous_fst)).matrix_mulVec
      (hF.comp hr))

private theorem wt {l} {S : Gate → FibOp} (h : UTame l S) {w : ℝ → ℝ}
    (hw : Continuous w) : UTame l (fun x F ↦ w (z x) • S x F) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  refine (h.op_smul_bdd (C := C) (a := fun x ↦ ↑(w (z x))) (fun x ↦ ?_)).congr ?_
  · simpa using hC _ (z_mem x)
  · intro x F _
    rw [Complex.coe_smul]

variable [SchAPI] {w : ℝ → ℝ}

theorem tame_play : UTame 0 play := by
  have h := ((uTame_R false).pre (fun x : Gate ↦ x.2)).comp ((uTame_R true).pre (fun x : Gate ↦ turn x.1))
  exact h

theorem rapid_play (x) (hF : Rapid F) : Rapid (play x F) :=
  tame_play.rapid _ hF

theorem op_play (x) : RapOp (play x) := (tame_play.op x).toRapOp

theorem continuous_pass (hw : Continuous w) (hF : Rapid F) (C) :
    Continuous (fun x ↦ pass w x F C) := by
  have h := continuous_play (rapid_Cas true hF).continuous C
  simp only [pass, Pi.smul_apply, Pi.sub_apply]
  exact ((continuous_const (y := (2:ℝ))).mul (hw.comp continuous_z)).smul
    ((continuous_z.smul h).sub ((continuous_const (y := (4:ℝ))).smul (continuous_play hF.continuous C)))

theorem tame_pass (hw : Continuous w) : UTame 4 (pass w) := by
  have h := tame_play.comp (tame_Cas true).const
  have h' := (wt h continuous_id).op_sub (wt (tame_play.mono (by decide : 0 ≤ 4))
    (continuous_const (y := (4:ℝ))))
  have hf := wt h' ((continuous_const (y := (2:ℝ))).mul hw)
  exact hf

theorem rapInt_pass (hw : Continuous w) (hF : Rapid F) :
    RapInt (fun x ↦ pass w x F) haar :=
  (tame_pass hw).rapInt hF (fun C ↦ (continuous_pass hw hF C).aestronglyMeasurable)

theorem tame_filter (hw : Continuous w) : TameOp 4 (filterOp w) :=
  (tame_pass hw).integral (fun _ hF C ↦ (continuous_pass hw hF C).aestronglyMeasurable)

theorem play_cas (x) (hF : Rapid F) :
    play x (Cas true F) = Cas true (play x F) := by
  rw [play, turn_Cas hF, x_Cas (rapid_R _ _ hF)]
  rfl

structure Stabilizes (x : Gate) : Prop where
  left (y) : z (mul x y) = z y
  right (y) : z (mul y x) = z y

omit [SchAPI] in
theorem turn_gate (d u) : ∃ x, Stabilizes x ∧ play x = R d (turn u) := by
  cases d
  · refine ⟨(0, turn u), ⟨fun y ↦ ?_, fun y ↦ ?_⟩, ?_⟩
    · simp only [mul,z]; rw [height_turn_mul]
    · simp only [mul,z]; rw [height_mul_turn]
    · funext F; simp [play]
  · refine ⟨(u,1), ⟨fun y ↦ ?_, fun y ↦ ?_⟩, ?_⟩
    · simp only [mul,z]; rw [one_mul]
    · simp only [mul,z]; rw [mul_one]
    · funext F; simp [play]

omit [SchAPI] in
theorem weyl_gate : ∃ x, Stabilizes x ∧ play x = R false j := by
  refine ⟨(0, j), ⟨fun y ↦ ?_, fun y ↦ ?_⟩, ?_⟩
  · simp only [mul,z]; rw [height_j_mul, neg_sq]
  · simp only [mul,z]; rw [height_mul_j, neg_sq]
  · funext F; simp [play]

theorem filter_right (hw : Continuous w) (hF : Rapid F) {x} (hx : Stabilizes x) :
    filterOp w (play x F) = filterOp w F := by
  funext C
  rw [filterOp, filterOp, ← integral_right (continuous_pass hw hF C)
    (fun t p ↦ congrFun (pass_period t p w F) C) x]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change pass w y (play x F) C = pass w (mul y x) F C
  unfold pass
  rw [hx.right, play_mul, play_mul, play_cas x hF]

theorem play_pass (hF : Rapid F) {x} (hx : Stabilizes x) (y) :
    play x (pass w y F) = pass w (mul x y) F := by
  have o := op_play x
  have h₁ := rapid_play y (rapid_Cas true hF)
  have h₂ := rapid_play y hF
  rw [pass, pass, hx.left, play_mul, play_mul, o.smul _ ((h₁.smul _).sub (h₂.smul _)),
    o.sub (h₁.smul _) (h₂.smul _), o.smul _ h₁, o.smul _ h₂]

theorem filter_left (hw : Continuous w) (hF : Rapid F) {x} (hx : Stabilizes x) :
    play x (filterOp w F) = filterOp w F := by
  funext C
  unfold filterOp
  rw [((rapObs_eval C).comp (op_play x)).integral (rapInt_pass hw hF)]
  simp_rw [play_pass hF hx]
  exact integral_left (continuous_pass hw hF C) (fun t p ↦ congrFun (pass_period t p w F) C) x

omit [SchAPI] in
theorem bi_of_play {o : FibFn → ℂ} (ho : RapObs o)
    (hp : ∀ ⦃F⦄, Rapid F → ∀ ⦃x⦄, Stabilizes x → o (play x F) = o F) :
    BiFixed o where
  toRapObs := ho
  turn_fixed F hF d u := by
    obtain ⟨x,hx,e⟩ := turn_gate d u
    rw [← e, hp hF hx]
  weyl_fixed F hF := by
    obtain ⟨x,hx,e⟩ := weyl_gate
    rw [← e, hp hF hx]

theorem bi_right (hw : Continuous w) (hG : Rapid G) :
    BiFixed (fun F ↦ ip G (filterOp w F)) :=
  bi_of_play ((obs_ip hG).toRapObs.comp (tame_filter hw).toRapOp)
    (fun _ hF _ hx ↦ congrArg (ip G) (filter_right hw hF hx))

theorem bi_left (hw : Continuous w) (hF : Rapid F) :
    BiFixed (fun G ↦ ip G (filterOp w F)) :=
  bi_of_play (obs_ip' ((tame_filter hw).rapid hF))
    (fun G _ x hx ↦ by simpa only [filter_left hw hF hx] using ip_play x G (filterOp w F))

theorem ip_filter (hw : Continuous w) (hF : Rapid F) (hG : Rapid G) :
    ip G (filterOp w F) = ∫ x, ip G (pass w x F) ∂haar :=
  (obs_ip hG).toRapObs.integral (rapInt_pass hw hF)

def bill (w : ℝ → ℝ) (f g : PairFn) (s : Branch) : ℂ :=
  ∫ x, ip (spike s.2 g) (pass w x (spike s.1 f)) ∂haar

theorem bills (hw : Continuous w) (hf : Rapid f) (hg : Rapid g) :
    ip (liftPair g) (filterOp w (liftPair f)) =
      (4:ℝ)⁻¹ • ∑ s, bill w f g s := by
  have h := bi_right hw (rapid_lift hg)
  rw [h.lift_eq hf, obs_embed h.toRapObs hf]
  have e (s) : ip (liftPair g) (filterOp w (spike s f)) =
      (2:ℝ)⁻¹ • ∑ t, bill w f g (s,t) := by
    have o := bi_left hw (rapid_spike hf s)
    rw [o.lift_eq hg, obs_embed o.toRapObs hg]
    simp only [ip_filter hw (rapid_spike hf _) (rapid_spike hg _)]
    rfl
  simp only [e, ← Finset.smul_sum]
  rw [smul_smul, Fintype.sum_prod_type (bill w f g), show (2:ℝ)⁻¹ * 2⁻¹ = 4⁻¹ by norm_num]

end Gate

/-! ## Height integration -/

private def poleAxis (i : Fin 3) : S2 := ⟨Pi.single i 1, by simp⟩

private theorem height_rotate (p : S3) :
    (S2.rotate p (poleAxis 0)).1 0 = height p := by
  change (S3.rotate p *ᵥ Pi.single 0 1) 0 = _
  rw [S3.rotate_mulVec, S3.adj, S3.val_inv, height, qa, qb, qmat_eq]
  rw [mulQ, mulQ, conjQ]
  simp [Complex.sq_norm, Complex.normSq_apply, cross3, mat2]
  rarith

theorem height_mp :
    MeasurePreserving height prob3 (ENNReal.ofReal (1/2) • volume.restrict (Set.Ioo (-1) 1)) := by
  obtain ⟨q,hq⟩ := S2.exists_rotate (poleAxis 0) (poleAxis 2)
  have e (v) : (S2.rotate q v).1 2 = v.1 0 := by
    have h : (S2.rotate q v).1 ⬝ᵥ (S2.rotate q (poleAxis 0)).1 = v.1 ⬝ᵥ (poleAxis 0).1 :=
      S3.rotate_dot ..
    rw [hq] at h
    simpa [poleAxis] using h
  convert S2.prob_mp_height.comp ((S2.prob_mp_rotate q).comp (S2.prob_mp_spin (poleAxis 0))) using 1
  funext p
  exact ((e (S2.rotate p (poleAxis 0))).trans (height_rotate p)).symm

namespace Gate

def polarAngle (x : Gate) : ℝ := Real.arccos |height x.2|

theorem integral_angle {k : ℝ → ℂ} (hk : Continuous k) :
    (∫ x, k (polarAngle x) ∂haar) =
      ∫ t in (0:ℝ)..π/2, Real.sin t • k t := by
  let g (u : ℝ) := k (Real.arccos |u|)
  have hg : Continuous g := hk.comp (Real.continuous_arccos.comp continuous_id.abs)
  have eh : (∫ p, g (height p) ∂prob3) = ∫ u in (0:ℝ)..1, g u := by
    rw [← integral_map height_mp.measurable.aemeasurable hg.aestronglyMeasurable,
      height_mp.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)]
    have e : (∫ u in (-1:ℝ)..0, g u) = ∫ u in (0:ℝ)..1, g u := by
      simpa [g] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) g).symm
    rw [e]
    module
  change (∫ x, g (height x.2) ∂haar) = _
  rw [integral (hg.comp' (continuous_height.comp' continuous_snd))]
  simp only [eh, integral_const, probReal_univ, one_smul]
  have e := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := π/2)
    (f' := fun t ↦ -Real.sin t) (fun t _ ↦ Real.hasDerivAt_cos t)
    Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero, Real.cos_pi_div_two] at e
  rw [intervalIntegral.integral_symm, ← e, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by positivity : 0 ≤ π/2)] at ht
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by rarith [ht.1, Real.pi_pos]) ht.2
  simp only [neg_smul, neg_neg, Function.comp_apply, g, abs_of_nonneg hc,
    Real.arccos_cos ht.1 (by rarith [ht.2, Real.pi_pos])]

theorem angle_cos (x) : Real.cos (polarAngle x) = |height x.2| :=
  Real.cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (abs_nonneg _))
    (abs_le.mpr (height_mem _))

theorem z_angle (x) : z x = Real.sin (polarAngle x) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (polarAngle x)
  rw [angle_cos, sq_abs] at h
  unfold z; rarith [h]

variable [SchAPI] {w : ℝ → ℝ}

theorem play_angle (hF : Rapid F) (hG : Rapid G)
    (h : WeightZero F) (k : Invariant G) (x : Gate) :
    ip G (play x F) = ip G (A false (polarAngle x) F) := by
  rw [play, h, k.weight.ip_meridian h hG hF _ _ 0]
  rcases le_total 0 (height x.2) with hn|hn
  · exact k.weight.ip_R_of_height h _ (by rw [height_arc, angle_cos, abs_of_nonneg hn])
  · rw [← ip_R_R false j, k.weyl, ← R_mul]
    exact k.weight.ip_R_of_height h _
      (by rw [height_arc, angle_cos, abs_of_nonpos hn, height_j_mul])

theorem pass_angle (hF : Rapid F) (hG : Rapid G)
    (h : WeightZero F) (k : Invariant G) (x : Gate) :
    ip G (pass w x F) = w (Real.sin (polarAngle x) ^ 2) • axisProfile F G (polarAngle x) := by
  have o := (obs_ip hG).toRapObs
  have h₁ := rapid_play x (rapid_Cas true hF)
  have h₂ := rapid_play x hF
  rw [pass, o.smul _ ((h₁.smul _).sub (h₂.smul _)), o.sub (h₁.smul _) (h₂.smul _),
    o.smul _ h₁, o.smul _ h₂, play_angle hF hG h k,
    play_angle (rapid_Cas true hF) hG (h.cas hF true) k, z_angle,
    axisProfile, smul_smul, mul_comm _ (2:ℝ)]

theorem filter_density (hw : Continuous w) (hF : Rapid F) (hG : Rapid G)
    (h : WeightZero F) (k : Invariant G) :
    ip G (filterOp w F) = ∫ t in Set.Ioc 0 (π/2),
      (Real.sin t ^ 4 * w (Real.sin t ^ 2)) • axisDensity F G t := by
  rw [ip_filter hw hF hG]
  simp_rw [pass_angle hF hG h k]
  have hc : Continuous (fun t ↦ w (Real.sin t ^ 2) • axisProfile F G t) :=
    (hw.comp (Real.continuous_sin.pow _)).smul (continuous_profile hF hG h k.weight)
  rw [integral_angle hc, intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2)]
  apply integral_congr_ae (.of_forall _)
  intro t
  simp only [axisDensity, smul_smul]
  congr 1
  by_cases hz : Real.sin t = 0
  · simp [hz]
  · field_simp

end Gate

/-! ## Off-forward axis formula -/

def cap (n : ℕ) (z : ℝ) : ℝ := (max z (1 / (n + 1 : ℝ)))⁻¹ ^ 2

theorem continuous_cap (n) : Continuous (cap n) :=
  ((continuous_id.max continuous_const).inv₀
    (fun _ ↦ (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne')).pow 2

theorem cap_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ≥ δ, cap n z = z⁻¹ ^ 2 := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
  exact fun z hz ↦ by rw [cap, max_eq_left (hn.le.trans hz)]

theorem cap_bound (n) (x : ℝ) : ‖x^4 * cap n (x^2)‖ ≤ 1 := by
  rw [cap, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_pow, ← div_eq_mul_inv, div_le_one (by positivity),
    show x^4 = (x^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_max_left ..) _

private theorem cap_lim (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n ↦ x^4 * cap n (x^2)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [cap_eventually (sq_pos_of_ne_zero hx)] with n hn
  rw [hn _ le_rfl]; field_simp

/-- Axis formula in the form directly convenient for comparison. The Haar
average uses the cutoff `cap n` for `sin⁻⁴`. In applications it actually
gives a stabilized value (for `n` large, each branch). The projection to
phase charges and symmetric pairs is automatic; the spikes here are raw. -/
theorem axis_limit [SchAPI] (hf : Rapid f) (hg : Rapid g) (ha : Separated f g) :
    Tendsto (fun n ↦ (4:ℝ)⁻¹ • ∑ s, Gate.bill (cap n) f g s)
      atTop (𝓝 (form mainOp f g - form coneOp f g)) := by
  obtain ⟨hi, e⟩ := axis_integral hf hg ha
  rw [← e]
  simp_rw [← Gate.bills (continuous_cap _) hf hg,
    Gate.filter_density (continuous_cap _) (rapid_lift hf) (rapid_lift hg)
      (invariant_lift hf).weight (invariant_lift hg)]
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hi.norm
    (fun n ↦ .of_forall fun t ↦ ?_) ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht ↦ ?_))
  · exact ((Real.continuous_sin.pow 4).mul
      ((continuous_cap n).comp (Real.continuous_sin.pow 2))).aestronglyMeasurable.smul
        hi.aestronglyMeasurable
  · exact (norm_smul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (cap_bound n _))
  · have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 (by rarith [ht.2, Real.pi_pos])
    simpa only [one_smul] using
      (cap_lim _ hp.ne').smul_const (axisDensity (liftPair f) (liftPair g) t)

/-! ## Removing the last fiber indices

Work through `Cas` (in `Gate.pass`) by second jets. At the two
opposite corners of the active spin block there is no first-order
coupling and the diagonal second derivative receives the term from
`cos^8`. All the remaining derivatives act on the argument (mixing
the incoming columns); we express the result as a scalar operator on
`Quad` acting through `tile`.
-/

namespace Gate

private structure Jet (u : ℝ → ℂ) (a b : ℂ) : Prop where
  diff : Differentiable ℝ u
  one : HasDerivAt u a 0
  two : HasDerivAt (deriv u) b 0

private theorem jet_const (c) : Jet (fun _ ↦ c) 0 0 :=
  ⟨differentiable_const _, hasDerivAt_const _ _, by simp [hasDerivAt_const]⟩

namespace Jet

variable {u v : ℝ → ℂ} {a b c d : ℂ}

private theorem of {u' : ℝ → ℂ} (h : ∀ t, HasDerivAt u (u' t) t)
    (h₂ : HasDerivAt u' b 0) (e : u' 0 = a) :
    Jet u a b :=
  ⟨fun t ↦ (h t).differentiableAt, e ▸ h 0,
    (funext (fun t ↦ (h t).deriv)).symm ▸ h₂⟩

private theorem second (h : Jet u a b) : iteratedDeriv 2 u 0 = b := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h.two.deriv

private theorem mul (h : Jet u a b) (k : Jet v c d) :
    Jet (fun t ↦ u t * v t) (a * v 0 + u 0 * c) (b * v 0 + 2*a*c + u 0 * d) := by
  refine of (u' := fun t ↦ deriv u t * v t + u t * deriv v t)
    (fun t ↦ (h.diff t).hasDerivAt.mul (k.diff t).hasDerivAt) ?_ ?_
  · convert! (h.two.mul k.one).add (h.one.mul k.two) using 1
    rw [h.one.deriv, k.one.deriv]
    ring
  · rw [h.one.deriv, k.one.deriv]

private theorem sq (h : Jet u a b) :
    Jet (fun t ↦ u t ^ 2) (2*a*u 0) (2*(a^2 + b*u 0)) := by
  simp only [pow_two]
  convert h.mul h using 1 <;> ring

private theorem eight (h : Jet u a (-u 0 / 4)) (e : a = 0 ∨ u 0 = 0) :
    Jet (fun t ↦ u t ^ 8) 0 (-2 * u 0 ^ 8) := by
  have h' := h.sq.sq.sq
  simp only [← pow_mul] at h'
  convert h' using 1 <;> rcases e with e|e <;> rw [e] <;> ring

end Jet

private theorem d_half (t : ℝ) : HasDerivAt (fun t ↦ t/2) (1/2) t :=
  (hasDerivAt_id' t).div_const _

private theorem jet_cos : Jet (fun t ↦ Real.cos (t/2)) 0 (-Real.cos (0/2) / 4) := by
  refine Jet.of (u' := fun t ↦ ((-Real.sin (t/2)*(1/2) : ℝ) : ℂ))
    (fun t ↦ (d_half t).cos.ofReal_comp) ?_ (by simp)
  convert! ((d_half 0).sin.neg.mul_const (1/2)).ofReal_comp using 1
  push_cast; ring

private theorem jet_sin : Jet (fun t ↦ Real.sin (t/2)) (1/2) (-Real.sin (0/2) / 4) := by
  refine Jet.of (u' := fun t ↦ ((Real.cos (t/2)*(1/2) : ℝ) : ℂ))
    (fun t ↦ (d_half t).sin.ofReal_comp) ?_ (by simp)
  convert! ((d_half 0).cos.mul_const (1/2)).ofReal_comp using 1
  push_cast; ring

private def FlatEight (u : ℝ → ℂ) : Prop :=
  Jet (fun t ↦ u t ^ 8) 0 (-2 * u 0 ^ 8)

private theorem FlatEight.mul {u} (h : FlatEight u) (c : ℂ) :
    FlatEight (fun t ↦ c * u t) := by
  unfold FlatEight at *
  simp only [mul_pow]
  convert (jet_const (c^8)).mul h using 1 <;> ring

private theorem flat_arc (r) (i j) :
    FlatEight (fun t ↦ qmat (arc t r).1 i j) := by
  have hc : FlatEight (fun t ↦ Real.cos (t/2)) := jet_cos.eight (.inl rfl)
  have hs : FlatEight (fun t ↦ Real.sin (t/2)) :=
    jet_sin.eight (.inr (by simp))
  simp only [qmat_ab, qa_arc, qb_arc, map_mul, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j
  · exact hc
  · convert hs.mul (cis r) using 1
    funext t
    exact mul_comm _ _
  · convert hs.mul (-conj (cis r)) using 1
    funext t
    rw [mul_comm (-_), mul_neg]
    rfl
  · exact hc

private theorem flat_turn_arc (a r) (i j) :
    FlatEight (fun t ↦ qmat (turn a * arc t r).1 i j) := by
  have e (p : S3) : qmat (turn a * p).1 i j =
      arr2 (cis a) (cis (-a)) i * qmat p.1 i j := by
    rw [S3.val_mul, qmat_mulQ, qmat_turn, diagonal_mul]
  rw [funext (fun t ↦ e (arc t r))]
  exact (flat_arc r i j).mul _

def spinOffset (s : Signs) : ℂ := if sector s then 0 else 1

def entry (x : Gate) (s : Branch) : ℂ :=
  repWeight x.2 (turn x.1) s.2 s.1

private theorem jet_rep (x : Gate) (s : Branch) (r) :
    Jet (fun t ↦ repWeight x.2 (turn x.1 * arc t r) s.2 s.1)
      0 (-2 * spinOffset s.1 * entry x s) := by
  unfold entry spinOffset repWeight
  split
  · rename_i e
    rw [← e]
    split
    · rw [mul_zero, zero_mul]
      exact jet_const _
    · rw [mul_one]
      have h := flat_turn_arc x.1 r (pole s.2) (pole s.1)
      unfold FlatEight at h
      simp only [arc_zero, mul_one] at h
      exact h
  · rw [mul_zero]
    exact jet_const _

def visit (x : Gate) (C : Pr) : Quad :=
  (rot true (turn x.1) (rot false x.2 C), C)

def orbit (r : ℝ) (X : Quad) (t : ℝ) : Quad :=
  (rot true (arc t r) X.1, X.2)

def swing (r : ℝ) (X : Quad) : Quad := (field true r X.1, 0)

def step (r : ℝ) (φ : Quad → ℂ) (X : Quad) : ℂ :=
  fderiv ℝ φ X (swing r X)

def lap (φ : Quad → ℂ) : Quad → ℂ :=
  (4:ℝ) • (step 0 (step 0 φ) + step (π/2) (step (π/2) φ))

theorem lin_swing (r) : Lin (swing r) :=
  ((lin_field true r).comp Lin.fst).prod ⟨fun _ _ ↦ (add_zero _).symm,
    fun _ _ ↦ (smul_zero _).symm⟩

@[simp] theorem orbit_zero (r X) : orbit r X 0 = X := by simp [orbit]

theorem deriv_orbit_zero (r X) : HasDerivAt (orbit r X) (swing r X) 0 :=
  (deriv_rot ..).prodMk (hasDerivAt_const ..)

theorem deriv_orbit (r X t) : HasDerivAt (orbit r X) (swing r (orbit r X t)) t := by
  have h : HasDerivAt (orbit r (orbit r X t)) (swing r (orbit r X t)) (t - t) :=
    sub_self t ▸ deriv_orbit_zero r (orbit r X t)
  have e (u) : orbit r (orbit r X t) (u - t) = orbit r X u := by
    simp only [orbit]
    rw [← rot_mul, ← arc_add, add_sub_cancel]
  simpa only [Function.comp_def, e, one_smul] using
    h.scomp (h := fun u ↦ u - t) t ((hasDerivAt_id' t).sub_const t)

variable {φ : Quad → ℂ}

theorem smooth_step (h : ContDiff ℝ ∞ φ) (r) : ContDiff ℝ ∞ (step r φ) :=
  (h.fderiv_right (by simp)).clm_apply (lin_swing r).contDiff

theorem deriv_orbit_read (h : ContDiff ℝ ∞ φ) (r X t) :
    HasDerivAt (φ ∘ orbit r X) (step r φ (orbit r X t)) t :=
  ((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ (deriv_orbit ..)

private theorem jet_orbit (h : ContDiff ℝ ∞ φ) (r X) :
    Jet (φ ∘ orbit r X) (step r φ X) (step r (step r φ) X) := by
  refine Jet.of (u' := step r φ ∘ orbit r X)
    (deriv_orbit_read h r X) ?_ (by rw [Function.comp_apply, orbit_zero])
  simpa only [orbit_zero] using deriv_orbit_read (smooth_step h r) r X 0

/-- Spike of the second slot observed in the integrand. -/
def readout (s : Branch) (g : PairFn) (D : Pr) (F : FibFn) : ℂ :=
  conj (g (flips s.2 D)) * F D (corner s.2)

theorem obs_readout (s g D) : CRapObs (readout s g D) :=
  ((cRapObs_eval D).comp (tame_coord (corner s.2)).toCRapOp).op_smul _

theorem ip_readout (s : Branch) (g F) :
    ip (spike s.2 g) F = ∫ D, readout s g D F := by
  simp [ip, dotProduct, spike_apply, apply_ite (conj : ℂ → ℂ), ite_mul, readout]

theorem ray_readout (s : Branch) (x D r t)
    (hφ : φ = tile f g ∘ quadFlips s) :
    readout s g D (play x (R true (arc t r) (spike s.1 f))) =
      repWeight x.2 (turn x.1 * arc t r) s.2 s.1 * φ (orbit r (visit x D) t) := by
  rw [hφ, readout, play, ← R_mul, spike_element, rot_mul, Function.comp_apply]
  unfold orbit visit tile quadFlips
  simp only
  ring

theorem play_readout (s : Branch) (x D)
    (hφ : φ = tile f g ∘ quadFlips s) :
    readout s g D (play x (spike s.1 f)) = entry x s * φ (visit x D) := by
  have h := ray_readout s x D 0 0 hφ
  rw [arc_zero, mul_one, R_one, orbit_zero] at h
  exact h

variable [SchAPI]

theorem genSq_readout (s : Branch) (x D r)
    (hf : Rapid f) (hc : ContDiff ℝ ∞ φ)
    (hφ : φ = tile f g ∘ quadFlips s) :
    readout s g D (play x (genSq true r (spike s.1 f))) =
      entry x s * (step r (step r φ) (visit x D) -
        2 * spinOffset s.1 * φ (visit x D)) := by
  have ho := (obs_readout s g D).toRapObs.comp (op_play x)
  have hj := congrFun (second_arc ho true r (rapid_spike hf s.1)) 0
  simp only [ray_readout s x D r _ hφ, arc_zero, R_one] at hj
  refine hj.symm.trans (((jet_rep x s r).mul (jet_orbit hc r (visit x D))).second.trans ?_)
  rw [Function.comp_apply, orbit_zero, arc_zero, mul_one, entry]
  ring

theorem cas_readout (s : Branch) (x D)
    (hf : Rapid f) (hc : ContDiff ℝ ∞ φ)
    (hφ : φ = tile f g ∘ quadFlips s) :
    readout s g D (play x (Cas true (spike s.1 f))) =
      entry x s * (4 * spinOffset s.1 * φ (visit x D) - lap φ (visit x D) / 4) := by
  have ho := (obs_readout s g D).toRapObs.comp (op_play x)
  have hr (r) := (tame_genSq true r).rapid (rapid_spike hf s.1)
  rw [Cas, ho.neg ((hr _).add (hr _)), ho.add (hr _) (hr _),
    genSq_readout s x D _ hf hc hφ, genSq_readout s x D _ hf hc hφ]
  rw [lap, Pi.smul_apply, Pi.add_apply, Complex.real_smul, Complex.ofReal_ofNat]
  ring

/-- The angular kernel, now entirely scalar with all derivatives
displayed. `w` takes the place of the singular weight `1/z²`. -/
theorem pass_readout (s : Branch) (w x D)
    (hf : Rapid f) (hc : ContDiff ℝ ∞ φ)
    (hφ : φ = tile f g ∘ quadFlips s) :
    readout s g D (pass w x (spike s.1 f)) =
      -(w (z x) : ℂ) / 2 * entry x s * (z x * lap φ (visit x D) +
        (16 - 16 * z x * spinOffset s.1) * φ (visit x D)) := by
  have ho := (obs_readout s g D).toRapObs
  have hF := rapid_spike hf s.1
  have h₁ := rapid_play x (rapid_Cas true hF)
  have h₂ := rapid_play x hF
  rw [pass, ho.smul _ ((h₁.smul _).sub (h₂.smul _)), ho.sub (h₁.smul _) (h₂.smul _),
    ho.smul _ h₁, ho.smul _ h₂, cas_readout s x D hf hc hφ, play_readout s x D hφ]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end Gate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec
