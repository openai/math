module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc.Physical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc

open scoped Names

open_stabilization_methods

/-!
# Quartic devices: smooth densities by rotation averaging

Part of the K6 calculation.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Filter MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini
open SmoothBranching.Stab.Laser.Quart.Calc.Channel hiding volume
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff Topology

/-! ## Moderation on limited inputs -/

section
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {b : Budget}

structure Modest (b : Budget) (f : Hy (E → F)) : Prop where
  cd : Ev (ContDiff ℝ ∞ f)
  jet (x : Hy E) : ‖x‖ ≲ 1 → AllJetAt b 1 f x

namespace Modest

variable {f g : Hy (E → F)}

lemma std [FiniteDimensional ℝ E] {f : E → F} (hc : ContDiff ℝ ∞ f) : Modest b f where
  cd := ev_const.mpr hc
  jet x hx := by
    obtain ⟨C,_,hC⟩ := hx
    exact .of_compact (isCompact_closedBall 0 C) (fun _ _ ↦ hc.contDiffAt)
      (hC.mono (by intro i; simp))

lemma standard {f : E → F} (hf : Modest Budget.base f) : ContDiff ℝ ∞ f := ev_const.mp hf.cd

lemma add (hf : Modest b f) (hg : Modest b g) : Modest b (fun x ↦ f x + g x) where
  cd := (hf.cd.and hg.cd).mono (fun h ↦ h.1.add h.2)
  jet x hx := (hf.jet x hx).add (hg.jet x hx)

lemma sub (hf : Modest b f) (hg : Modest b g) : Modest b (fun x ↦ f x - g x) where
  cd := (hf.cd.and hg.cd).mono (fun h ↦ h.1.sub h.2)
  jet x hx := (hf.jet x hx).sub (hg.jet x hx)

lemma mul {f g : Hy (E → ℝ)} (hf : Modest b f) (hg : Modest b g) :
    Modest b (fun x ↦ f x * g x) where
  cd := (hf.cd.and hg.cd).mono (fun h ↦ h.1.mul h.2)
  jet x hx := by simpa only [one_mul] using (hf.jet x hx).mul (hg.jet x hx)

lemma prod {g : Hy (E → G)} (hf : Modest b f) (hg : Modest b g) :
    Modest b (fun x ↦ (f x, g x)) where
  cd := (hf.cd.and hg.cd).mono (fun h ↦ h.1.prodMk h.2)
  jet x hx := (hf.jet x hx).prodMk (hg.jet x hx)

lemma apply {g : Hy (E → F →L[ℝ] G)} (hg : Modest b g) (hf : Modest b f) :
    Modest b (fun x ↦ g x (f x)) where
  cd := (hg.cd.and hf.cd).mono (fun h ↦ h.1.clm_apply h.2)
  jet x hx := by simpa only [one_mul] using (hg.jet x hx).clm_apply (hf.jet x hx)

protected lemma fderiv (hf : Modest b f) : Modest b (fderiv ℝ f) where
  cd := hf.cd.mono (fun h ↦ h.fderiv_right (by simp))
  jet x hx := (hf.jet x hx).fderiv

lemma comp {p : Hy (G → E)} (hf : Modest b f) (hp : Modest Budget.base p) :
    Modest b (fun x ↦ f (p x)) where
  cd := (hf.cd.and hp.cd).mono (fun h ↦ h.1.comp h.2)
  jet x hx := ((hp.jet x hx).mono_budget (Budget.base_le b)).comp_left
    (hf.jet _ (Budget.bound_base.mp (hp.jet x hx).val))

lemma pre [FiniteDimensional ℝ G] (hf : Modest b f) (p : G → E)
    (hp : ContDiff ℝ ∞ p := by fun_prop) :
    Modest b (fun x ↦ f (p x)) := hf.comp (std hp)

lemma congr (hf : Modest b f) (he : Ev (g = f)) : Modest b g where
  cd := by filter_upwards [he, hf.cd] with i h; rw [h]; exact id
  jet x hx := (hf.jet x hx).congr (he.mono fun h ↦ h ▸ .rfl)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma integral [FiniteDimensional ℝ E] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ G]
    {p : X → G} (hp : Bnd μ p) {f : Hy (E × G → F)} (hf : Modest b f) :
    Modest b (fun x ↦ ∫ t, f (x,p t) ∂μ) where
  cd := hf.cd.mono (fun h ↦ hp.integral_cd h)
  jet x hx := by
    obtain ⟨K,hK,hm⟩ := hp.range
    have hr : (μ.map p).restrict K = μ.map p :=
      Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hp.meas.aemeasurable hK.measurableSet).mpr hm)
    have hxy (y : Hy G) (hy : Ev (y ∈ K)) : ‖(x,y)‖ ≲ 1 := by
      obtain ⟨C,hC,h⟩ := hx
      obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn continuousOn_id
      refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
      filter_upwards [hy,h] with i hy hx
      simp only [abs_norm, abs_one, mul_one] at hx ⊢
      exact max_le_max hx (hD y hy)
    refine ((AllJetAt.setIntegral_compact (μ := μ.map p) (K := K) (x := x)
      (f := fun z y ↦ f (z,y)) (ev_const.mpr hK)
      (fun y hy ↦ hf.jet _ (hxy y hy))).mono (b.of_bound (.const _))).congr ?_
    filter_upwards [hf.cd] with i hi
    exact Eventually.of_forall (fun z ↦ (by
      rw [hr]
      exact (integral_map hp.meas.aemeasurable
        (hi.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm))

protected lemma secant [FiniteDimensional ℝ E] (hf : Modest b f) :
    Modest b (Calc.secant f) := by
  have ht : Bnd (volume.restrict (Set.Ioc (0:ℝ) 1)) id :=
    ⟨continuous_id.aestronglyMeasurable, Set.Icc 0 1, isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ h ↦ Set.Ioc_subset_Icc_self h)⟩
  exact integral ht (hf.fderiv.pre
    (fun p : (E × E) × ℝ ↦ p.1.2 + p.2 • (p.1.1 - p.1.2)))

end Modest
end

/-! ## Pair blow-up -/

abbrev Lift := Duo × (ℝ × V 3)
abbrev Bundle := Lift × Lift

def raised (a : Duo) : Lift := (a,sep a,(sep a)⁻¹ • (a.1 - a.2))
def bundle (q : Quartet) : Bundle := (raised q.1, raised q.2)

lemma bnd_raised : Bnd pairs raised :=
  bnd_id_pairs.prod ((bnd_id_pairs.map sep_cont).prod
    (bnd_sec (v := id) (fun _ _ ↦ contDiffAt_id)))

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def chord (f : E × V 3 → F) (z : E × Lift) :=
  secant f ((z.1,z.2.1.1), (z.1,z.2.1.2)) (0,z.2.2.2)

omit [FiniteDimensional ℝ E] in
lemma chord_eq {f : E × V 3 → F} (hf : ContDiff ℝ ∞ f) (e : E) (a : Duo) :
    chord f (e,raised a) = (sep a)⁻¹ • (f (e,a.1) - f (e,a.2)) := by
  rw [← secant_eq hf, ← map_smul]
  simp [chord, raised, Prod.mk_sub_mk]

omit [CompleteSpace F] in
lemma Modest.chord {b : Budget} {f : Hy (E × V 3 → F)} (hf : Modest b f) :
    Modest b (chord f) :=
  (hf.secant.pre (fun z : E × Lift ↦ ((z.1,z.2.1.1),(z.1,z.2.1.2)))).apply
    (.std (contDiff_const.prodMk contDiff_snd.snd.snd))

def tapLift (s : Channel) (y : E × V 3 → ℝ) (z : E × Lift) :=
  match s with
  | same => y (z.1,z.2.1.1) + y (z.1,z.2.1.2)
  | mixed => chord y z

def stepLift (s : Channel) (y : E × V 3 → ℝ) (z : E × Bundle) :=
  tapLift s y (z.1,z.2.1) - tapLift s y (z.1,z.2.2)

omit [FiniteDimensional ℝ E] in
lemma step_lift (s : Channel) {y : E × V 3 → ℝ} (hy : ContDiff ℝ ∞ y)
    (e : E) (q : Quartet) :
    stepLift s y (e,bundle q) = s.step (fun d ↦ y (e,d)) q := by
  cases s
  · simp [stepLift, bundle, raised, step, tapLift, tap, rho, beat, rightY, Channel.sign]
  · simp [stepLift, bundle, step, tapLift, tap, rho, beat_mixed, chord_eq hy]

lemma Modest.stepLift {b : Budget} {y : Hy (E × V 3 → ℝ)} (hy : Modest b y) (s : Channel) :
    Modest b (stepLift s y) :=
  have h : Modest b (tapLift s y) := by
    cases s
    · exact (hy.pre (fun z : E × Lift ↦ (z.1,z.2.1.1))).add
        (hy.pre (fun z : E × Lift ↦ (z.1,z.2.1.2)))
    · exact hy.chord
  (h.pre (fun z : E × Bundle ↦ (z.1,z.2.1))).sub (h.pre (fun z : E × Bundle ↦ (z.1,z.2.2)))

end

abbrev Beam := ℝ × V 3 → Ten ℂ
local notation "W" => ℝ × V 3 → Ten ℂ

def beamAt (b : W) (t : ℝ) : ProfileFn := fun d ↦ b (t,d)

structure Spin (b : W) : Prop where
  cd : ContDiff ℝ ∞ b
  hel (t : ℝ) : Helical (beamAt b t)

namespace Channel

variable (s : Channel) {b : W}

lemma bnd_bundle : Bnd s.quart bundle :=
  (bnd_raised.comp s.quart_fst).prod (bnd_raised.comp s.quart_snd)

def beamData (b : W) (z : ℝ × V 3) : Datum := (z.2,b z)

def pairData (b : W) (z : ℝ × Lift) :=
  (beamData b (z.1,z.2.1.1), beamData b (z.1,z.2.1.2))

def blockLift (s : Channel) (b : W) (z : ℝ × Lift) :=
  match s with
  | same => doubleLift same.qs
      ((pairData b z).1,(pairData b z).2,chord (beamData b) z)
  | mixed => mixed.qs (pairData b z)

def rhoLift : Channel → Lift → ℝ
  | same, _ => 1
  | mixed, l => l.2.1

def coreLift (b : W) (z : ℝ × Bundle) :=
  s.coreFn ((s.blockLift b (z.1,z.2.1),s.qs (pairData b (z.1,z.2.2))),
    s.rhoLift z.2.1,s.ns (pairData b (z.1,z.2.1)),s.ns (pairData b (z.1,z.2.2)))

lemma coreLift_cd (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (s.coreLift b) := by
  have hd : ContDiff ℝ ∞ (beamData b) := contDiff_snd.prodMk hb
  have he : ContDiff ℝ ∞ (pairData b) := by unfold pairData; fun_prop
  have hf : ContDiff ℝ ∞ (s.blockLift b) := by
    cases s
    · exact (doubleLift_cd same.cd_qs).comp
        (he.fst.prodMk (he.snd.prodMk (Modest.std hd).chord.standard))
    · exact mixed.cd_qs.comp he
  have hg : ContDiff ℝ ∞ s.rhoLift := by cases s; exact contDiff_const; exact contDiff_snd.fst
  have hl : ContDiff ℝ ∞ (fun z : ℝ × Bundle ↦ (z.1,z.2.1)) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun z : ℝ × Bundle ↦ (z.1,z.2.2)) := by fun_prop
  exact s.cd_coreFn.comp (((hf.comp hl).prodMk (s.cd_qs.comp (he.comp hr))).prodMk
    ((hg.comp contDiff_snd.fst).prodMk
     ((s.cd_ns.comp (he.comp hl)).prodMk (s.cd_ns.comp (he.comp hr)))))

lemma core_lift (hb : Spin b) (t : ℝ) (q : Quartet) (hq : Good q.1) :
    s.coreLift b (t,bundle q) = s.core (beamAt b t) q := by
  cases s
  · have he : same.blockLift b (t,raised q.1) = same.block (beamAt b t) q.1 := by
      rw [blockLift, chord_eq (show ContDiff ℝ ∞ (beamData b) from contDiff_snd.prodMk hb.cd)]
      exact lift_eq (hb.hel t) hq
    simp only [coreLift,bundle,he]; rfl
  · rfl

end Channel

/-! ## Rotation geometry -/

def turnL (r : V 3) : V 3 →ₗ[ℝ] V 3 where
  toFun d := (2 * (d ⬝ᵥ r)) • r - d
  map_add' x y := by rw [add_dotProduct, mul_add, add_smul]; abel
  map_smul' a x := by rw [smul_dotProduct, smul_eq_mul, mul_left_comm, mul_smul, ← smul_sub]; rfl

def turn (r d : V 3) := turnL r d

lemma turn_def (r d : V 3) : turn r d = (2 * (d ⬝ᵥ r)) • r - d := rfl

lemma turn_cd : ContDiff ℝ ∞ (fun p : Duo ↦ turn p.1 p.2) := by
  simp only [turn_def, dotProduct]
  fun_prop

variable {r d : V 3}

lemma turnL_def (r d : V 3) : turn r d = turnL r d := rfl

attribute [local irreducible] turn

lemma rad_turn (hr : rad r = 1) (d : V 3) : rad (turn r d) = rad d := by
  apply (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp
  rw [rad_sq, rad_sq, turn_def]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm r d, ← rad_sq, hr]
  ring

lemma dot_turn (hr : rad r = 1) (d : V 3) : turn r d ⬝ᵥ r = d ⬝ᵥ r := by
  rw [turn_def, sub_dotProduct, smul_dotProduct, ← rad_sq, hr, smul_eq_mul]
  ring

def pole : V 3 := Pi.single 2 1

lemma pole_unit : rad pole = 1 := by
  rw [← sq_eq_sq₀ (rad_nonneg _) zero_le_one, rad_sq, pole, dotProduct_single]
  simp

def fan (r : V 3) : ℝ := Real.smoothTransition (1 - 100 * rad (r - pole)^2)
def denom : ℝ := ∫ r, fan r ∂roundArea 3
def breeze (r : V 3) : ℝ := (denom)⁻¹ * fan r

lemma fan_cd : ContDiff ℝ ∞ fan :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_sq_rad.comp (contDiff_id.sub contDiff_const))))

lemma breeze_cd : ContDiff ℝ ∞ breeze := contDiff_const.mul fan_cd

lemma breeze_norm : ∫ r, breeze r ∂roundArea 3 = 1 := by
  have hp : 0 < fan pole := Real.smoothTransition.pos_of_pos (by simp)
  have hd : 0 < denom :=
    (integral_pos_iff_support_of_nonneg (f := fan) (fun r ↦ Real.smoothTransition.nonneg _)
      (Round.integrable fan_cd.continuous.continuousOn)).mpr
      (Round.area_nhds_pos pole_unit (fan_cd.continuous.continuousAt.eventually_ne hp.ne'))
  unfold breeze; rw [ integral_const_mul]
  exact inv_mul_cancel₀ hd.ne'

lemma facing (hr : rad r = 1) (hb : breeze r ≠ 0)
    (hd : rad d = 1) (hy : 9/10 ≤ turn r d 2) : 3/4 < d ⬝ᵥ r := by
  have hs : 0 < 1 - 100 * rad (r - pole)^2 := by
    by_contra! hn
    exact hb (by rw [breeze, fan, Real.smoothTransition.zero_of_nonpos hn, mul_zero])
  have he := (abs_le.mp (abs_dotProduct_le (turn r d) (r-pole))).1
  rw [dotProduct_sub, dot_turn hr, rad_turn hr, hd, pole, dotProduct_single] at he
  unfold pole at hs
  nlinarith

def pad (p : Duo) : ℝ :=
  Real.sqrt (rad (p.1+p.2)^2 + Real.smoothTransition (1-rad (p.1+p.2)^2))

def back (p : Duo) : V 3 := (pad p)⁻¹ • (p.1+p.2)
def jac (p : Duo) : ℝ := Real.smoothTransition (rad (p.1+p.2)^2 - 1) / (2 * pad p)

lemma pad_pos (p : Duo) : 0 < rad (p.1+p.2)^2 + Real.smoothTransition (1-rad (p.1+p.2)^2) := by
  rcases (sq_nonneg (rad (p.1+p.2))).eq_or_lt with h|h
  · rw [← h, zero_add]; exact Real.smoothTransition.pos_of_pos (by norm_num)
  · exact add_pos_of_pos_of_nonneg h (Real.smoothTransition.nonneg _)

lemma pad_ne (p : Duo) : pad p ≠ 0 := (Real.sqrt_pos.mpr (pad_pos p)).ne'

lemma pad_cd : ContDiff ℝ ∞ pad :=
  have ht := contDiff_sq_rad (n := 3) (k := ∞) |>.comp (contDiff_fst.add contDiff_snd)
  (ht.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub ht))).sqrt (fun p ↦ (pad_pos p).ne')

lemma back_cd : ContDiff ℝ ∞ back :=
  (pad_cd.inv pad_ne).smul (contDiff_fst.add contDiff_snd)

lemma jac_cd : ContDiff ℝ ∞ jac :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_sq_rad.comp (contDiff_fst.add contDiff_snd)).sub contDiff_const)).div
    (contDiff_const.mul pad_cd) (fun p ↦ mul_ne_zero two_ne_zero (pad_ne p))

def slide (m : V 3 → ℝ) (x d : V 3) : ℝ := jac (x,d) * m (back (x,d))

lemma slide_eq {m : V 3 → ℝ} (hr : rad r = 1)
    (hd : m r ≠ 0 → 3/4 < d ⬝ᵥ r) :
    max (4 * (d ⬝ᵥ r)) 0 * slide m (turn r d) d = m r := by
  by_cases h : 0 < d ⬝ᵥ r
  swap
  · have hz : m r = 0 := by_contra fun hz ↦ h ((hd hz).trans' (by norm_num))
    rw [hz, max_eq_right (by linarith), zero_mul]
  have he : turn r d + d = (2 * (d ⬝ᵥ r)) • r := by rw [turn_def, sub_add_cancel]
  have ht : rad (turn r d + d) = 2 * (d ⬝ᵥ r) := by
    rw [he, rad_smul, hr, mul_one, abs_of_pos]; positivity
  simp only [slide, jac, back, pad, ht]
  rcases le_total ((2 * (d ⬝ᵥ r))^2) 1 with hu|hu
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), zero_div, zero_mul, mul_zero]
    exact (by_contra (fun hn ↦ by nlinarith [hd hn]) : m r = 0).symm
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), add_zero,
    Real.sqrt_sq (by positivity), he, inv_smul_smul₀ (by positivity)]
  by_cases hz : m r = 0
  · rw [hz, mul_zero, mul_zero]
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [hd hz]), max_eq_left (by positivity)]
  field_simp
  ring

variable {m z : V 3 → ℝ}

lemma slide_cont (hm : Continuous m) (d : V 3) : Continuous (fun x ↦ slide m x d) :=
  (jac_cd.continuous.mul (hm.comp back_cd.continuous)).comp
    (continuous_id.prodMk continuous_const)

def Face (m : V 3 → ℝ) (d : V 3) : Prop :=
  rad d = 1 ∧ ∀ r, rad r = 1 → m r ≠ 0 → 3/4 < d ⬝ᵥ r

lemma slide_integral (hm : Continuous m) (hz : Continuous z) (hd : Face m d) :
    ∫ x, z x * slide m x d ∂roundArea 3 =
      ∫ r, z (turn r d) * m r ∂roundArea 3 := by
  refine (Round.integral_reflect hd.1 (hz.mul (slide_cont hm d)).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (Round.ae_unit.mono (fun r hr ↦ ?_))
  simp only [Pi.mul_apply, ← turn_def, smul_eq_mul]
  rw [mul_left_comm, slide_eq hr (hd.2 r hr)]

/-! Linearity across slots at one quartet. -/

def Tests (z m p q : V 3 → ℝ) : Prop :=
  Continuous p ∧ Continuous q ∧
    ∫ x, z x * p x ∂roundArea 3 = ∫ r, q r * m r ∂roundArea 3

lemma Tests.scale {p q} (hp : Tests z m p q) (c : ℝ) :
    Tests z m (fun x ↦ c * p x) (fun r ↦ c * q r) := by
  refine ⟨continuous_const.mul hp.1, continuous_const.mul hp.2.1, ?_⟩
  simp only [mul_assoc, mul_left_comm _ c, integral_const_mul, hp.2.2]

lemma Tests.add {p q p' q'} (hm : Continuous m) (hz : Continuous z)
    (hp : Tests z m p q) (hp' : Tests z m p' q') :
    Tests z m (fun x ↦ p x + p' x) (fun r ↦ q r + q' r) := by
  have h {f g : V 3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Integrable (fun x ↦ f x * g x) (roundArea 3) :=
    Round.integrable (hf.mul hg).continuousOn
  refine ⟨hp.1.add hp'.1, hp.2.1.add hp'.2.1, ?_⟩
  simp only [mul_add, add_mul]
  rw [integral_add (h hz hp.1) (h hz hp'.1),
    integral_add (h hp.2.1 hm) (h hp'.2.1 hm), hp.2.2, hp'.2.2]

namespace Channel

variable (s : Channel)

lemma slide_step (hm : Continuous m) (hz : Continuous z) {q : Quartet}
    (hf : Slots q (Face m)) :
    ∫ x, z x * s.step (slide m x) q ∂roundArea 3 =
      ∫ r, s.step (z ∘ turn r) q * m r ∂roundArea 3 := by
  have h₁ {d} (hd : Face m d) :
      Tests z m (fun x ↦ slide m x d) (fun r ↦ z (turn r d)) :=
    ⟨slide_cont hm d, hz.comp (turn_cd.continuous.comp (continuous_id.prodMk continuous_const)),
      slide_integral hm hz hd⟩
  have h₂ (a : Duo) (hd : Face m a.1) (he : Face m a.2) :
      Tests z m (fun x ↦ s.tap (slide m x) a) (fun r ↦ s.tap (z ∘ turn r) a) :=
    (Tests.add hm hz (h₁ hd) ((h₁ he).scale s.sign)).scale _
  have h := Tests.add hm hz (h₂ q.1 hf.1 hf.2.1)
    ((h₂ q.2 hf.2.2.1 hf.2.2.2).scale (-1))
  simpa only [step, neg_one_mul, sub_eq_add_neg] using h.2.2

def rollPair (r : V 3) (a : Lift) : Lift :=
  (duo (turn r) a.1,a.2.1,turn r a.2.2)

def roll (r : V 3) (q : Bundle) : Bundle := (rollPair r q.1, rollPair r q.2)

def rolled (r : V 3) (q : Bundle) : Quartet := allFour (turn r) (q.1.1,q.2.1)

lemma sep_roll (hr : rad r = 1) (a : Duo) : sep (duo (turn r) a) = sep a := by
  change rad (turn r a.1 - turn r a.2) = _
  rw [turnL_def, turnL_def, ← map_sub, ← turnL_def, rad_turn hr]; rfl

lemma roll_raised (hr : rad r = 1) (a : Duo) :
    rollPair r (raised a) = raised (duo (turn r) a) := by
  rw [raised, raised, sep_roll hr]
  simp only [rollPair, duo, Prod.map_fst, Prod.map_snd, turnL_def, map_smul, map_sub]

lemma roll_bundle (hr : rad r = 1) (q : Quartet) :
    roll r (bundle q) = bundle (allFour (turn r) q) := by
  simp only [roll,bundle,roll_raised hr]; rfl

lemma step_roll (hr : rad r = 1) (z : V 3 → ℝ) (q : Quartet) :
    s.step (z ∘ turn r) q = s.step z (allFour (turn r) q) := by
  cases s
  · rfl
  · simp only [step,tap,rho,allFour,Prod.map_fst,Prod.map_snd,sep_roll hr]
    rfl

end Channel

open Branching.Stab.Laser.Quart.Calc.Channel hiding volume

lemma turn_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : E → V 3}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x ↦ turn (p x) (q x)) :=
  turn_cd.comp (hp.prodMk hq)

lemma rollPair_cd : ContDiff ℝ ∞ (fun p : V 3 × Lift ↦ rollPair p.1 p.2) :=
  ((turn_data contDiff_fst contDiff_snd.fst.fst).prodMk
    (turn_data contDiff_fst contDiff_snd.fst.snd)).prodMk
      (contDiff_snd.snd.fst.prodMk (turn_data contDiff_fst contDiff_snd.snd.snd))

lemma roll_cd : ContDiff ℝ ∞ (fun p : V 3 × Bundle ↦ roll p.1 p.2) :=
  (rollPair_cd.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    (rollPair_cd.comp (contDiff_fst.prodMk contDiff_snd.snd))

/-! ## Averaging the kernel

`Beam` is a fixed unscaled smooth circular beam, multiplied by a real
amplitude `a`. Keep separate clocks `t` (for the beam) and `p`
(for amplitude/input). The latter will be rescaled duty time.
-/

local notation "T" => ℝ × ℝ
local notation "Y" => ℝ × V 3 → ℝ

def slice (a : Y) (p : ℝ) (d : V 3) := a (p,d)
def carrierAt (b : W) (a : Y) (v : T) (d : V 3) := slice a v.2 d • beamAt b v.1 d

def Capped (a : Y) : Prop := ∀ p d, rad d = 1 → slice a p d ≠ 0 → 9/10 ≤ d 2

namespace Channel

variable (s : Channel) {b : W}

local notation "A" => (T) × Bundle

def bulbs (a : Y) (p : ℝ × Bundle) :=
  quadProd (slice a p.1) (p.2.1.1,p.2.2.1)

lemma mod_bulbs {B : Budget} {a : Hy (Y)} (ha : Modest B a) : Modest B (bulbs a) := by
  have h₁ := ha.pre (fun p : ℝ × Bundle ↦ (p.1,p.2.1.1.1))
  have h₂ := ha.pre (fun p : ℝ × Bundle ↦ (p.1,p.2.1.1.2))
  have h₃ := ha.pre (fun p : ℝ × Bundle ↦ (p.1,p.2.2.1.1))
  have h₄ := ha.pre (fun p : ℝ × Bundle ↦ (p.1,p.2.2.1.2))
  exact (h₁.mul h₂).mul (h₃.mul h₄)

def blend (b : W) (a y : Y) (p : A) :=
  bulbs a (p.1.2,p.2) * stepLift s y (p.1.2,p.2) * s.coreLift b (p.1.1,p.2)

lemma mod_blend (hb : Spin b) {B : Budget} {a y : Hy (Y)}
    (ha : Modest B a) (hy : Modest B y) : Modest B (s.blend b a y) :=
  (((mod_bulbs ha).mul (hy.stepLift s)).pre (fun p : A ↦ (p.1.2,p.2))).mul
    ((Modest.std (s.coreLift_cd hb.cd)).pre (fun p : A ↦ (p.1.1,p.2)))

/-- Weight after turning, including averaging density. -/
def spinWt (f : (A) → ℝ) (x : (A) × V 3) :=
  breeze x.2 * f (x.1.1, roll x.2 x.1.2)

def slip (g : (A) × V 3 → ℝ) (x : ((A) × V 3) × V 3) :=
  jac (x.1.2,x.2) * g (x.1.1,back (x.1.2,x.2))

def flow (g : (A) × V 3 → ℝ) (x : ((T) × V 3) × Bundle) :=
  stepLift s (slip g) (((x.1.1,x.2),x.1.2),x.2)

def respondTo (f : (A) → ℝ) (x : (T) × V 3) :=
  ∫ q, s.flow (spinWt f) (x,bundle q) ∂s.quart

section
variable {B : Budget} {f : Hy ((A) → ℝ)} {g : Hy ((A) × V 3 → ℝ)}

lemma mod_spinWt (hf : Modest B f) : Modest B (spinWt f) :=
  ((Modest.std breeze_cd).pre (fun x : (A) × V 3 ↦ x.2)).mul
    (hf.pre (fun x : (A) × V 3 ↦ (x.1.1, roll x.2 x.1.2))
      (contDiff_fst.fst.prodMk (roll_cd.comp (contDiff_snd.prodMk contDiff_fst.snd))))

lemma mod_slip (hg : Modest B g) : Modest B (slip g) :=
  ((Modest.std jac_cd).pre (fun x : ((A) × V 3) × V 3 ↦ (x.1.2,x.2))).mul
    (hg.pre (fun x : ((A) × V 3) × V 3 ↦ (x.1.1,back (x.1.2,x.2)))
      (contDiff_fst.fst.prodMk (back_cd.comp (contDiff_fst.snd.prodMk contDiff_snd))))

lemma mod_flow (hg : Modest B g) : Modest B (s.flow g) :=
  ((mod_slip hg).stepLift s).pre
    (fun x : ((T) × V 3) × Bundle ↦ (((x.1.1,x.2),x.1.2),x.2))

lemma mod_respond (hf : Modest B f) : Modest B (s.respondTo f) :=
  (s.mod_flow (mod_spinWt hf)).integral s.bnd_bundle

end

/-! Turning the step by changing variables with the reflected ray.
The change of variables is used at fixed quartet. -/

local notation "Z" => V 3 → ℝ

def topStep (z : Z) (q : Bundle) := stepLift s (fun x : ℝ × V 3 ↦ z x.2) (0,q)

variable {z : Z}

lemma top_step (hz : ContDiff ℝ ∞ z) (q : Quartet) :
    s.topStep z (bundle q) = s.step z q :=
  step_lift s (hz.comp contDiff_snd) 0 q

def baseFun (f : (A) → ℝ) (z : Z) (t : T) (q : Bundle) := s.topStep z q * f (t,q)

variable {f : (A) → ℝ}

lemma baseCont (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) (t : T) :
    Continuous (s.baseFun f z t) :=
  have h := (Modest.std (b := Budget.base) hz).pre (fun x : ℝ × V 3 ↦ x.2)
  ((h.stepLift s).standard.continuous.comp (continuous_const.prodMk continuous_id)).mul
    (hf.continuous.comp (continuous_const.prodMk continuous_id))

def toSlot (f : (A) → ℝ) (t : T) (q : Bundle) (r : V 3) :=
  spinWt f ((t,q),r)

lemma toSlot_cont (hf : ContDiff ℝ ∞ f) (t : T) (q : Bundle) :
    Continuous (toSlot f t q) :=
  (mod_spinWt (Modest.std hf)).standard.continuous.comp
    (continuous_const.prodMk continuous_id)

lemma single_quart (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) {t : T} {q : Quartet}
    (hq : Slots q (Face (toSlot f t (bundle q)))) :
    ∫ x, z x * s.flow (spinWt f) ((t,x),bundle q) ∂roundArea 3 =
      ∫ r, breeze r * s.baseFun f z t (roll r (bundle q)) ∂roundArea 3 := by
  have hc := (mod_slip (mod_spinWt (Modest.std hf))).standard
  have he (x) : s.flow (spinWt f) ((t,x),bundle q) =
      s.step (slide (toSlot f t (bundle q)) x) q :=
    step_lift s hc ((t,bundle q),x) q
  simp only [he]
  rw [s.slide_step (toSlot_cont hf ..) hz.continuous hq]
  refine integral_congr_ae ?_
  filter_upwards [Round.ae_unit] with r hr
  rw [toSlot, spinWt, baseFun, s.step_roll hr, roll_bundle hr, s.top_step hz, mul_left_comm]

/-! Averaging in both orders. -/

lemma swapRound {g : V 3 × Bundle → ℝ} (hg : Continuous g) :
    (∫ x, ∫ q, g (x,bundle q) ∂s.quart ∂roundArea 3) =
      ∫ q, ∫ x, g (x,bundle q) ∂roundArea 3 ∂s.quart :=
  integral_integral_swap (((bnd_id_round.fst _).prod (s.bnd_bundle.snd _)).map hg).integrable

lemma bundle_inv {g : Bundle → ℝ} (hg : Continuous g) (hr : rad r = 1) :
    ∫ q, g (roll r (bundle q)) ∂s.quart = ∫ q, g (bundle q) ∂s.quart := by
  have hp : MeasurePreserving (allFour (turn r)) s.quart s.quart := by
    rw [show turn r = turnL r by funext x; exact turnL_def ..]
    exact s.rotate _ (fun x ↦ by rw [← turnL_def]; exact rad_turn hr x)
  simp only [roll_bundle hr]
  rw [← integral_map hp.measurable.aemeasurable (f := fun q ↦ g (bundle q)), hp.map_eq]
  rw [hp.map_eq]
  exact (s.bnd_bundle.map hg).meas

lemma average {g : Bundle → ℝ} (hg : Continuous g) :
    (∫ q, ∫ r, breeze r * g (roll r (bundle q)) ∂roundArea 3 ∂s.quart) =
      ∫ q, g (bundle q) ∂s.quart := by
  have hc : Continuous (fun p : V 3 × Bundle ↦ breeze p.1 * g (roll p.1 p.2)) :=
    (breeze_cd.continuous.comp continuous_fst).mul (hg.comp roll_cd.continuous)
  refine (s.swapRound hc).symm.trans ?_
  simp only [integral_const_mul]
  conv_rhs =>
    rw [← one_mul (∫ q, g (bundle q) ∂s.quart), ← breeze_norm, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [Round.ae_unit] with r hr
  rw [s.bundle_inv hg hr]

lemma weak_resp (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) (t : T)
    (hq : ∀ q, s.Resonant q → Slots q (Face (toSlot f t (bundle q)))) :
    ∫ x, z x * s.respondTo f (t,x) ∂roundArea 3 =
      ∫ q, s.baseFun f z t (bundle q) ∂s.quart := by
  have he : Continuous (fun p : V 3 × Bundle ↦ z p.1 * s.flow (spinWt f) ((t,p.1),p.2)) :=
    (hz.continuous.comp continuous_fst).mul
      ((s.mod_flow (mod_spinWt (Modest.std hf))).standard.continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  simp only [respondTo, ← integral_const_mul]
  rw [← s.average (s.baseCont hf hz t)]
  exact (s.swapRound he).trans (integral_congr_ae (s.ae_resonant.mono
    (fun q h ↦ s.single_quart hf hz (hq q h))))

variable {a y : Y}

lemma slot_faces (ha : Capped a) (b : W) (y : Y) (t : T)
    (q : Quartet) (hq : s.Resonant q) :
    Slots q (Face (toSlot (s.blend b a y) t (bundle q))) := by
  have h {r} (hr : rad r = 1) (hn : toSlot (s.blend b a y) t (bundle q) r ≠ 0) :
      Slots q (fun d ↦ 3/4 < d ⬝ᵥ r) := by
    simp only [toSlot, spinWt, blend, bulbs, quadProd, roll, bundle, rollPair, duo, raised,
      Prod.map_fst, Prod.map_snd, mul_ne_zero_iff] at hn
    rcases hn with ⟨hb, ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,_⟩,_⟩
    have e {d} (hd : rad d = 1) (hx : slice a t.2 (turn r d) ≠ 0) : 3/4 < d ⬝ᵥ r :=
      facing hr hb hd (ha _ _ ((rad_turn hr d).trans hd) hx)
    exact ⟨e hq.fst.one h₁,e hq.fst.two h₂,e hq.snd.one h₃,e hq.snd.two h₄⟩
  exact ⟨⟨hq.fst.one,fun _ hr hn ↦ (h hr hn).1⟩,
    ⟨hq.fst.two,fun _ hr hn ↦ (h hr hn).2.1⟩,
    ⟨hq.snd.one,fun _ hr hn ↦ (h hr hn).2.2.1⟩,
    ⟨hq.snd.two,fun _ hr hn ↦ (h hr hn).2.2.2⟩⟩

lemma blend_norm (hb : Spin b) (a : Y) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (t : T) {q : Quartet} (hq : s.Resonant q) :
    s.baseFun (s.blend b a y) z t (bundle q) =
      s.kernel (carrierAt b a t) (slice y t.2) z q := by
  unfold carrierAt
  rw [s.kernel_scale (b := beamAt b t.1) (slice a t.2) (fun _ _ ↦ rfl) hq,
    kernel_eq _ _ _ hq, baseFun, s.top_step hz, blend, step_lift s hy, s.core_lift hb _ _ hq.fst]
  change s.step z q * (quadProd (slice a t.2) q * s.step (slice y t.2) q * _) = _
  ring

def density4 (b : W) (a y : Y) := s.respondTo (s.blend b a y)

lemma mod_score (hb : Spin b) {B : Budget} {a y : Hy (Y)}
    (ha : Modest B a) (hy : Modest B y) : Modest B (s.density4 b a y) :=
  s.mod_respond (s.mod_blend hb ha hy)

lemma gain_eq (hb : Spin b) (ha : ContDiff ℝ ∞ a) (hc : Capped a)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (t : T) :
    ∫ x, z x * s.density4 b a y (t,x) ∂roundArea 3 =
      s.gain (carrierAt b a t) (slice y t.2) z :=
  (s.weak_resp (s.mod_blend hb (.std ha) (.std hy)).standard hz t
    (s.slot_faces hc b y t)).trans
      (integral_congr_ae (s.ae_resonant.mono (fun _ ↦ s.blend_norm hb a hy hz t)))

end Channel

def score4 (b : W) (a y : Y) (p : (T) × V 3) :=
  mixed.density4 b a y p + same.density4 b a y p

variable {b : W} {a y : Y}

lemma modest_score (hb : Spin b) {B : Budget} {a y : Hy (Y)}
    (ha : Modest B a) (hy : Modest B y) : Modest B (score4 b a y) :=
  (mixed.mod_score hb ha hy).add (same.mod_score hb ha hy)

lemma score_out (hb : Spin b) (ha : ContDiff ℝ ∞ a) (hc : Capped a)
    (hy : ContDiff ℝ ∞ y) (t : T) :
    Respond (carrierAt b a t) (slice y t.2) (fun x ↦ score4 b a y (t,x)) where
  cont := ((modest_score hb (.std ha) (.std hy)).standard.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn
  weak {z} hz := by
    have hi (s : Channel) : Integrable (fun x ↦ z x * s.density4 b a y (t,x)) (roundArea 3) :=
      Round.integrable (hz.continuous.mul ((s.mod_score hb (.std ha)
        (.std hy)).standard.continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn
    simp only [score4, mul_add]
    rw [integral_add (hi _) (hi _), mixed.gain_eq hb ha hc hy hz, same.gain_eq hb ha hc hy hz,
      form4]

/-! ## Device formula -/

open SmoothBranching.Stab.Port.Control

/-- A rescaled-time scalar aperture, supported within prescribed width on sphere. -/
structure Window (r : ℝ) (a : Y) : Prop where
  cd : ContDiff ℝ ∞ a
  cap : Capped a
  patch (s : ℝ) (d : V 3) : rad d = 1 → slice a s d ≠ 0 → (s,skyDrop d) ∈ Device.patch r

namespace Window

def flatten (y : Desk → ℝ) (p : ℝ × V 3) := y (p.1,skyDrop p.2)

def readout (δ : ℝ) (b : W) (a : Y) (y : Desk → ℝ) (s : ℝ) (d : V 3) :=
  score4 b a (flatten y) ((δ * s, s), d)

variable {r : ℝ}

lemma carrier_hel (hb : Spin b) (ha : Window r a) (t : T) : Helical (carrierAt b a t) := by
  have hc := ha.cd.comp ((contDiff_const (c := t.2)).prodMk contDiff_id)
  have h := (hb.hel t.1).scale (p := fun d ↦ (slice a t.2 d : ℂ))
    (fun _ _ ↦ (Complex.ofRealCLM.contDiff.comp hc).contDiffAt)
  unfold carrierAt; simpa only [Complex.coe_smul] using h

-- Smooth evaluation at sky graph: clip slope to avoid poles.

def stop (u : V 2) := Real.smoothTransition (2 - 4 * rad u ^ 2)
def clip (u : V 2) := Real.smoothTransition (3 - 4 * rad u ^ 2) • u
def view (u : V 2) := skyDir (clip u)
def aperture (u : V 2) := stop u / view u 2

def machine (δ : ℝ) (b : W) (a : Y) : Device :=
  fun y p ↦ δ * aperture p.2 * readout δ b a y p.1 (view p.2)

lemma clip_rad (u : V 2) : rad (clip u) < 1 := by
  rw [clip, rad_smul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases h : rad u < 1
  · exact (mul_le_of_le_one_left (rad_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h
  · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]
    exact zero_lt_one

lemma view_cd : ContDiff ℝ ∞ view := by
  have hc : ContDiff ℝ ∞ clip := (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_sq_rad))).smul contDiff_id
  exact contDiff_iff_contDiffAt.mpr (fun u ↦ (cd_skyDir (clip_rad u)).comp u hc.contDiffAt)

lemma view_ok (u : V 2) : rad (view u) = 1 := rad_skyDir (clip_rad u).le

lemma aperture_cd : ContDiff ℝ ∞ aperture :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_sq_rad))).div (contDiff_pi.mp view_cd 2)
    (fun u ↦ (skyDir_pos (clip_rad u)).ne')

lemma view_eq {u : V 2} (h : stop u ≠ 0) : view u = skyDir u ∧ rad u < 1 := by
  have hp : 0 < 2 - 4 * rad u ^ 2 :=
    lt_of_not_ge fun hn ↦ h (Real.smoothTransition.zero_of_nonpos hn)
  rw [view, clip, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  exact ⟨rfl,by nlinarith⟩

lemma stop_sky {d : V 3} (hd : rad d = 1) (h : 9/10 ≤ d 2) : stop (skyDrop d) = 1 := by
  rw [stop, rad_skyDrop_sq, hd]
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

lemma flatten_cd {y : Desk → ℝ} (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (flatten y) :=
  hy.comp (contDiff_fst.prodMk (cd_skyDrop.comp contDiff_snd))

lemma slice_sm {y : Desk → ℝ} (hy : ContDiff ℝ ∞ y) (s : ℝ) :
    RoundSm (slice (flatten y) s) :=
  fun _ _ ↦ ((flatten_cd hy).comp ((contDiff_const (c := s)).prodMk contDiff_id)).contDiffAt

section

variable {z z' : Desk → ℝ} (δ : ℝ) (hb : Spin b) (ha : Window r a)
    (hz : ContDiff ℝ ∞ z)
include hb ha hz

lemma out (s : ℝ) :
    Respond (carrierAt b a (δ*s,s)) (slice (flatten z) s) (readout δ b a z s) :=
  score_out hb ha.cd ha.cap (flatten_cd hz) _

lemma range_out {s : ℝ} {d : V 3} (hd : rad d = 1) (hn : readout δ b a z s d ≠ 0) :
    9/10 ≤ d 2 ∧ (s,skyDrop d) ∈ Device.patch r := by
  have hc : IsClosed {x : V 3 | 9/10 ≤ x 2 ∧ (s,skyDrop x) ∈ Device.patch r} :=
    (isClosed_le continuous_const (continuous_apply _)).inter
      ((isClosed_le (continuous_const (y := |s|)) (continuous_const (y := 1))).inter
        (isClosed_le (cd_skyDrop (n := ∞)).continuous.norm (continuous_const (y := r))))
  by_contra he
  apply hn
  apply (out δ hb ha hz s).support hd
  filter_upwards [hc.isOpen_compl.mem_nhds he] with x hx hx'
  have hw : slice a s x = 0 :=
    by_contra fun h ↦ hx ⟨ha.cap s x hx' h, ha.patch s x hx' h⟩
  simp [carrierAt, hw]

lemma patch_machine {p : Desk} (hn : machine δ b a z p ≠ 0) :
    rad p.2 < 1 ∧ p ∈ Device.patch r := by
  obtain ⟨s,u⟩ := p
  simp only [machine, mul_ne_zero_iff] at hn
  have hs : stop u ≠ 0 := fun h ↦ hn.1.2 (by rw [aperture,h,zero_div])
  have hi := (range_out δ hb ha hz (view_ok _) hn.2).2
  obtain ⟨hv,hp⟩ := view_eq hs
  rw [hv, skyDrop_skyDir] at hi
  exact ⟨hp,hi⟩

lemma machine_dir (s : ℝ) {d : V 3} (hd : rad d = 1) (hp : 0 < d 2) :
    δ * readout δ b a z s d = d 2 * machine δ b a z (s,skyDrop d) := by
  simp only [machine, aperture]
  by_cases h : readout δ b a z s d = 0
  · by_cases he : stop (skyDrop d) = 0
    · simp [he, h]
    rw [(view_eq he).1, skyDir_skyDrop hd hp.le]
    simp [h]
  have he := stop_sky hd (range_out δ hb ha hz hd h).1
  rw [(view_eq (ne_zero_of_eq_one he)).1, skyDir_skyDrop hd hp.le, he]
  field_simp

lemma transfer (s : ℝ) {F : Frame} {A : ProfileFn}
    (hc : ∀ d, rad d = 1 → adjust F A d = carrierAt b a (δ*s,s) d) :
    Respond (adjust F A) (slice (flatten z) s) (readout δ b a z s) := by
  have h := (out δ hb ha hz s).scale (c := adjust F A) 1 (by simpa)
  simpa using h

omit hz in
lemma machine_links [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]
    (s : ℝ) {F : Frame} {A : ProfileFn} (hp : Profile F A)
    (hc : ∀ d, rad d = 1 → adjust F A d = carrierAt b a (δ*s,s) d) :
    Links (machine δ b a) δ s F A :=
  Respond.links hp (fun _ h ↦ ⟨_,transfer δ hb ha h s hc,
    fun _ hd ↦ machine_dir δ hb ha h s hd⟩)

lemma machine_gain (s : ℝ) {f : V 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ w, machine δ b a z (s,w) * f w =
      δ * form4 (carrierAt b a (δ*s,s)) (slice (flatten z) s) (fun d ↦ f (skyDrop d)) := by
  have test := out δ hb ha hz s
  have hc := hf.fun_comp (cd_skyDrop (n := ∞))
  have ht := (test.test hc).aestronglyMeasurable.restrict (s := {x | 0 < x 2})
  have he : ∀ᵐ d ∂roundArea 3, d ∉ {x | 0 < x 2} →
      f (skyDrop d) * readout δ b a z s d = 0 := by
    filter_upwards [Round.ae_unit] with d hd hn
    refine mul_eq_zero_of_right _ (by_contra (fun h ↦ ?_))
    exact hn (show 0 < d 2 from lt_of_lt_of_le (by norm_num) (range_out δ hb ha hz hd h).1)
  rw [← test.weak hc]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he, Round.integral_graph ht,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ (fun w ↦ ?_))
  simp only [smul_eq_mul,skyDrop_skyDir]
  by_cases h : rad w < 1
  · have hp := skyDir_pos h
    have he := machine_dir δ hb ha hz s (rad_skyDir h.le) hp
    rw [skyDrop_skyDir] at he
    rw [show Real.sqrt (1 - rad w ^ 2) = skyDir w 2 from rfl]
    field_simp
    linear_combination -f w * he
  · have hz : machine δ b a z (s,w) = 0 :=
      by_contra fun hn ↦ h (patch_machine δ hb ha hz hn).1
    rw [hz, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    simp

lemma machine_slice (hz' : ContDiff ℝ ∞ z') (s : ℝ) (he : ∀ w, ‖w‖ ≤ r → z (s,w) = z' (s,w))
    (w : V 2) : machine δ b a z (s,w) = machine δ b a z' (s,w) := by
  unfold machine
  dsimp only
  congr 1
  refine Respond.unique ((out δ hb ha hz s).congr ?_) (out δ hb ha hz' s) (view_ok _)
  intro d hd hn
  exact he _ (ha.patch s d hd (fun h ↦ hn (by simp [carrierAt,h]))).2

lemma machine_add (hz' : ContDiff ℝ ∞ z') :
    machine δ b a (z + z') = machine δ b a z + machine δ b a z' := by
  funext ⟨s,w⟩
  have e := (out δ hb ha (show ContDiff ℝ ∞ (z+z') from hz.add hz') s).unique ((out δ hb ha hz s).add
    (out δ hb ha hz' s) (carrier_hel hb ha _) (slice_sm hz s) (slice_sm hz' s)) (view_ok w)
  simp only [machine, e, Pi.add_apply, mul_add]

lemma machine_smul (c : ℝ) : machine δ b a (c • z) = c • machine δ b a z := by
  funext ⟨s,w⟩
  have hc : ContDiff ℝ ∞ (c • z) := contDiff_const.smul hz
  have e := (out δ hb ha hc s).unique ((out δ hb ha hz s).smul c) (view_ok w)
  simp only [machine, e, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]

end

end Window

/-! ## Device regularity and cost -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Budget}

lemma Modest.const {c : Hy F} (hc : ‖c‖ ≲[B] 1) : Modest B (fun _ : E ↦ c) where
  cd := .of_forall contDiff_const
  jet _ _ := .const hc

lemma modest_of_tame {f : Hy (E → F)} (hf : Tame B f) : Modest B f :=
  ⟨hf.cd,fun x _ ↦ hf.jets x⟩

lemma Modest.tame {f : Hy (E → F)} (hf : Modest B f) {R : ℝ}
    (hR : Ev (∀ x, f x ≠ 0 → ‖x‖ ≤ R)) : Tame B f where
  cd := hf.cd
  jets x := by
    by_cases hx : Ev (‖x‖ ≤ R)
    · exact hf.jet x ((Bound.of_le (.of_forall (norm_nonneg x)) hx).trans (Bound.const R))
    · refine AllJetAt.zero.congr ?_
      filter_upwards [hR, ev_not.mpr hx] with i h hn
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hn))]
        with y hy
      exact by_contra fun h' ↦ hy.not_ge (h y h')

end

lemma cost_of_tame {D : Device}
    (h : ∀ z : Hy (Desk → ℝ), Tame Budget.base z → Tame Budget.base (D z))
    (k : ℕ) : ∃ (m : ℕ) (C : ℝ), ∀ y : Desk → ℝ, ContDiff ℝ ∞ y →
      (∀ x, jnorm m y x ≤ 1) → ∀ x, jnorm k (D y) x ≤ C := by
  by_contra! hn
  choose y hy hle hlo using fun m ↦ hn m (m : ℝ)
  choose x hx using hlo
  have ht : Tame Budget.base (y UIdx.index) := by
    refine ⟨.of_forall (hy _), fun z n ↦ ⟨?_, ?_⟩⟩
    · exact .of_forall ((hy _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    · refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
      filter_upwards [ev_index n] with i hi
      exact (jnorm_mono hi).trans (hle _ _)
  obtain ⟨C,_,hC⟩ := Budget.bound_base.mp ((h _ ht).jets (x UIdx.index) k).bound
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨i,hi,hj⟩ := (hC.and (ev_index m)).exists
  rw [abs_one, mul_one] at hi
  exact (hx (@UIdx.index i)).not_ge (((le_abs_self _).trans hi).trans
    (hm.le.trans (by exact_mod_cast hj)))

namespace Window

lemma modest_machine (hb : Spin b) {B : Budget} {δ : Hy ℝ} (hd : δ ≲ 1)
    {a : Hy (Y)} (ha : Modest B a)
    {z : Hy (Desk → ℝ)} (hz : Modest B z) :
    Modest B (machine δ b a z) := by
  have he : Modest B (flatten z) := hz.pre (fun p : ℝ × V 3 ↦ (p.1,skyDrop p.2))
    (contDiff_fst.prodMk (cd_skyDrop.comp contDiff_snd))
  have hc {B : Budget} : Modest B (fun _ : Desk ↦ δ) :=
    Modest.const (B.of_bound (by simpa only [Real.norm_eq_abs] using hd.abs))
  have hs : Modest Budget.base (fun p : Desk ↦ ((δ * p.1, p.1), view p.2)) :=
    ((hc.mul (.std contDiff_fst)).prod (.std contDiff_fst)).prod
      (.std (view_cd.comp contDiff_snd))
  exact (hc.mul (.std (aperture_cd.comp contDiff_snd))).mul
    ((modest_score hb ha he).comp hs)

lemma tame_machine (hb : Spin b) {B : Budget} {δ : Hy ℝ} (hd : δ ≲ 1)
    {a : Hy (Y)} {r : Hy ℝ} (hw : Ev (Window r a)) (ha : Modest B a)
    {z : Hy (Desk → ℝ)} (hz : Tame B z) : Tame B (machine δ b a z) := by
  refine (modest_machine hb hd ha (modest_of_tame hz)).tame (R := 1) ?_
  filter_upwards [hw, hz.cd] with i hw hz p hp
  have hr := patch_machine _ hb hw hz hp
  exact max_le hr.2.1 ((norm_le_rad _).trans hr.1.le)

lemma nice_machine (δ : ℝ) (hb : Spin b) {r : ℝ} (hr : 0 < r) (ha : Window r a) :
    Device.Nice (machine δ b a) r where
  pos := hr
  cd hz := (modest_machine hb (Bound.const δ) (.std ha.cd) (.std hz)).standard
  support hz := fun _ hn ↦ (patch_machine _ hb ha hz hn).2
  slice := machine_slice δ hb ha
  add := machine_add δ hb ha
  smul := machine_smul δ hb ha
  cost := cost_of_tame (fun _ hz ↦ tame_machine hb (Bound.const δ)
    (ev_const.mpr ha) (.std ha.cd) hz)

end Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc
