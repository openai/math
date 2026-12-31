module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe.Routes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Realization of direct probes

Construct smooth launch variations from horizon amplitudes at
a base stage; extend in the primary parameter by keeping their
laboratory profiles fixed. Verify their direct radiation on the
whole panel ranges needed for steering. This provides `Probe.Theory`.

Locator: SB Ab1.2 (direct radiation), Ab1.3–5 (layer stress on E).
We use the launch renderer to get regularity, then propagate by
elementary trajectory formulas to verify the required direct values.
The real-energy E packet lemma is the input through `EPacketAPI`.
Here reduce stress to beam moments, appeal to the propagation and
moment-to-profile results in Routes, and control the chart change
for the small pre-layer stress in the overlap.

For I control use a variant in the spirit of Ab1, in place of
high-degree steering via SB Xb2.3: also probe a layer on I, with
separate zeroth and first angular moments. Use a fresh positive
energy band converging to zero; trajectories turn close to the
horizon and the gas vanishes all the way from the past center up to
the thin layer. The resulting probes are not first-order variations of the
*root*. So we supply a joint square-root lift after adding a positive
isotropic probe, with disjointness control at launch. Users can put
in the fresh gas nonlinearly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Cyl Render Damping Linear Steer Steer.Layer
open Real (exp)
open MeasureTheory

/-! ## Polar projection -/

lemma polar_slot (q θ z : ℝ) (i : Fin 4) :
    arcCov q (polarW θ z) i = fan θ i * cov q z (rawIndex i) := by
  rw [arcCov, dot_polarW]
  fin_cases i
  · change q - z^2/2 = 1 * (-(z^2/2-q))
    rw [one_mul, neg_sub]
  · exact (one_mul (-1:ℝ)).symm
  · exact polarW_zero_slot θ z
  · exact polarW_one_slot θ z

def pick (r : ℝ) (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  r • (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma embed_slot (i : Fin 3) : ∃ j : Fin 4, rawIndex j = i ∧ fan 0 j = 1 := by
  fin_cases i
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, Real.cos_zero⟩

lemma project {F : SO → Mat 4 4} {K : SO → ℝ → ℝ → Mat 4 4}
    {q r : ℝ} {d : SO → ℝ → ℝ}
    (hm : ∀ g, F g = r • ∫ θ in Ioc (-π) π, ∫ z in Ioi (0:ℝ), K g θ z)
    (hint : ∀ g, IntegrableOn (Function.uncurry (K g)) (Ioc (-π) π ×ˢ Ioi 0))
    (hs : ∀ g θ, IntegrableOn (K g θ) (Ioi 0))
    (hk : ∀ g θ i j z, pick r i j (K g θ z) =
      fan θ i * fan θ j *
        monoBeam q (d (g * SO.phase θ)) (rawIndex i) (rawIndex j) z) :
    (∀ g, HasMoments q (d g)) ∧ Projects F (beam q d) := by
  have ha g : IntegrableOn (fun θ => ∫ z in Ioi (0:ℝ), K g θ z) (Ioc (-π) π) :=
    Integrable.integral_prod_left (f := Function.uncurry (K g))
      (by rw [Measure.prod_restrict]; exact hint g)
  have hπ : -π ≤ π := by linarith only [Real.pi_pos]
  have he g i j : readout (beam q d) g i j =
      fun θ => pick r i j (∫ z in Ioi (0:ℝ), K g θ z) := by
    funext θ
    rw [← (pick ..).integral_comp_comm (hs g θ), funext (hk g θ i j), integral_const_mul]
    rfl
  refine ⟨fun g i j => ?_, fun g i j => ?_, fun g i j => ?_⟩
  · obtain ⟨i, rfl, hi⟩ := embed_slot i
    obtain ⟨j, rfl, hj⟩ := embed_slot j
    have h := hk g 0 i j
    simp only [SO.phase_zero, mul_one, hi, hj, one_mul] at h
    rw [← funext h]
    exact (pick ..).integrable_comp (hs g 0)
  · rw [he, intervalIntegrable_iff_integrableOn_Ioc_of_le hπ]
    exact (pick ..).integrable_comp (ha g)
  · rw [hm, he, intervalIntegral.integral_of_le hπ,
      (pick ..).integral_comp_comm (ha g)]; rfl

variable {k n : ℕ} {S : Stage} {Fd D : Launch}

/-- Stages used to make probes. -/
structure Desk (n : ℕ) (S : Stage) : Prop extends S.Valid n where
  high : 8 ≤ n
  detune : S.m = 0
  slow : S.shot.κ ≤ 1e-25
  gentle : Gentle n S.g

abbrev bulb (S : Stage) (Fd D : Launch) := Gas.light S.g (combined S Fd D)

structure Lit (n : ℕ) (S : Stage) (Fd D : Launch) : Prop extends Desk n S where
  sol : Gas.Sol S.g (combined S Fd D) (bulb S Fd D)
  sim : ∀ b : ℝ, 0 < b → ∀ x, x ≠ 0 → bulb S Fd D (b • x) = bulb S Fd D x

namespace Lit

variable (h : Lit n S Fd D)
include h

lemma cont {x} (hx : x ≠ 0) :
    ∀ k, k ≠ 0 → ContinuousAt (Gas.phys (bulb S Fd D) x) k := by

  intro k hk
  have h1 := rad_pos_iff.mpr hx
  have h2 := rad_pos_iff.mpr hk
  have hc : ContinuousAt dir k :=
    (continuous_rad.continuousAt.inv₀ h2.ne').smul continuousAt_id
  exact ((h.sol.phase.contDiffAt hx).continuousAt.comp (f := fun p => (x, dir p))
      (continuousAt_const.prodMk hc)).div
    (continuousAt_const.mul (continuous_rad.continuousAt.pow 4))
    (mul_ne_zero (pow_ne_zero _ h1.ne') (pow_ne_zero _ h2.ne'))

lemma radiates [PlayAPI] {G : Radial} {U : Set ℝ} {P : Panel} {σ : ℝ} {q : ℝ → ℝ}
    (he : ∀ y ∈ U, q y = G.q y)
    (hd : ∀ y ∈ U, deriv q y = -G.k y)
    (hs : ∀ y ∈ U, P.Station q σ (met S.g) y)
    (hv : ∀ y ∈ U, ∀ g, View (met S.g (P.atFrame (0, y) g)) (P.frame (0, y) g)
      (q y) ((G.R y)^2)⁻¹ σ) :
    Radiates G (P.reduced q σ (bulb S Fd D)) (field P (direct S Fd D)) U := by
  have slice y (hy : y ∈ U) :
      let d := density (G.R y) (P.reduced q σ (bulb S Fd D) y)
      (∀ g, HasMoments (G.q y) (d g)) ∧
      Projects (field P (direct S Fd D) y) (beam (G.q y) d) := by
    have hp g := (hv y hy g).polar (Gas.promote_homo 2 _ _) (h.cont ((hs y hy).ne 0 g))
    refine project (fun g => (hp g).tensor_polar) (fun g => (hp g).polar_integrable)
      (fun g => (hp g).polar_slice) ?_
    intro g θ i j z
    have reg := ((hs y hy).regular 0 g).of_le (by decide : (1:ℕ∞ω) ≤ 2)
    rw [inv_inv]
    change (G.R y)^2 * polarKernel _ _ _ (Gas.phys _ _) _ _ i j = _
    rw [reg.polarKernel_reduced, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, polar_slot, polar_slot, monoBeam, density, he y hy]
    ring
  refine ⟨⟨fun y hy => (slice y hy).1, fun y hy => (slice y hy).2⟩, ?_⟩
  intro x θ z t d hu _ hx hθ hz g
  have ha : Panel.Advects q x θ z t d :=
    ⟨by rwa [he _ hu], hθ, by rwa [hd _ hu]⟩
  have hs' := hs _ hu
  rw [← mul_assoc]
  refine ha.reduced_deriv hs' h.sim
    ((h.sol.phase.contDiffAt (hs'.ne _ _)).differentiableAt (by simp))
    (h.sol.forced _ _ (hs'.ne _ _) (rad_pos_iff.mp ?_))
  rw [hs'.rad_rayDir]
  exact zero_lt_one

end Lit

/-! ## Panel ranges at the double -/

namespace Desk

variable (h : Desk n S)
include h

lemma incomingI : Incoming S.shot.I S.c (S.Y-S.h) :=
  incoming h.double.toFrozen (h.slow.trans_lt (by norm_num))

lemma midI : S.mid ∈ Ioo S.c (S.Y-S.h) := ⟨h.mid_lo, h.mid_hi⟩

lemma zero : S.h = 0 := h.double.h_zero h.detune.ge

lemma low {x} (hx : 0 ≤ x) : -1.5*S.b < x := by linarith only [hx, h.b_pos]

lemma allowed {x} (hx : 0 ≤ x) : -(2*S.b) < x := by linarith only [hx, h.b_pos]

lemma agree {x} (hx : x ∈ Ico 0 (S.Y-S.c)) : S.qE =ᶠ[𝓝 x] S.shot.E.q :=
  Eventually.mono (Ioo_mem_nhds (h.low hx.1) hx.2) (fun _ hx => h.qE_eq hx.1 hx.2)

lemma sideE : OpenSide S.shot.E 0 (S.Y-S.c) where
  zero := h.double.value.trans h.detune
  pos x hx := h.double.qE_pos x (h.zero.trans_lt hx.1) hx.2
  deriv x hx := (h.double.frozenE x (h.allowed hx.1) hx.2).dq

lemma midE : S.Y-S.mid ∈ Ioo 0 (S.Y-S.c) :=
  ⟨by linarith only [h.mid_hi, h.zero], sub_lt_sub_left h.mid_lo _⟩

omit h in
lemma up : (n:ℕ∞ω) ≤ ((n+2 : ℕ):ℕ∞ω) := by
  exact_mod_cast Nat.le_add_right n 2

lemma cdI (y) (hy : y ∈ Ico S.c (S.Y-S.h)) : ContDiffAt ℝ n S.shot.I.q y :=
  (h.qI_cd hy.2).of_le up

lemma cdE (x) (hx : x ∈ Ico 0 (S.Y-S.c)) : ContDiffAt ℝ n S.shot.E.q x :=
  ((h.qE_cd hx.2).of_le up).congr_of_eventuallyEq (h.agree hx).symm

lemma height : S.height 0.09 < S.c := by
  rw [h.height_mark (by norm_num)]
  exact add_lt_of_neg_right _ (by norm_num)

end Desk

namespace Lit

variable (h : Lit n S Fd D)
include h

lemma i [PlayAPI] :
    Radiates S.shot.I (S.reducedI (bulb S Fd D)) (fieldI S (direct S Fd D)) (Iio (S.Y-S.h)) := by
  refine h.radiates (fun _ _ => rfl) (fun y hy => (h.double.frozenI y hy).dq.deriv)
    (fun _ hy => h.stationI hy) (fun y hy g => ?_)
  have hv := h.viewI (t := (0, y)) hy g
  simpa only [Stage.aI, neg_zero, Real.exp_zero, one_div, inv_pow] using hv

lemma e [PlayAPI] :
    Radiates S.shot.E (S.reducedE (bulb S Fd D)) (fieldE S (direct S Fd D)) (Ico 0 (S.Y-S.c)) := by
  refine h.radiates (fun _ hx => (h.agree hx).eq_of_nhds) (fun x hx =>
    (h.agree hx).deriv_eq.trans (h.sideE.deriv x hx).deriv)
    (fun _ hx => h.stationE hx.2) (fun x hx g => ?_)

  have hx0 := h.radius_e_anti.antitone hx.1
  rw [h.radius_zero] at hx0
  have hv := h.viewE' (t := (0, x)) hx.2 (hx0.trans (by norm_num)) g
  simpa only [Stage.aE, neg_zero, Real.exp_zero, one_div, inv_pow, h.RE_eq (h.low hx.1) hx.2] using hv

lemma pageI (e g) :
    page S.shot.I (S.reducedI (bulb S Fd D)) S.mid e g =
    S.labFactor e * S.labeled (combined S Fd D) 0 g e := by
  refine (h.reducedI_lab _ g e).trans ?_
  rw [show (fun x => bulb S Fd D (tx 0 x)) = combined S Fd D from funext h.sol.trace]

lemma pageE (e g) :
    page S.shot.E (S.reducedE (bulb S Fd D)) (S.Y-S.mid) e g =
    exp (-S.shot.w S.mid)^2 *
      (S.labFactor (-e) * S.labeled (combined S Fd D) 0 (g * SO.phase π) (-e)) := by
  rw [page, ← (h.agree ⟨h.midE.1.le, h.midE.2⟩).eq_of_nhds]
  refine (h.reducedE_lab h.sim g e).trans ?_
  rw [show (fun x => bulb S Fd D (tx 0 x)) = combined S Fd D from funext h.sol.trace]

/-! ## Stress comparison on the overlap -/

lemma shift {x} (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    direct S Fd D (a • x) = (a^2)⁻¹ • direct S Fd D x := by
  have eq : Gas.phys (bulb S Fd D) (a • x) = (a^2)⁻¹ • Gas.phys (bulb S Fd D) x := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, Gas.phys, Gas.phys,
      h.sim a ha x hx, rad_smul, abs_of_pos ha, mul_pow, mul_assoc]
    ring
  change Gas.tensor (EAlg.mat (S.g (a • x))) (Gas.phys (bulb S Fd D) (a • x)) = _
  rw [h.css ha, eq, Gas.tensor_smul]
  rfl

lemma match_field {y} (hy : y ∈ Ioo S.c (S.Y-S.h)) (g) :
    fieldI S (direct S Fd D) y g =
    pull (fieldE S (direct S Fd D) (S.Y-y) g) (swapFrame (S.qI y)) := by
  let u := ((0:ℝ), S.Y-y)
  have hr : u.2 < S.Y-S.c := sub_lt_sub_left hy.1 _
  rw [fieldI, field, h.atFrame_match hy.1 hy.2, h.frame_match hy.1 hy.2, pull_mul]
  congr 1
  rw [sub_eq_add_neg (0:ℝ), S.similarE.frame (h.regE hr g), S.similarE u,
    h.shift ((h.stationE hr).ne _ _) (Real.exp_pos _),
    pull_smul, smul_pull, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rfl

omit h in
lemma swap_bound (q : ℝ) : ‖swapFrame q‖^2 ≤ 1+(q^2)⁻¹ := by
  have hr : ‖swapFrame q‖ ≤ max 1 |q⁻¹| := by
    refine (Matrix.norm_le_iff (by positivity)).mpr (fun i j => ?_)
    have h1 : ‖(1:ℝ)‖ ≤ max 1 |q⁻¹| := by rw [norm_one]; exact le_max_left ..
    have h2 : ‖-(1:ℝ)‖ ≤ max 1 |q⁻¹| := by rwa [norm_neg]
    have h3 : ‖-q⁻¹‖ ≤ max 1 |q⁻¹| := by rw [norm_neg]; exact le_max_right ..
    have h0 : ‖(0:ℝ)‖ ≤ max 1 |q⁻¹| := by rw [norm_zero]; positivity
    fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3

  refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans ?_
  rcases max_choice 1 |q⁻¹| with h|h <;> rw [h]
  · rw [one_pow]; exact le_add_of_nonneg_right (by positivity)
  · rw [sq_abs, inv_pow]; exact le_add_of_nonneg_left zero_le_one

lemma blackI [PlayAPI] (hv : ∀ e, 0 < e →
    page S.shot.I (S.reducedI (bulb S Fd D)) S.mid e = 0) :
    EarlyI S (direct S Fd D) S.c 0 :=
  fun _ hy => h.incomingI.black h.i.rides h.i.toBeams h.midI le_rfl
    (fun e he _ => hv e he) hy

lemma earlyE {t : ℝ} (htY : t^19 < (S.Y-S.c)/4)
    (ht : 16*(2*π*t^110) ≤ t^100)
    (hi : EarlyI S (direct S Fd D) S.c 0)
    (he : ∀ x ∈ Ico (t^19) (S.Y-S.c), ∀ g,
      (1+((S.shot.E.q x)^2)⁻¹) * ‖fieldE S (direct S Fd D) x g‖ ≤ 2*π*t^110) :
    EarlyE S (direct S Fd D) (t^19) (t^100) := by
  have ht0 : 0 ≤ t^100 := by positivity
  constructor
  · intro y hy g
    rcases le_or_gt y S.c with yl|yl
    · exact (hi y yl g).trans ht0
    have yu : y < S.Y-S.h := by linarith only [h.zero, h.length_large, hy]
    have hh := he (S.Y-y)
      ⟨by linarith only [hy, htY], sub_lt_sub_left yl _⟩ g
    rw [(h.double.matching y yl yu).q] at hh
    rw [h.match_field ⟨yl, yu⟩]
    refine (norm_pull_le ..).trans (le_trans ?_ ht)
    rw [mul_assoc, mul_comm ‖_‖, show ((4:ℕ):ℝ)^2 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (swap_bound _) (norm_nonneg _)).trans hh)
      (by norm_num)
  · intro x hx g
    have hh := he x ⟨hx.1, by linarith only [hx.2, h.length_large]⟩ g
    refine (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity))).trans (hh.trans ?_)
    linarith only [ht, ht0]

end Lit

structure Grouping (n : ℕ) (s : ℝ → Stage) : Prop where
  desk : ∀ p, Desk n (s p)
  smooth : ∀ p, Stage.SmoothAt n s p

variable {s : ℝ → Stage} {p : ℝ}

lemma Grouping.lit [Gas.CoreAPI] (h : Grouping n s) {Fd D : ℝ → Launch}
    (hf : PhaseAt 1 n Fd p) (hd : PhaseAt 2 n D p) :
    Lit n (s p) (Fd p) (D p) := by
  have hs := (h.smooth p).seedAt (Eventually.of_forall (fun p => (h.desk p).toValid))
  have ha : PhaseAt 2 n (fun p => combined (s p) (Fd p) (D p)) p :=
    ((hs.snd.mul hf).smul (contDiffAt_const (c := (2:ℝ)))).add hd
  have hn := (h.desk p).high
  have hg := Gas.sound_of_echo hn Nat.one_pos (hs.fst.css.loops 1).echo
    (hs.fst.of_le hn).isCd (h.desk p).gentle
  refine ⟨h.desk p, hg.sol ((ha.of_le (by omega)).mem (by decide)), ?_⟩
  intro b hb x _
  have eq := (hg.law₂ ((ha.of_le hn).mem (by decide))).dilate_output hb
  rw [(hs.fst.css.prod ha.css) b hb] at eq
  exact congrFun (congrArg Prod.fst eq) x

/-! ## Installation -/

def install (j : ℕ) (S : Stage) (f : Ink) : Launch :=
  fun x v => Gas.chi (rad v)^j * S.roll (fun _ g e => f e g) x v

variable {j m : ℕ} {f : Ink} {x v : V 3} {a b e : ℝ} {g : SO}

lemma install_off (h : ¬ S.OnBand univ x v) : install j S f x v = 0 := by
  rw [install, Stage.roll_zero h, mul_zero]

lemma recipe (h : Desk n S) (j) (f : Ink)
    (he : S.lab a g e = (x, dir v)) :
    install j S f x v = Gas.chi (rad v) ^ (j+1) * f e g := by
  rw [install, h.roll_eq _ he, pow_succ, mul_assoc]

lemma install_energy (h : Desk n S) (he : S.lab a g e = (x, dir v)) :
    energy S x v = e := by
  have hh := h.extend_lab (fun _ _ e => e) a g e
  rw [he] at hh
  exact hh

lemma on_lab (h : Desk n S) (j) (f : Ink) (a g e) :
    install j S f (S.lab a g e).1 (S.lab a g e).2 = f e g := by
  rw [recipe h j f (a := a) (g := g) (e := e) (by rw [h.dir_lab]),
    h.rad_lab, Gas.chi_one, one_pow, one_mul]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma phase_install (j) {s : Z → Stage} {F : Z → Ink} {w : Z}
    (h : ∀ q, Desk n (s q)) (hs : Stage.SmoothAt n s w)
    (hoff : ∀ q e, e ∉ Icc a b → F q e = 0)
    (hd : ∀ x v : V 3,
      Stage.SmoothLabels n (fun y _ g e => F y.1 e g) (w, x, v)) :
    PhaseAt (j+1) n (fun q => install j (s q) (F q)) w where
  smooth {x v} hx := by
    refine (((Gas.contDiff_chi_rad.of_le (Stage.nat_le_top _)).contDiffAt.comp _
      contDiffAt_snd.snd).pow j).mul ?_
    refine hs.cd_roll_family (Eventually.of_forall (fun q => (h q).toValid))
      (f := fun q _ g e => F q e g) le_rfl hx (M := max (-a) b) (Eventually.of_forall ?_) (hd x v)
    intro q _ g e hn
    have he : e ∈ Icc a b := by
      by_contra he; exact hn (congrFun (hoff q e he) g)
    exact abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans he.1, he.2.trans (le_max_right ..)⟩
  prop := Eventually.of_forall fun q => by
    refine ⟨funext (fun v => install_off ?_), fun c hc => ?_, fun x => ?_⟩
    · rintro ⟨a, g, e, -, he⟩
      exact (h q).lab_fst_ne a g e (congrArg Prod.fst he)
    · funext x v
      rw [dilate_apply, install, (h q).roll_css _ hc]; rfl
    · unfold install Stage.roll
      simp_rw [← mul_assoc, ← pow_succ]
      exact Gas.Profile.mk _

structure Design (n m : ℕ) (a b : ℝ) (f : Ink) : Prop where
  poly : ∀ e, APoly m (f e)
  off : ∀ e, e ∉ Icc a b → f e = 0
  reg : ∀ g e, e ∈ Icc a b → ContDiffAt ℝ n (fun y => f y g) e

namespace Design

lemma regular (h : Design n m a b f) (g e) :
    ContDiffAt ℝ n (fun y => f y g) e := by
  by_cases he : e ∈ Icc a b
  · exact h.reg g e he
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      (Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds he)
        (fun y hy => congrFun (h.off y hy) g))

lemma eval (h : Design n m a b f) {e : Z → ℝ} {g : Z → SO} {x : Z}
    (he : ContDiffAt ℝ n e x)
    (hg : ContDiffAt ℝ n (fun z => (g z).1) x) :
    ContDiffAt ℝ n (fun z => f (e z) (g z)) x :=
  IsPoly.contDiffAt_eval (a := fun z => f (e z)) (g := g)
    (Eventually.of_forall (fun _ => h.poly _))
    (fun g => (h.regular g _).comp x he) (fun i => hg.matrix_elem i.1 i.2)

lemma phase (h : Design n m a b f) (hs : Grouping n s) (j p) :
    PhaseAt (j+1) n (fun p => install j (s p) f) p :=
  phase_install j hs.desk (hs.smooth p) (fun _ => h.off) (fun _ _ _ _ _ _ hg he => h.eval he hg)

lemma transported (h : Design n m a b f) {G : Radial} {c L Y : ℝ} (ha : 0 < a)
    (hs : OpenSide G c Y) (hq : ∀ y ∈ Ico c Y, ContDiffAt ℝ n G.q y)
    (hL : L ∈ Ioo c Y) :
    Design n m a b (shoot G c L f) where
  poly e := ((h.poly e).rot_right _).const_mul _
  off e he := shoot_off (h.off e he)
  reg g e he := by
    obtain ⟨cg, cd⟩ := hs.shoot_cd hq hL (ha.trans_le he.1)
    exact cg.exp.mul (h.eval (g := fun e => g * SO.arc (-drift G c L e)) contDiffAt_id
      ((contDiffAt_const (c := g.1)).matrix_mul (SO.contDiff_arc.contDiffAt.comp e cd.neg)))

end Design

lemma labI (h : Desk n S) (f : Ink) (u g e) :
    S.labeled (combined S 0 (install 1 S f)) u g e = f e g := by
  rw [combined, mul_zero, smul_zero, zero_add]; exact on_lab h 1 f u g e

lemma labE (h : Desk n S) (f : Ink) (u g e) :
    S.labeled (combined S (install 0 S f) 0) u g e = 2*(S.labBrightness e * f e g) := by
  rw [combined, add_zero]
  change 2*(S.launch _ _ * install 0 S f _ _) = _
  rw [h.launch_lab, on_lab h]

/-! ## E-probe in a lit band -/

variable {t C : ℝ} {A : SO → ℝ} {B : SO → V 2}

section E

lemma blank_E [PlayAPI] (hl : Lit n S (install 0 S f) 0)
    (hd : Design n m a b f) (hb : b ≤ 0) :
    EarlyI S (direct S (install 0 S f) 0) S.c 0 := by
  refine hl.blackI (fun e he => ?_)
  funext g
  rw [hl.pageI, labE hl.toDesk, hd.off e (fun he' => he.not_ge (he'.2.trans hb)),
    Pi.zero_apply, mul_zero, mul_zero, mul_zero]

lemma input_E [Gas.CoreAPI] [PlayAPI] (h : Grouping n s) (hn : k ≤ n)
    (hd : Design n m a b f) (hb : b ≤ 0) :
    Input k s p m (fun p => install 0 (s p) f) 0 where
  phaseFd := (hd.phase h 0 p).of_le hn
  phaseD := PhaseAt.zero
  area := Eventually.of_forall (by
    rintro p x v ⟨u, g, e, ⟨he, -⟩, heq⟩
    rw [recipe (h.desk p) 0 f heq, hd.off e (fun he' => he.not_ge (he'.2.trans hb)),
      Pi.zero_apply, mul_zero])
  poly := Eventually.of_forall (by
    intro p
    refine ⟨fun u e => ?_, fun x v hv => ?_⟩
    · change APoly m (fun g => (s p).labeled (combined _ _ 0) u g e)
      simp_rw [labE (h.desk p)]
      exact ((hd.poly e).const_mul _).const_mul _
    · rw [Pi.zero_apply, combined, add_zero]
      change 2*(_ * install 0 (s p) f x v) = _
      rw [install_off hv, mul_zero, mul_zero])
  early := Eventually.of_forall (fun p _ hy =>
    blank_E (h.lit (hd.phase h 0 p) PhaseAt.zero) hd hb _ (hy.trans (h.desk p).height.le))

lemma lit_band (h : Desk n S) :
    ∃ a b, 0 < a ∧ a < b ∧ ∀ e ∈ Icc a b, 0 < S.labBrightness (-e) := by
  obtain ⟨a, ha, hp⟩ := h.exists_lit_interval
  obtain ⟨_, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨b, hb, hbu⟩ := exists_between hu
  exact ⟨a, b, (by norm_num : (0:ℝ) ≤ 1000).trans_lt ha.1, hb,
    fun _ he => hs ⟨hl.trans_le he.1, he.2.trans_lt hbu⟩⟩

lemma invert_E (h : Desk n S)
    (ha : ∀ e ∈ Icc a b, 0 < S.labBrightness (-e))
    (hd : Design n m a b f) :
    ∃ u, Design n m (-b) (-a) u ∧
      (Lit n S (install 0 S u) 0 →
        page S.shot.E (S.reducedE (bulb S (install 0 S u) 0)) (S.Y-S.mid) = f) := by
  let d (e : ℝ) := exp (-S.shot.w S.mid)^2 * S.labFactor e * (2*S.labBrightness e)
  have hp (e) (he : -e ∈ Icc a b) : 0 < d e :=
    mul_pos (mul_pos (by positivity) (h.labFactor_pos e))
      (mul_pos (by norm_num) (by simpa only [neg_neg] using ha (-e) he))
  have cd : ContDiff ℝ n d :=
    (contDiff_const.mul h.cd_labFactor).mul (contDiff_const.mul h.cd_labBrightness)
  let u : Ink := fun e g => (d e)⁻¹ * f (-e) (g * (SO.phase π)⁻¹)
  have iff (e) : e ∈ Icc (-b) (-a) ↔ -e ∈ Icc a b := by
    simp only [mem_Icc, le_neg, neg_le, and_comm]
  refine ⟨u, ⟨fun e => ((hd.poly _).rot_right _).const_mul _,
    fun e he => ?_, fun g e he =>
      (cd.contDiffAt.inv (hp e ((iff e).mp he)).ne').mul
        ((hd.regular _ _).comp e contDiffAt_id.neg)⟩, fun hl => ?_⟩
  · funext g; unfold u
    rw [hd.off _ (mt (iff e).mpr he), Pi.zero_apply, mul_zero]; rfl
  · funext e g
    rw [hl.pageE, labE h]
    rw [show ∀ x, exp (-S.shot.w S.mid)^2 * (S.labFactor (-e) *
      (2 * (S.labBrightness (-e) * x))) = d (-e) * x from fun x => by unfold d; ring]
    unfold u
    rw [neg_neg, mul_inv_cancel_right]
    by_cases he : e ∈ Icc a b
    · exact mul_inv_cancel_left₀ (hp (-e) (by rwa [neg_neg])).ne' _
    · rw [hd.off e he, Pi.zero_apply, mul_zero, mul_zero]

lemma Grouping.packedE [Gas.CoreAPI] [PlayAPI] [EPacketAPI]
    (h : Grouping n s) (hn : k ≤ n)
    (p : ℝ) (hA : Target m A B) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ Fd, Input k s p m Fd 0 ∧
        (∀ᶠ p in 𝓝 p, EarlyI (s p) (direct (s p) (Fd p) 0) (s p).c 0) ∧
        EarlyE (s p) (direct (s p) (Fd p) 0) (t^19) (t^100) ∧
        Profile 1 0 t C A B (fieldE (s p) (direct (s p) (Fd p) 0)) := by
  have hs := h.desk p
  have hy := hs.length_large
  have geom := hs.double
  rw [hs.detune] at geom
  have h4 : 4 ≤ (n:ℕ∞ω) := by exact_mod_cast le_trans (by decide : 4 ≤ 8) hs.high
  obtain ⟨a, b, ha, hab, hv⟩ := lit_band hs
  obtain ⟨C, _, pack⟩ := EPacketAPI.exists_good geom hs.slow
    ((hs.cdE 0 ⟨le_rfl, by linarith only [hy]⟩).of_le h4) ha hab
    geodesic_flow (poly_A hA) (poly_b0 hA)
  have hc : 1 ≤ max 2 C := le_trans (by norm_num) (le_max_left ..)
  refine ⟨_, one_le_mul_of_one_le_of_one_le one_circle hc, ?_⟩
  have hq : 0 < ((s p).Y-(s p).c)/4 := by linarith only [hy]
  filter_upwards [pack, self_mem_nhdsWithin,
    (tiny_pow 19 (by decide)).eventually (gt_mem_nhds hq),
    (tiny_pow 10 (by decide)).eventually (gt_mem_nhds (show 0 < 1/(32*π) by positivity))]
    with t hex ht htY htx
  obtain ⟨f, hf⟩ := hex
  have hd : Design n m a b f :=
    ⟨hf.poly, fun e he => funext (hf.van e he),
      fun g _ _ => ((hf.smooth g).of_le (Stage.nat_le_top n)).contDiffAt⟩
  obtain ⟨u, hu, hpage⟩ := invert_E hs hv (hd.transported ha hs.sideE hs.cdE hs.midE)
  have ha0 := neg_nonpos.mpr ha.le
  have lit x := h.lit (hu.phase h 0 x) PhaseAt.zero
  have hi x := blank_E (lit x) hu ha0
  obtain ⟨hp, he⟩ := packet_reached hs.sideE (lit p).e.rides (lit p).e.toBeams
    hs.midE (hpage (lit p)) hA ha ht (by linarith only [htY, hq]) hf
  refine ⟨_, input_E h hn hu ha0, Eventually.of_forall hi,
    (lit p).earlyE htY ?_ (hi p) he, hp⟩
  rw [show 16*(2*π*t^110) = t^100 * (t^10*(32*π)) by ring]
  exact mul_le_of_le_one_right (by positivity) ((lt_div_iff₀ (by positivity)).mp htx).le

end E

/-! ## I-probe opening a fresh band -/

def Clear (S : Stage) (b : ℝ) : Prop :=
  2*b^2 < - S.qI (S.height 0.09)

lemma Grouping.clear (h : Grouping n s) (p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 p, Clear (s p) (t^10) := by
  have ha := h.desk p
  have hs := h.smooth p
  have ch : ContinuousAt (fun x => (s x).height 0.09) p :=
    (hs.height (by norm_num)).continuousAt.comp (f := fun x => (x, 0.09))
      (continuousAt_id.prodMk continuousAt_const)
  have cq : ContinuousAt (fun x => -(s x).qI ((s x).height 0.09)) p :=
    ((hs.qI (ha.height.trans ha.incomingI.end_lt)).continuousAt.comp
      (f := fun x => (x, (s x).height 0.09))
      (continuousAt_id.prodMk ch)).neg
  have tq : Tendsto (fun t : ℝ => 2*(t^10)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (2:ℝ)) |>.mul ((tiny_pow 10 (by decide)).pow 2)
  filter_upwards [tq.eventually
    (gt_mem_nhds (neg_pos.mpr (ha.double.qI_neg _ ha.height)))] with t ht
  exact cq.eventually (lt_mem_nhds ht)

lemma input_I [Gas.CoreAPI] [PlayAPI] (h : Grouping n s) (hn : k ≤ n)
    (hd : Design n m b (2*b) f) (hc : ∀ᶠ p in 𝓝 p, Clear (s p) b) :
    Input k s p m 0 (fun p => install 1 (s p) f) where
  phaseFd := PhaseAt.zero
  phaseD := (hd.phase h 1 p).of_le hn
  area := Eventually.of_forall (fun _ _ _ _ => rfl)
  poly := Eventually.of_forall (by
    intro p
    refine ⟨fun u e => ?_, fun x v hv => ?_⟩
    · change APoly m (fun g => (s p).labeled (combined _ 0 _) u g e)
      simp_rw [labI (h.desk p)]
      exact hd.poly e
    · rw [Pi.zero_apply, combined, mul_zero, smul_zero, zero_add, install_off hv])
  early := hc.mono (by
    intro p hc y hy
    have ha := h.desk p
    have hl := h.lit PhaseAt.zero (hd.phase h 1 p)
    refine ha.incomingI.blackout hl.i ha.midI ha.height.le hc ?_ hy
    intro e he
    funext g
    rw [hl.pageI, labI ha, hd.off e (fun h => he.not_ge h.2), Pi.zero_apply, mul_zero])

/-- Launch realizing a flash on the I horizon. -/
def tint (S : Stage) (t : ℝ) (w : SO → ℝ) : Ink :=
  fun e g => (S.labFactor e)⁻¹ *
    shoot S.shot.I S.c S.mid (flash t w) e g

variable {w : SO → ℝ} {M r : ℝ}

lemma tint_design (h : Desk n S) (ht : 0 < t) (hw : APoly m w) :
    Design n m (t^10) (2*t^10) (tint S t w) := by
  have hd : Design n m (t^10) (2*t^10) (flash t w) :=
    ⟨fun _ => hw.const_mul _, fun _ => flash_off ht w, fun _ _ _ =>
      ((((bump_reg _).of_le (Stage.nat_le_top n)).pow 2).mul contDiff_const).contDiffAt⟩
  have hs := hd.transported (by positivity) h.incomingI.toOpenSide h.cdI h.midI
  refine ⟨fun e => (hs.poly e).const_mul _, fun e he => ?_,
    fun g e he => (h.cd_labFactor.contDiffAt.inv (h.labFactor_pos e).ne').mul (hs.reg g e he)⟩
  funext g
  rw [tint, hs.off e he, Pi.zero_apply, mul_zero]

lemma Lit.tint_page (h : Lit n S 0 (install 1 S (tint S t w))) :
    page S.shot.I (S.reducedI (bulb S 0 (install 1 S (tint S t w)))) S.mid =
    shoot S.shot.I S.c S.mid (flash t w) := by
  funext e g
  rw [h.pageI, labI h.toDesk, tint, mul_inv_cancel_left₀ (h.labFactor_pos e).ne']

def shade (S : Stage) (w : SO → ℝ) (M r : ℝ) : Ink :=
  fun e g => (S.labFactor e)⁻¹ *
    shoot S.shot.I S.c S.mid (fun _ g => M + r*w g) e g

def root (S : Stage) (t : ℝ) (w : SO → ℝ) (M r : ℝ) : Ink :=
  fun e g => bump (t^10) e * √(shade S w M r e g)

lemma root_off (ht : 0 < t) (he : e ∉ Icc (t^10) (2*t^10)) :
    root S t w M r e = 0 := by
  funext g
  rw [root, bump_off (by positivity) he, zero_mul]; rfl

lemma shade_pos (h : Desk n S) (hl : Loose w M) (hr : |r| < 1) (e g) :
    0 < shade S w M r e g := by
  have hp g : 0 < M + r*w g :=
    neg_lt_iff_pos_add.mp (lt_of_le_of_lt (neg_le_abs _) (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.le).trans_lt (hl.bound g)))
  exact mul_pos (inv_pos.mpr (h.labFactor_pos _)) (mul_pos (Real.exp_pos _) (hp _))

lemma root_sq (h : Desk n S) (hl : Loose w M) (hr : |r| < 1) (e g) :
    (root S t w M r e g)^2 = tint S t (fun _ => M) e g + r * tint S t w e g := by
  rw [root, mul_pow, Real.sq_sqrt (shade_pos h hl hr e g).le]
  unfold shade tint shoot flash
  ring

lemma root_reg (h : Desk n S) (hl : Loose w M) (hw : APoly m w) (ht : 0 < t)
    {r e : Z → ℝ} {g : Z → SO} {z : Z} (hr : |r z| < 1)
    (dr : ContDiffAt ℝ n r z) (dg : ContDiffAt ℝ n (fun x => (g x).1) z)
    (de : ContDiffAt ℝ n e z) :
    ContDiffAt ℝ n (fun x => root S t w M (r x) (e x) (g x)) z := by
  by_cases he : e z ∈ Icc (t^10) (2*t^10)
  · have he0 : 0 < e z := lt_of_lt_of_le (by positivity) he.1
    obtain ⟨cg, cd⟩ := h.incomingI.toOpenSide.shoot_cd h.cdI h.midI he0
    have cm : ContDiffAt ℝ n (fun x =>
        w (g x * SO.arc (-drift S.shot.I S.c S.mid (e x)))) z :=
      hw.contDiffAt (g := fun x => g x * SO.arc (-drift S.shot.I S.c S.mid (e x)))
        (fun i => (dg.matrix_mul
          (SO.contDiff_arc.contDiffAt.comp z (cd.neg.comp z de))).matrix_elem i.1 i.2)
    have cs : ContDiffAt ℝ n (fun x => shade S w M (r x) (e x) (g x)) z :=
      ((h.cd_labFactor.contDiffAt.inv (h.labFactor_pos _).ne').comp z de).mul
        ((cg.exp.comp z de).mul (contDiffAt_const.add (dr.mul cm)))
    exact (((bump_reg _).of_le (Stage.nat_le_top n)).contDiffAt.comp z de).mul
      (cs.sqrt (shade_pos h hl hr _ _).ne')
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      ((de.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds he)).mono
        (fun _ he => congrFun (root_off ht he) _))

lemma tint_lift (h : Grouping n s) (hn : k ≤ n)
    (hl : Loose w M) (hw : APoly m w) (ht : 0 < t) (ha : 2*t^10 < 0.1) :
    Lift k s p t
      (fun q => install 1 (s q) (tint (s p) t (fun _ => M)))
      (fun q => install 1 (s q) (tint (s p) t w)) := by
  let F (y : ℝ × ℝ) := root (s p) t w M y.2
  refine ⟨fun y => install 0 (s y.1) (F y), Eventually.of_forall ?_⟩
  intro q r hr
  have hp := h.desk p
  have hq := h.desk q
  refine ⟨?_, ?_, ?_⟩
  · refine PhaseAt.of_le (k := n) ?_ hn
    refine phase_install (Z := ℝ × ℝ) (s := fun y => s y.1) (F := F) (w := (q, r))
      (a := t^10) (b := 2*t^10) 0 (fun y => h.desk y.1) ?_ ?_ ?_
    · exact (h.smooth q).comp (p := Prod.fst) (a := (q, r)) contDiffAt_fst
    · exact fun y _ => root_off (S := s p) (M := M) (w := w) (r := y.2) ht
    · intro x v _ g e _ dg de
      exact root_reg (g := g) (e := e) (z := ((q, r), x, v)) (r := fun z => z.1.2)
        hp hl hw ht hr contDiffAt_fst.snd dg de

  · funext x v
    simp only [F, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : (s q).OnBand univ x v
    · obtain ⟨a, g, e, -, he⟩ := hx
      rw [recipe hq 0 _ he, recipe hq 1 _ he, recipe hq 1 _ he, mul_pow, root_sq hp hl hr]
      ring
    · rw [install_off hx, install_off hx, install_off hx, mul_zero, add_zero, sq, mul_zero]
  · intro x v hx
    dsimp only [F] at hx
    have hon : (s q).OnBand univ x v := by
      by_contra he; exact hx (install_off he)
    obtain ⟨a, g, e, -, he⟩ := hon
    have hb : e ∈ Icc (t^10) (2*t^10) := by
      by_contra hb
      exact hx (by rw [recipe hq 0 _ he, root_off ht hb, Pi.zero_apply, mul_zero])
    rw [install_energy hq he]
    exact ⟨⟨a, g, e, ⟨lt_of_lt_of_le (by positivity) hb.1, hb.2.trans_lt ha⟩, he⟩, hb⟩

lemma Grouping.packed [Gas.CoreAPI] [PlayAPI] [EPacketAPI]
    (h : Grouping n s) (hn : k ≤ n) : Packed k s where
  quiet p _ _ := (h.desk p).launch_blank
  e p _ _ _ := h.packedE hn p
  i p m A B ha := by
    have hs := h.desk p
    have hw := poly_style ha
    obtain ⟨M, hl⟩ := loose hw
    obtain ⟨C, hC, hp⟩ := hs.incomingI.flash_layer hs.midI ha hl
    refine ⟨C, hC, ?_⟩
    filter_upwards [hp, h.clear p, self_mem_nhdsWithin,
      (tiny_pow 10 (by decide)).eventually (gt_mem_nhds (show (0:ℝ) < 0.1/2 by norm_num))]
      with t layer clear ht hb
    have hd0 := tint_design hs ht (IsPoly.const (n := 0) M)
    have hd1 := tint_design hs ht hw
    have lit0 := h.lit PhaseAt.zero (hd0.phase h 1 p)
    have lit1 := h.lit PhaseAt.zero (hd1.phase h 1 p)
    obtain ⟨hbnd, hprof⟩ := layer lit0.i lit1.i lit0.tint_page lit1.tint_page
    exact ⟨_, _, input_I h hn hd0 clear, input_I h hn hd1 clear,
      tint_lift h hn hl hw ht (by linarith only [hb]),
      fun y hy g => (hbnd y hy g).trans (by positivity), hprof⟩

public section

theorem makeTheory [Gas.CoreAPI] [PlayAPI] [EPacketAPI] : Theory where
  make k := by
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 8] with n hn hi
    refine ⟨1e-25, by norm_num, ?_⟩
    intro ε he δ W h
    refine Grouping.packed ⟨?_, W.smooth_zero⟩ hn
    intro p
    have hv := W.valid_zero p
    exact ⟨hv, hi, W.m_eq p 0,
      hv.double.κ_small.le.trans ((W.ε_eq p 0).le.trans he.2), (h p).2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Probe.makeTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe
