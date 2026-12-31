module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatReed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Params

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Testing a resonant beat

Passage through zero phase speed. Suppose a distribution-valued primitive
along the ray is silent against the incident beat at both endpoints. Test
along a tube of rays; magnify the time coordinate by the frequency. Microlocal
control of the demodulated derivative, at the covectors given by endpoint
phase differences, supplies rapid tails on this stretched clock. The
fundamental theorem of calculus then gives a Fourier delta, hence vanishing
of the resonant symbol restricted to the speed sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Stab.Port.Beat
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open scoped FastMeasure Probes

open WJ Wind
open scoped Wind.Speed

local notation "X" => V 4

namespace FastSky
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup Sky := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ Sky := inferInstance
scoped instance (priority := 1002) : FiniteDimensional ℝ Sky := inferInstance
end FastSky
open scoped FastSky

open MeasureTheory Laser

/-! ## Integration on the line -/

private lemma ftc_bound {a b ε : ℝ} {f q : ℝ → ℂ}
    (hq : Integrable q)
    (hd : ∀ t ∈ uIcc a b, DifferentiableAt ℝ f t)
    (he : ∀ t, ‖(uIoc a b).indicator (deriv f) t - q t‖ * (1+t^2) ≤ ε) :
    ‖∫ t, q t‖ ≤ ‖f b‖ + ‖f a‖ + ε * ∫ t : ℝ, (1+t^2)⁻¹ := by
  let k := (uIoc a b).indicator (deriv f)
  have m := integrable_inv_one_add_sq.const_mul ε
  have e : ∀ᵐ t ∂volume, ‖k t - q t‖ ≤ ε * (1+t^2)⁻¹ :=
    .of_forall fun t => (le_div_iff₀ (by positivity)).mpr (he t)
  have ik : Integrable k := by
    have mk : Measurable k := (measurable_deriv f).indicator measurableSet_uIoc
    have i : Integrable (k-q) :=
      m.mono' (mk.aestronglyMeasurable.sub hq.aestronglyMeasurable) e
    simpa using i.add hq
  rw [← show (∫ t, k t) - ∫ t, k t - q t = ∫ t, q t by
    rw [integral_sub ik hq, sub_sub_cancel]]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · have i := intervalIntegrable_iff.mpr ((integrable_indicator_iff measurableSet_uIoc).mp ik)
    rw [integral_indicator measurableSet_uIoc,
      ← intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t h => (hd t h).hasDerivAt) i]
    exact norm_sub_le ..
  · rw [← integral_const_mul]; exact norm_integral_le_of_norm_le m e

/-- Zero integral from tracking q on the whole line. -/
lemma zero_from_clock {a b : Hy ℝ} {f : Hy (ℝ → ℂ)} {q : ℝ → ℂ}
    (hd : Ev (∀ t ∈ uIcc a b, DifferentiableAt ℝ f t))
    (ha : ‖f a‖ ≺ 1) (hb : ‖f b‖ ≺ 1)
    (he : ∀ t : Hy ℝ, ‖(uIoc a b).indicator (deriv f) t - q t‖ * (1+t^2) ≺ 1) :
    ∫ t, q t = 0 := by
  by_cases hq : Integrable q
  case neg => exact integral_undef hq
  apply norm_le_zero_iff.mp
  let c := ∫ t : ℝ, (1+t^2)⁻¹
  rw [← show (0:ℝ) + 0 + 0 * c = 0 by simp]
  have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto ((hz.add hz).add (hz.mul_const c))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have small {r : Hy ℝ} (h : r ≺ 1) := (near_zero_iff.mpr h).ev (ge_mem_nhds hε)
  have e : Ev (∀ t, ‖(uIoc a b).indicator (deriv f) t - q t‖ * (1+t^2) ≤ ε) :=
    ev_forall.mpr fun t => small (he t)
  obtain ⟨_,d,u,v,w⟩ := (hd.and (e.and ((small hb).and (small ha)))).exists_point
  exact (ftc_bound hq d u).trans (add_le_add_left (add_le_add v w) _)

/-! ## Complex modulation -/
open scoped Distr.FastComplex
local notation "μ" => ContinuousLinearMap.mul ℝ ℂ

lemma wave_osc (k x) : wave k x = osc (-k * x) := by
  rw [neg_mul, ← mul_neg, osc_wave, neg_neg]

section
variable {u : Sq (Sky → ℂ)} {f : Sky → ℂ} {U : Set Sky} {x : Sky}

lemma cpair_smul (h : ∀ x ∈ U, Weak u x) (hf : Test f U) (c : ℝ) :
    cpair (c • u) f = c • cpair u f := by
  unfold cpair
  rw [← pair_smul h (hf.clm μ)]
  unfold pair eval
  simp only [Pi.smul_apply, map_smul, smul_apply]

variable {b : Budget}
  {σ : Hy ℝ} {p : Hy (Sky → ℝ)} {p₀ : Sky → ℝ} {t : ℝ}

lemma wave_cb (hs : σ ≲[b] 1) (hp : CB b p x 1) :
    CB b (fun y => wave σ (p y)) x 1 := by
  simp only [wave_osc]
  exact osc_cb ((CB.grid_const hs.neg).smul hp).one_mul

lemma wave_near (hs : Near (𝓝 t) σ) (hp : CNear p p₀ x) :
    CNear (fun y => wave σ (p y)) (fun y => wave t (p₀ y)) x := by
  simp only [wave_osc]
  exact sm_osc.cnear.comp ((CNear.const hs.tendsto.neg).beat_bin hp
    (ContinuousLinearMap.mul ℝ ℝ))

end

/-- Modulate the distribution. -/
def pulse (u : Sq (Sky → ℂ)) (σ : ℝ) (p : Sky → ℝ) : Sq (Sky → ℂ) :=
  fun x => wave σ (p x) * u x

lemma cpair_pulse (u : Sq (Sky → ℂ)) σ p f :
    cpair (pulse u σ p) f = cpair u (fun x => wave σ (p x) * f x) :=
  cpair_congr (by intro _ _; rw [pulse, ← mul_assoc, mul_comm (f _) (wave ..)])

section
variable {u v : Hy (Sq (Sky → ℂ))} {w : Sq (Sky → ℂ)} {f : Sky → ℂ}
  {x : Sky} {U : Set Sky}
  {σ : Hy ℝ} {p : Hy (Sky → ℝ)} {p₀ : Sky → ℝ} {t : ℝ}

lemma cpair_near
    (hf : Test f U) (hs : Near (𝓝 t) σ)
    (hp : ∀ x ∈ U, CNear p p₀ x)
    (hw : ∀ x ∈ U, Weak w x)
    (he : ∀ x ∈ U, u ≈ᵈ[.base,x] w) :
    Near (𝓝 (cpair (pulse w t p₀) f)) (cpair (pulse u σ p) f) := by
  simp only [near_nhds_iff, dist_eq_norm_sub]
  refine (DNear.pair_btest (b:=.base) ?_ ?_ (hf.clm μ).btest).strict
  · exact fun x h => (he x h).clm_apply_cnear (hw x h).db ((wave_near hs (hp x h)).clm μ)
  · exact fun x h => ((hw x h).clm_apply ((wave_sm t (hp x h).sm).clm μ)).hweak

lemma cpair_wave [Operations]
    (hf : Test f U) (hp : ∀ x ∈ U, CNear p p₀ x)
    (hu : ∀ x ∈ U, HClean u x (fderiv ℝ p₀ x)) (k : Scale) :
    Rapid k (cpair (pulse u k.K p) f) := by
  refine Rapid.of_eq (.of_forall ?_) (pair_wave_rapid (hf.clm μ).btest hp
    (fun x h => (hu x h).pclean) k)
  intro
  rw [cpair_pulse]
  unfold cpair
  refine congrArg _ (funext fun x => DFunLike.ext _ _ fun z => ?_)
  exact mul_assoc _ _ _

lemma cpair_sign [Operations] {k : Scale}
    (hf : Test f U) (hp : ∀ x ∈ U, CNear p p₀ x)
    (hu : ∀ x ∈ U, HClean u x (fderiv ℝ p₀ x))
    (hs : Ev (|σ| = k.K)) :
    Rapid k (cpair (pulse u σ p) f) := by
  rcases ev_or.mp (hs.mono fun h => (abs_eq (h ▸ abs_nonneg _)).mp h)
    with h|h
  · exact Rapid.of_eq (h.mono fun e => by rw [e]) (cpair_wave hf hp hu k)
  refine Rapid.of_eq ?_ (cpair_wave (u := u) (p := -p) (p₀ := -p₀) hf ?_ ?_ k)
  · filter_upwards [h] with _ e
    rw [e, cpair_pulse, cpair_pulse]
    simp only [wave_osc, neg_neg, Pi.neg_apply, neg_mul_neg]
  · exact fun x hx => (hp x hx).clm (-ContinuousLinearMap.id ℝ ℝ)
  · intro x hx
    rw [fderiv_neg]
    exact (hu x hx).reverse

lemma sign_bound {k : Scale} (hs : Ev (|σ| = k.K)) : σ ≲[k.poly] 1 :=
  (Budget.Bound.of_abs_le (hs.mono fun h => h.le.trans (le_abs_self _))).trans k.K_poly.1

lemma cpair_rapid [Operations] {k : Scale} {r : Hy ℝ}
    (hf : Test f U) (hs : Ev (|σ| = k.K))
    (hp : ∀ x ∈ U, CNear p p₀ x)
    (hr : r ≲[k.poly] 1)
    (hv : ∀ x ∈ U, HClean v x (fderiv ℝ p₀ x))
    (he : ∀ x ∈ U, u ≈ᵈ[k.poly,x] r • v) :
    Rapid k (cpair (pulse u σ p) f) := by
  have w x hx := wave_cb (sign_bound hs) ((hp x hx).cb.mono_budget (Budget.base_le _))
  have vw x hx : HWeak (pulse v σ p) x :=
    (hv x hx).db.hweak.clm_apply ((w x hx).clm μ).hsm
  have e : Rapid k (cpair (pulse u σ p) f - cpair (r • pulse v σ p) f) := by
    apply DNear.pair_btest _ _ (hf.clm μ).btest
    · intro x hx
      refine ((he x hx).bilinear (w x hx) μ).trans (.of_forall ?_)
      refine .of_forall ?_
      intro _ _ _; exact map_smul (μ _) _ _
    · exact fun x hx => HWeak.of_ev fun _ hy =>
        ((vw x hx).ev hy).mono fun h => h.beat_smul (Sm.const _)
  have e' : Rapid k (cpair (r • pulse v σ p) f) :=
    .of_eq ((HWeak.compact hf.compact (fun _ h => vw _ (hf.support h))).mono
      fun h => cpair_smul h hf.tsupp r)
      ((cpair_sign hf hp hv hs).smul hr.abs)
  simpa only [sub_add_cancel] using e.add e'

end

/-! ## Pullbacks and time differentiation -/
section
variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {f : Hy (D → E)} {f₀ : D → E} {x : D}
  {u v : Hy (Sq (E → F))}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DNear.beat_pull [Calculus] {b}
    (h : u ≈ᵈ[b,f₀ x] v) (hf : CNear f f₀ x)
    (hs : Function.Surjective (fderiv ℝ f₀ x)) :
    u ∘ f ≈ᵈ[b,x] v ∘ f :=
  let ⟨_,d,p⟩ := h
  ⟨_,d,p.pull_submersion hf hs⟩

omit [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_trans
    (h : DB .base u (f₀ x) 1) (hf : CNear f f₀ x)
    (hs : Function.Surjective (fderiv ℝ f₀ x))
    (he : ∀ y : Hy D, Near (𝓝 x) y → Ev (Function.Surjective (fderiv ℝ f y))) :
    HTransverse u f f₀ x where
  cnear := hf
  db := h
  vertical η hn eq := False.elim (hn (DFunLike.ext _ _ (hs.forall.mpr (DFunLike.congr_fun eq))))
  loc := Nearby.of_ev fun y hy => by
    filter_upwards [h.hweak.ev (hf.near hy), hf.hsm.ev hy, he y hy]
      with _ w s q using w.beat_surj s q

end

namespace Arc.Clear
variable {d : Arc} {x : Sky} {s : ℝ}
  {t : Hy ℝ} {u : Hy (Sq (Sky → ℂ))}

lemma cnear_flow (h : d.Clear x s) (ht : Near (𝓝 s) t) :
    CNear (flow d.g t) (flow d.g s) x :=
  h.stream.cnear.comp (x := x) (f₀ := fun w => (w,s))
    (sm_id.cnear.prodMk (.const ht))

lemma cnear_pitch (h : d.Clear x s) (ht : Near (𝓝 s) t) :
    CNear (d.pitch t) (d.pitch s) x :=
  h.pitch.cnear.comp (x := x) (f₀ := fun w => (w,s))
    (sm_id.cnear.prodMk (.const ht))

lemma clean_pull [Calculus] (h : d.Clear x s) (ht : Near (𝓝 s) t)
    (hu : HClean u (flow d.g s x) (d.echoCov x s)) :
    HClean (u ∘ flow d.g t) x (fderiv ℝ (d.pitch s) x) := by
  have tr := hu.db.beat_trans (h.cnear_flow ht) h.lives.surj
    (fun _ hy => ((hy.prodMk ht).ev h.lives.eventually).mono fun l => l.surj)
  rw [h.pitch_d]
  apply tr.pull_hclean
  · exact fun e => hu.ne (DFunLike.ext _ _ (h.lives.surj.forall.mpr (DFunLike.congr_fun e)))
  · intro η he
    obtain rfl : η = _ := DFunLike.ext _ _ (h.lives.surj.forall.mpr (DFunLike.congr_fun he))
    exact hu

end Arc.Clear
namespace Arc

variable [Calculus] [Operations] {d : Arc} {s : ℝ} {v : Sq (Sky → ℂ)}
  {x : Sky} {U : Set Sky}

section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]
  {a : Sky → ℂ →L[ℝ] B}

lemma derive_stream {k : ℝ}
    (ha : Test a U)
    (h : ∀ x ∈ U, d.Clear x (k*s))
    (hw : ∀ x ∈ U, Weak v (flow d.g (k*s) x)) :
    HasDerivAt (fun t => pair (v ∘ flow d.g (k*t)) a)
      (pair (k • (along d.g v ∘ flow d.g (k*s))) a) s := by
  let L := (ContinuousLinearMap.fst ℝ Sky ℝ).prod (k • ContinuousLinearMap.snd ℝ Sky ℝ)
  have sm x hx : Sm (stream d.g ∘ L) (x,s) := (sm_id.clm L).beat_post (h x hx).stream
  have tr x hx : Transverse (v ∘ (stream d.g ∘ L)) (fun y => (y,s)) x :=
    ((hw x hx).beat_surj (h x hx).sm_flow (h x hx).lives.surj).beat_inner
      (sm_id.prodMk (Sm.const _)) (sm x hx)
  refine (hasDerivAt_pair_slice ha tr).congr_deriv ?_
  symm
  unfold pair eval
  congr 1; funext
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases ht : y ∈ tsupport a
  · have c := h y (ha.support ht)
    have e : L (0,1) = k • (0,1) := by simp [L]
    dsimp only
    rw [fderiv_comp (f:=stream d.g ∘ L) (g:=v) (y,s) (hw y (ha.support ht)).reps.sm.diff
        (sm y (ha.support ht)).diff,
      fderiv_comp (f:=L) (g:=stream d.g) (y,s) c.stream.diff L.differentiableAt,
      L.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      e, map_smul, map_smul,
      show L (y,s) = (y,k*s) from rfl, c.lives.stream_d]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport ht]

end

lemma Clear.pull_zero (h : d.Clear x 0) {t : Hy ℝ}
    (ht : Near (𝓝 0) t) (hw : Weak v x) :
    v ∘ flow d.g t ≈ᵈ[.base,x] v := by
  have hw' : Weak v (flow d.g 0 x) := by simpa
  have eh : ∀ᶠ y in 𝓝 x, d.Clear y 0 :=
    (continuousAt_id.prodMk continuousAt_const).eventually h.eventually
  apply DNear.of_pair (inter_mem eh hw.eventually)
    (hw'.db.pull_submersion (h.cnear_flow ht) h.lives.surj) hw.db
  intro a ha
  have p := (derive_stream (d:=d) (v:=v) (s:=0) (k:=1) ha
    (fun _ h => by simpa using h.1) (fun _ h => by simpa using h.2)).continuousAt
  simp only [one_mul] at p
  simpa [Near, Function.comp_def] using (p.tendsto.comp ht.tendsto).sub_const (pair v a)

end Arc

/-! ## The listening experiment -/

/-- A microlocally bounded family modulo negligible errors (at the strong,
all-orders precision), allowing a budget-dependent scalar factor. -/
def Safe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (u : Hy (Sq (Sky → E))) (x : Sky) (ξ : Sky →L[ℝ] ℝ) : Prop :=
  ∃ (r : Hy ℝ) (v : Hy (Sq (Sky → E))),
    r ≲[b] 1 ∧ HClean v x ξ ∧ u ≈ᵈ[poly,x] r • v

namespace Arc

abbrev Tape := Hy (Sq (Sky → ℂ))

def mask (d : Arc) [UIdx] (x : Sky) : ℂ := osc (K * d.Φ x.1)

def symbol (d : Arc) (A : Tape) : Tape :=
  fun x => K⁻¹ • (d.mask x * along d.g A x)

def listen (d : Arc) (A : Tape) [UIdx] (s : ℝ) (f : Sky → ℂ) : ℂ :=
  cpair (fun x => d.mask x * A (flow d.g s x)) f

def Silent (d : Arc) (A : Tape) (s : ℝ) : Prop :=
  ∃ U ∈ 𝓝 d.z, ∀ f, Test f U → ‖d.listen A s f‖ ≺ 1

open Classical in
def allowance (s : ℝ) : Budget := if s = 0 then .base else poly

structure Recording (d : Arc) (A : Tape) (W : Sq (Sky → ℂ)) : Prop where
  arc : Ringing d
  left : d.Silent A d.c
  right : d.Silent A d.r
  weak {s : ℝ} : s ∈ d.interval → HWeak A (d.track s)
  safe {s : ℝ} : s ∈ d.interval →
    Safe (allowance s) (d.symbol A) (d.track s) (d.echoCov d.z s)
  close : d.symbol A ≈ᵈ[.base,d.z] W
  rf : RF W d.z (fderiv ℝ d.rate d.z)

/-- Stretch: t on the slow clock, σ=Kt on the fast one. -/
def clock (d : Arc) (A : Tape) (f : Sky → ℂ) [UIdx] (σ : ℝ) :=
  d.listen A (K⁻¹ * σ) f

def tick (d : Arc) (A : Tape) (f : Sky → ℂ) [UIdx] (σ : ℝ) :=
  let t := K⁻¹ * σ
  cpair (pulse (d.symbol A ∘ flow d.g t) σ (d.pitch t)) f

def chime (d : Arc) (W : Sq (Sky → ℂ)) (f : Sky → ℂ) (s : ℝ) :=
  cpair (pulse W s d.rate) f

variable {d : Arc} {A : Tape} {W : Sq (Sky → ℂ)} {s : ℝ} {U : Set Sky} {f : Sky → ℂ}

lemma clock_full [UIdx] :
    d.clock A f (K * s) = d.listen A s f := by
  rw [clock, inv_mul_cancel_left₀ K_ne]

lemma listen_shift [UIdx] :
    d.listen A s f = cpair (A ∘ flow d.g s) (fun x => f x * d.mask x) :=
  cpair_congr (by intro _ _; exact (mul_assoc ..).symm)

lemma tick_shift [UIdx] {σ : ℝ} :
    d.tick A f σ = cpair (K⁻¹ • (along d.g A ∘ flow d.g (K⁻¹ * σ)))
      (fun x => f x * d.mask x) := by
  refine cpair_congr ?_
  intro _ x
  let t := K⁻¹ * σ
  have e : wave σ (d.pitch t x) * d.mask (flow d.g t x) = d.mask x := by
    rw [mask, mask, wave_osc, ← osc_plus]
    congr 1
    have p : K*t = σ := mul_inv_cancel_left₀ K_ne _
    linear_combination -K * (d.mul_pitch t x) + d.pitch t x * p
  dsimp only [pulse, Function.comp_apply, symbol, Pi.smul_apply]
  rw [mul_assoc, mul_smul_comm, ← mul_assoc (wave ..), e, ← mul_smul_comm]

lemma sm_mask [UIdx] {x : Sky} (h : Sm d.Φ x.1) : Sm d.mask x :=
  ((Sm.const K).smul (sm_fst.beat_post h)).beat_post sm_osc

lemma clock_d [Calculus] [Operations] [UIdx] {σ : ℝ}
    (hf : Test f U) (hp : ∀ x ∈ U, Sm d.Φ x.1)
    (h : ∀ x ∈ U, d.Clear x (K⁻¹ * σ))
    (hw : ∀ x ∈ U, Weak A (flow d.g (K⁻¹ * σ) x)) :
    HasDerivAt (d.clock A f) (d.tick A f σ) σ := by
  unfold clock
  rw [tick_shift, show (fun t => d.listen A (K⁻¹ * t) f) = _
    from funext fun _ => listen_shift]
  exact derive_stream (((hf.clm μ).clm_apply (fun _ u => sm_mask (hp _ u))).clm μ) h hw

/-! ### Uniform tube -/

structure Band (d : Arc) (A : Tape) (s : ℝ) (U : Set Sky) : Prop where
  clear : ∀ x ∈ U, d.Clear x s
  weak : ∀ x ∈ U, HWeak A (flow d.g s x)
  guard : ∃ (r : Hy ℝ) (v : Tape), r ≲[allowance s] 1 ∧
    (∀ x ∈ U, HClean v (flow d.g s x) (d.echoCov x s)) ∧
    (∀ x ∈ U, d.symbol A ≈ᵈ[poly,flow d.g s x] r • v)

lemma Band.mono {V} (h : d.Band A s U) (e : V ⊆ U) : d.Band A s V :=
  let ⟨_,_,b,v,u⟩ := h.guard
  ⟨fun x hx => h.clear x (e hx), fun x hx => h.weak x (e hx),
    _,_,b, fun x hx => v x (e hx), fun x hx => u x (e hx)⟩

lemma allowance_eventually : ∀ᶠ t in 𝓝 s, allowance s ≤ allowance t := by
  by_cases e : s = 0
  · exact .of_forall fun _ => by rw [allowance, ite_eq_left e]; exact Budget.base_le _
  · filter_upwards [eventually_ne_nhds e] with t h
    simp [allowance,e,h]

structure Tube (d : Arc) (A : Tape) (W : Sq (Sky → ℂ)) (U : Set Sky) : Prop where
  arc : Ringing d
  band {s : ℝ} : s ∈ d.interval → d.Band A s U
  phase : ∀ x ∈ U, Sm d.Φ x.1
  close : ∀ x ∈ U, d.symbol A ≈ᵈ[.base,x] W
  rf : ∀ x ∈ U, RF W x (fderiv ℝ d.rate x)

namespace Recording
variable (h : d.Recording A W)
include h

lemma local_band (hs : s ∈ d.interval) :
    ∃ U ∈ 𝓝 d.z, ∀ᶠ t in 𝓝 s, d.Band A t U := by
  obtain ⟨r,v,b,p,e⟩ := h.safe hs
  have c := h.arc.clear hs
  have f := c.stream.beat_cont
  obtain ⟨U,u,V,v',q⟩ := mem_nhds_prod_iff.mp
    ((c.eventually.and (f.eventually (h.weak hs).eventually)).and
      (((f.prodMk_nhds c.sm_echo.beat_cont).eventually p.eventually).and
        (f.eventually e.eventually)))
  refine ⟨U,u,?_⟩
  filter_upwards [v',allowance_eventually] with t vt le
  have qt x hx := q (show (x,t) ∈ U ×ˢ V from ⟨hx,vt⟩)
  exact ⟨fun x hx => (qt x hx).1.1, fun x hx => (qt x hx).1.2, r,v,b.mono le,
    fun x hx => (qt x hx).2.1, fun x hx => (qt x hx).2.2⟩

lemma all_band :
    ∃ U ∈ 𝓝 d.z, ∀ s ∈ d.interval, d.Band A s U := by
  choose V v p using fun s : d.interval => h.local_band s.2
  obtain ⟨I,i⟩ := isCompact_uIcc.elim_finite_subcover
    (fun s => interior {t | d.Band A t (V s)}) (fun _ => isOpen_interior)
    (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩, mem_interior_iff_mem_nhds.mpr (p ⟨t,ht⟩)⟩)
  refine ⟨_, (biInter_finset_mem I).mpr (fun s _ => v s), fun t ht => ?_⟩
  obtain ⟨s,sI,q⟩ := mem_iUnion₂.mp (i ht)
  have r := interior_subset q
  exact Band.mono r (iInter₂_subset s sI)

lemma tube : ∃ U ∈ 𝓝 d.z, d.Tube A W U := by
  obtain ⟨V,v,b⟩ := h.all_band
  exact ⟨_, inter_mem v ((continuousAt_fst.eventually h.arc.sm_Φ.eventually).and
    (h.close.eventually.and
      ((continuousAt_id.prodMk h.arc.sm_rate.fderiv.beat_cont).eventually h.rf.eventually))),
    h.arc, fun hs => (b _ hs).mono inter_subset_left, fun _ hx => hx.2.1,
    fun _ hx => hx.2.2.1, fun _ hx => hx.2.2.2⟩

end Recording

/-! ### Clock estimates -/

variable {σ : Hy ℝ} {k : Scale}

lemma clock_scale (hn : Near (𝓝 s) (K⁻¹ * σ)) (hk : Ev (|σ| = k.K)) :
    k.poly ≤ poly ∧ allowance s ≤ k.poly := by
  have e : Ev (K * (K⁻¹ * σ) = σ) := .of_forall (mul_inv_cancel_left₀ K_ne _)
  have b : σ ≲[poly] 1 := by ugrow [e,K_poly,bound_near hn]
  refine ⟨(k.huge.poly_le_iff (Budget.poly_powers ..)).mpr
    ((Budget.Bound.of_ev_eq (hk.mono fun h => h.symm)).trans b.abs), ?_⟩
  rw [allowance]
  split
  · exact Budget.base_le _
  apply ((huge_zero_iff.mpr K_top).poly_le_iff (Budget.poly_powers ..)).mpr
  ugrow [e,bound_near_ne hn ‹_›,sign_bound hk]

lemma clock_zero (h : Near (𝓝 s) σ) : Near (𝓝 0) (K⁻¹ * σ) := by
  simpa only [Near, zero_mul] using K_inv_near.tendsto.mul h.tendsto

lemma clock_in (h : Ringing d) (hn : Near (𝓝 s) σ) :
    Ev (σ ∈ uIoc (K*d.c) (K*d.r)) := by
  filter_upwards [(clock_zero hn).ev (isOpen_Ioo.mem_nhds h.between)] with _ hx
  have m := strictMono_mul_left_of_pos (zero_lt_one.trans_le K_one)
  have a := m hx.1
  have b := m hx.2
  dsimp only at a b
  rw [m.monotone.map_min, mul_inv_cancel_left₀ K_ne] at a
  rw [m.monotone.map_max, mul_inv_cancel_left₀ K_ne] at b
  exact ⟨a,b.le⟩

lemma clock_time [UIdx] (hs : s ∈ uIcc (K*d.c) (K*d.r)) : K⁻¹ * s ∈ d.interval := by
  have p := inv_pos.mpr (zero_lt_one.trans_le K_one)
  simpa only [inv_mul_cancel_left₀ K_ne] using
    (strictMono_mul_left_of_pos p).monotone.mapsTo_uIcc hs

lemma sign_cases (σ : Hy ℝ) :
    (∃ t, Near (𝓝 t) σ) ∨ ∃ k : Scale, Ev (|σ| = k.K) := by
  refine or_iff_not_imp_left.mpr fun h => ⟨⟨|σ|,?_⟩, .of_forall rfl⟩
  exact huge_zero_iff.mpr (near_atTop.mpr fun t =>
    (ev_not.mpr (show ¬ Ev (‖σ‖ ≤ t) from fun e => h (exists_near_of_norm_le e))).mono
      (fun i => (lt_of_not_ge i).le))

namespace Tube
open Ultra.Extensions
variable (h : d.Tube A W U)
include h

lemma rate_sm (x) (hx : x ∈ U) : Sm d.rate x := by
  simpa using ((h.band h.arc.zero).clear _ hx).sm_back

variable (hf : Test f U)
include hf

lemma clock_deriv [Calculus] [Operations] :
    Ev (∀ t ∈ uIcc (K*d.c) (K*d.r),
      HasDerivAt (d.clock A f) (d.tick A f t) t) := by
  have w : Ev (∀ p ∈ tsupport f ×ˢ d.interval, Weak A (stream d.g p)) :=
    ev_of_compact (IsCompact.prod hf.compact isCompact_uIcc) _ fun p hp _ z =>
      ((h.band hp.2).weak _ (hf.support hp.1)).ev (z.map_nhds
        ((h.band hp.2).clear _ (hf.support hp.1)).stream.beat_cont)
  filter_upwards [w] with _ g t ht
  exact clock_d hf.tsupp (fun _ hx => h.phase _ (hf.support hx))
    (fun _ hx => (h.band (clock_time ht)).clear _ (hf.support hx))
    (fun x hx => g (x,_) ⟨hx,clock_time ht⟩)

lemma chime_near (hn : Near (𝓝 s) σ) :
    Near (𝓝 (d.chime W f s)) (d.chime W f σ) :=
  cpair_near hf hn (fun _ hx => (h.rate_sm _ hx).cnear)
    (fun _ hx => (h.rf _ hx).weak) (fun _ _ => .rfl)

lemma chime_tail [Operations] (hk : Ev (|σ| = k.K)) :
    Rapid k (d.chime W f σ) :=
  cpair_sign hf (fun _ hx => (h.rate_sm _ hx).cnear)
    (fun _ hx => (h.rf _ hx).clean.hclean) hk

variable [Calculus] [Operations]

lemma tick_near (hn : Near (𝓝 s) σ) :
    Near (𝓝 (d.chime W f s)) (d.tick A f σ) := by
  have a := clock_zero hn
  have c := (h.band h.arc.zero).clear
  refine cpair_near hf hn (fun _ hx => by simpa using (c _ hx).cnear_pitch a)
    (fun _ hx => (h.rf _ hx).weak) (fun x hx => ?_)
  have b : d.symbol A ≈ᵈ[.base,flow d.g 0 x] W := by simpa using h.close x hx
  exact (b.beat_pull ((c _ hx).cnear_flow a) (c _ hx).lives.surj).trans
    ((c _ hx).pull_zero a (h.rf _ hx).weak)

lemma tick_tail (hk : Ev (|σ| = k.K)) (hi : Ev (σ ∈ uIcc (K*d.c) (K*d.r))) :
    Rapid k (d.tick A f σ) := by
  obtain ⟨t,ht,n⟩ := isCompact_uIcc.exists_near (hi.mono fun i => clock_time i)
  obtain ⟨le,ge⟩ := clock_scale n hk
  have c := (h.band ht).clear
  obtain ⟨r,v,b,p,e⟩ := (h.band ht).guard
  exact cpair_rapid hf hk (fun _ hx => (c _ hx).cnear_pitch n) (b.mono ge)
    (fun _ hx => (c _ hx).clean_pull n (p _ hx))
    (fun _ hx => ((e _ hx).beat_pull ((c _ hx).cnear_flow n) (c _ hx).lives.surj).mono le)

def watch (d : Arc) (A : Tape) (f : Sky → ℂ) [UIdx] :=
  (uIoc (K*d.c) (K*d.r)).indicator (deriv (d.clock A f))

lemma tick_eq (hi : Ev (σ ∈ uIoc (K*d.c) (K*d.r))) :
    Ev (watch d A f σ = d.tick A f σ) := by
  filter_upwards [hi,h.clock_deriv hf] with _ i e
  exact (indicator_of_mem i _).trans (e _ (uIoc_subset_uIcc i)).deriv

lemma watch_tail (hk : Ev (|σ| = k.K)) :
    Rapid k (watch d A f σ) := by
  by_cases hi : Ev (σ ∈ uIoc (K*d.c) (K*d.r))
  · exact .of_eq (h.tick_eq hf hi) (h.tick_tail hf hk (hi.mono fun i => uIoc_subset_uIcc i))
  · exact .of_eq ((ev_not.mpr hi).mono fun i => indicator_of_notMem i _) .zero

lemma error (σ : Hy ℝ) :
    ‖watch d A f σ - d.chime W f σ‖ * (1+σ^2) ≺ 1 := by
  rcases sign_cases σ with ⟨_,n⟩|⟨k,b⟩
  · have e := (h.tick_near hf n).congr ((h.tick_eq hf (clock_in h.arc n)).mono fun i => i.symm)
    apply near_zero_iff.mp
    simpa [Near] using (e.tendsto.sub (h.chime_near hf n).tendsto).norm.mul
      ((tendsto_const_nhds (x:= (1:ℝ))).add (n.tendsto.pow 2))
  · have e := (h.watch_tail hf b).add (h.chime_tail hf b).neg
    simp only [Rapid, ← sub_eq_add_neg] at e
    ugrow [e,sign_bound b]

lemma zero (ha : ‖d.listen A d.c f‖ ≺ 1) (hb : ‖d.listen A d.r f‖ ≺ 1) :
    ∫ t, d.chime W f t = 0 :=
  zero_from_clock ((h.clock_deriv hf).mono fun p _ i => (p _ i).differentiableAt)
    (by simpa only [clock_full]) (by simpa only [clock_full]) (h.error hf)

end Tube

/-- Resonant vanishing on transverse test paths. -/
lemma Recording.mute [Calculus] [Operations] (h : d.Recording A W)
    {g : ℝ → Sky} {b : ℝ}
    (p : d.Path g b) (ht : Transverse W g b) :
    W ∘ g =ᵈ[b] 0 := by
  obtain ⟨_,u,t⟩ := h.tube
  obtain ⟨_,l,a⟩ := h.left
  obtain ⟨_,r,c⟩ := h.right
  apply h.arc.of_sheet p ht
  intro e eq sm zero full
  apply fourier_delta sm (eq.symm ▸ h.arc.sm_rate) zero (by rwa [eq])
    (by rw [eq]; exact h.rf)
    (show _ ∈ 𝓝 (e d.z) from by rw [eq]; exact inter_mem (inter_mem l r) u)
  intro f hf
  have z := t.zero (hf.mono inter_subset_right)
    (a _ ((hf.mono inter_subset_left).mono inter_subset_left))
    (c _ ((hf.mono inter_subset_left).mono inter_subset_right))
  simp only [chime, cpair_pulse] at z
  exact z

end Arc

/-! ## Safe calculus -/

namespace Safe
variable {E F B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {u v : Hy (Sq (Sky → E))}
  {x : Sky} {ξ : Sky →L[ℝ] ℝ} {b : Budget}

lemma of_clean (h : HClean u x ξ) : Safe b u x ξ :=
  ⟨1, u, .rfl, h, by simp only [one_smul]; exact .rfl⟩

lemma of_rf [FiniteDimensional ℝ E] {w : Sq (Sky → E)} (h : RF w x ξ) : Safe b w x ξ :=
  of_clean h.clean.hclean

lemma near (h : Safe b u x ξ) (e : v ≈ᵈ[poly,x] u) : Safe b v x ξ :=
  let ⟨_,_,p,q,a⟩ := h
  ⟨_,_,p,q,e.trans a⟩

lemma base (h : Safe .base u x ξ) : DB .base u x 1 :=
  let ⟨_,_,p,q,a⟩ := h
  (a.mono (Budget.base_le _)).db (q.db.const_smul p).one_mul

lemma clm_apply {L : Hy (Sky → E →L[ℝ] F)}
    (h : Safe b u x ξ) (g : CB .base L x 1) :
    Safe b (fun y => L y (u y)) x ξ := by
  obtain ⟨_,_,p,q,a⟩ := h
  refine ⟨_,_,p,q.clm_apply g, (a.clm_apply (g.mono_budget (Budget.base_le _))).trans
    (.of_forall (.of_forall ?_))⟩
  intro _ _ y
  exact map_smul (L y) _ _

lemma bilinear {f : Hy (Sky → F)}
    (h : Safe b u x ξ) (g : CB .base f x 1) (L : F →L[ℝ] E →L[ℝ] B) :
    Safe b (fun y => L (f y) (u y)) x ξ :=
  h.clm_apply (g.clm L)

lemma clm (h : Safe b u x ξ) (L : E →L[ℝ] F) : Safe b (fun y => L (u y)) x ξ :=
  h.clm_apply (Sm.const L).cb

lemma mul {u : Hy (Sq (Sky → ℂ))} {f : Hy (Sky → ℂ)}
    (h : Safe b u x ξ) (g : CB .base f x 1) :
    Safe b (fun y => f y * u y) x ξ :=
  h.bilinear g μ

lemma smul {f : Hy (Sky → ℝ)} (h : Safe b u x ξ) (g : CB .base f x 1) :
    Safe b (fun y => f y • u y) x ξ :=
  h.bilinear g (ContinuousLinearMap.lsmul ℝ ℝ)

lemma neg (h : Safe b u x ξ) : Safe b (-u) x ξ :=
  h.clm (-ContinuousLinearMap.id ℝ E)

private lemma adjust {r s : Hy ℝ} (h : HClean v x ξ) (e : u ≈ᵈ[poly,x] r • v)
    (p : r ≲ s) (ps : Ev (s ≠ 0)) :
    ∃ w : Hy (Sq (Sky → E)), HClean w x ξ ∧ u ≈ᵈ[poly,x] s • w := by
  have k : s⁻¹ * r ≲[.base] 1 := by ugrow [p,ps]
  refine ⟨_,h.smul (CB.grid_const k), e.trans (.of_forall ?_)⟩
  filter_upwards [ps] with _ hs _ _
  simp only [Pi.smul_apply, smul_smul, mul_inv_cancel_left₀ hs]

lemma add (h : Safe b u x ξ) (k : Safe b v x ξ) : Safe b (u+v) x ξ := by
  obtain ⟨r,_,p,c,e⟩ := h
  obtain ⟨t,_,q,d,f⟩ := k
  let s : Hy ℝ := |r| + |t| + 1
  have hs : Ev (s ≠ 0) := .of_forall (by intro; unfold s; positivity)
  obtain ⟨_,c',e'⟩ := adjust c e (by unfold s; ugrow []) hs
  obtain ⟨_,d',f'⟩ := adjust d f (by unfold s; ugrow []) hs
  exact ⟨s,_, (p.abs.add q.abs).add .rfl, c'.add d',
    by simpa only [smul_add] using e'.add f'⟩

lemma sub (h : Safe b u x ξ) (k : Safe b v x ξ) : Safe b (u-v) x ξ := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma fderiv (h : Safe b u x ξ) : Safe b (fderiv ℝ u) x ξ := by
  obtain ⟨_,_,p,c,e⟩ := h
  refine ⟨_,_,p,c.fderiv, ?_⟩
  simpa only [fderiv_const_smul_field] using
    e.fderiv (((c.db.mono_budget (Budget.base_le _)).const_smul p).hweak.reps)

/-- Source terms pulled from spacetime: distributional bounds suffice. -/
lemma of_space [Calculus] [FiniteDimensional ℝ E]
    {u : Hy (Sq (X → E))} (h : DB b u x.1 1) (hn : ¬ Horiz ξ) :
    Safe b (u ∘ Prod.fst) x ξ := by
  obtain ⟨r,p,d⟩ := h.base
  have c := d.normalized.beat_trans sm_fst.cnear (surj_fst _)
    (fun _ _ => .of_forall (surj_fst _))
  refine ⟨_,_,p,c.pull_hclean (ne_of_not_horiz hn)
    (fun η e => False.elim (hn ⟨η, by rw [← e, fderiv_fst]⟩)), ?_⟩
  exact d.same_normalized.dnear.beat_pull sm_fst.cnear (surj_fst _)

end Safe

/-! ## Endpoints -/

namespace Arc
variable {d : Arc} {A B : Tape} {s : ℝ}

/-- Silence at a cut is a distributional condition and insensitive to
negligible perturbations of the amplitude. -/
lemma Silent.near [Calculus]
    (h : d.Silent A s) (p : Ringing d) (t : s ∈ d.interval) (w : HWeak B (d.track s))
    (e : B ≈ᵈ[poly,d.track s] A) : d.Silent B s := by
  have c := p.clear t
  have cb : CB poly d.mask d.z 1 :=
    osc_cb ((CB.grid_const K_poly).smul
      ((sm_fst.beat_post p.sm_Φ).cb.mono_budget (Budget.base_le _))).one_mul
  have v : HWeak (A ∘ flow d.g s) d.z := by
    apply HWeak.of_ev
    intro y hy
    filter_upwards [
      (e.symm.hweak w).ev (hy.map_nhds c.sm_flow.beat_cont),
      (hy.prodMk (.const s)).ev c.eventually]
      with _ h g using (h.beat_surj g.sm_flow g.lives.surj).pull_weak
  have diff := (e.beat_pull (f₀ := flow d.g s) (x:=d.z) c.sm_flow.cnear c.lives.surj).bilinear cb μ
  have vw := v.clm_apply (cb.clm μ).hsm
  obtain ⟨_,u,q⟩ := h
  refine ⟨_, inter_mem u (diff.eventually.and vw.eventually), fun f hf => ?_⟩
  have k : ‖d.listen B s f - d.listen A s f‖ ≺ 1 :=
    (DNear.pair_btest (fun _ h => h.2.1) (fun _ h => h.2.2) (hf.clm μ).btest).strict
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add _ _))).trans_strict
    (k.add (q _ (hf.mono inter_subset_left)))

lemma silent_zero : d.Silent 0 s := by
  refine ⟨_,univ_mem, fun f _ => ?_⟩
  simp only [listen, cpair, Pi.zero_apply, mul_zero]
  change ‖pair (E:=Sky) (F:=ℂ) 0 _‖ ≺ _
  simp only [zero_pair,norm_zero]
  ugrow []

end Arc

/-! ## Criterion to finish a Movement -/

lemma sm_vertical {p : X → ℝ} {x : Sky} (h : Sm p x.1) : Sm (verticalOf p) x :=
  Sm.zero.prodMk (sm_fst.beat_post (h.beat_grad.clm (spCLM 3)))

lemma cb_inv_K {x : Sky} : CB .base (fun _ => K⁻¹) x 1 :=
  (CNear.const K_inv_near).cb

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_down {v : Arc.Tape} {x : Sky}
    (h : DB .base v x 1) : K⁻¹ • v ≈ᵈ[.base,x] 0 :=
  (h.const_smul (.rfl (x:=K⁻¹))).mul_one.dnear
    (Budget.strict_base.mpr (near_zero_iff.mp K_inv_near))

namespace Movement
open Arc
variable (m : Movement)

def yy : Sq (Sky → ℂ) := fun t => ↑(m.a.y t)

abbrev slope : Sq (Sky → ℂ) := vdiff m.Φ m.yy

def principal (p : Sky → ℂ) : Sq (Sky → ℂ) :=
  fun t => Complex.I * p t * m.slope t

structure Line (A R : Tape) (M : Hy (Sky → ℂ)) (s : ℝ) : Prop where
  weak : HWeak A (m.arc.track s)
  symbol : m.arc.symbol A ≈ᵈ[poly,m.arc.track s] m.principal M + K⁻¹ • R
  safe {ξ} : ¬ Horiz ξ → Safe (allowance s) R (m.arc.track s) ξ
  coeff : CB .base M (m.arc.track s) 1

structure Performance (A R : Tape) (M : Hy (Sky → ℂ)) : Prop extends m.Ready where
  line {s : ℝ} : s ∈ m.arc.interval → m.Line A R M s
  left : m.arc.Silent A m.c
  right : m.arc.Silent A m.r
  limit : ∃ p : Sky → ℂ, CNear M p m.z ∧ p m.z ≠ 0

variable {m} {A R : Tape} {M : Hy (Sky → ℂ)} {p : Sky → ℂ}
  {s : ℝ} {ξ : Sky →L[ℝ] ℝ}

lemma slope_rf {x : Sky}
    (hy : RF m.a.y x ξ) (h : Sm m.Φ x.1) : RF m.slope x ξ :=
  (hy.clm Complex.ofRealCLM).fderiv.bilinear (ContinuousLinearMap.apply ℝ ℂ) (sm_vertical h)

namespace Ready
variable (h : m.Ready)
include h

lemma slope (hs : s ∈ m.arc.interval) (hn : ¬ Horiz ξ) :
    RF m.slope (m.arc.track s) ξ :=
  slope_rf ((h.high hs).rf hn) (h.arc.phase hs)

lemma high_zero : High m.a.y m.z := by
  simpa only [track_zero] using h.high h.arc.zero

lemma slope_zero : RF m.slope m.z (fderiv ℝ m.arc.rate m.z) :=
  slope_rf (h.high_zero.rf (vertical_nonhoriz h.arc.vertical)) h.arc.sm_Φ

lemma principal_trans {g : ℝ → Sky} {b : ℝ}
    (hp : Sm p m.z) (path : m.arc.Path g b) :
    Transverse (m.principal p) g b :=
  let c := hp.clm (μ Complex.I)
  path.transverse (h.slope_zero.bilinear μ c).weak fun _ hx =>
    (slope_rf (h.clear.rf hx) h.arc.sm_Φ).bilinear μ c

end Ready

namespace Performance
variable (h : m.Performance A R M)
include h

lemma close (hp : CNear M p m.z) :
    m.arc.symbol A ≈ᵈ[.base,m.z] m.principal p := by
  have e := h.line h.arc.zero
  have s := e.symbol
  have k := e.safe (h.arc.nonhoriz h.arc.zero)
  rw [allowance, ite_eq_left rfl, track_zero] at k
  rw [track_zero] at s
  apply (s.mono (Budget.base_le _)).trans
  have a : m.principal M ≈ᵈ[.base,m.z] m.principal p :=
    DNear.rfl.clm_apply_cnear h.slope_zero.weak.db ((hp.clm (μ Complex.I)).clm μ)
  simpa only [add_zero] using a.add k.base.beat_down

lemma recording (hp : CNear M p m.z) :
    Recording m.arc A (m.principal p) where
  arc := h.arc
  left := h.left
  right := h.right
  weak hs := (h.line hs).weak
  safe hs :=
    let e := h.line hs
    let n := h.arc.nonhoriz hs
    (((Safe.of_rf (h.slope hs n)).mul (e.coeff.clm (μ Complex.I))).add
      ((e.safe n).smul cb_inv_K)).near e.symbol
  close := h.close hp
  rf := h.slope_zero.bilinear μ (hp.sm.clm (μ Complex.I))

end Performance

lemma slope_re {x : Sky} [RIdx]
    (hw : Weak m.a.y x) :
    Complex.re (m.slope x) = vdiff m.Φ m.a.y x := by
  have d : fderiv ℝ m.yy x = _ :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hw.reps.sm.diff.hasFDerivAt).fderiv
  rw [slope,vdiff,d]
  rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_cinv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → ℂ} (h : Sm f x) (hn : f x ≠ 0) : Sm (fun y => (f y)⁻¹) x :=
  (h.and (h.beat_cont.eventually_ne hn)).mono fun _ t => t.1.inv t.2

lemma Performance.done [Calculus] [Operations] (h : m.Performance A R M) :
    m.Silence := by
  obtain ⟨p,l,n⟩ := h.limit
  intro g b path
  have r := (h.recording l).mute path (h.principal_trans l.sm path)
  have ep : g b = m.z := path.through
  have s := path.sm.beat_post (ep.symm ▸ l.sm.clm (μ Complex.I))
  have k : Complex.I * p (g b) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ep.symm ▸ n)
  have q := (r.beat_zero ((s.beat_cinv k).clm μ)).beat_zero (Sm.const Complex.reCLM)
  apply Same.trans (.of_eq ?_) q
  have t : Tendsto g (𝓝 b) (𝓝 m.z) := ep ▸ path.sm.beat_cont
  filter_upwards [s.beat_cont.eventually_ne k, t.eventually h.high_zero.weak.eventually]
    with x nx wx _
  change _ = Complex.re ((Complex.I * p (g x))⁻¹ * (Complex.I * p (g x) * m.slope (g x)))
  change Complex.I * p (g x) ≠ 0 at nx
  rw [inv_mul_cancel_left₀ nx, slope_re wx]
  rfl

end Movement
end Stab.Port.Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
