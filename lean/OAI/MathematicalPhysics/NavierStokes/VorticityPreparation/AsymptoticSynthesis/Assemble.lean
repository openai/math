module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Playback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.HarmonicSynthesis
import OAI.Analysis.AsymptoticField.GevreyRepresentatives
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.NearlyInternal.AsymptoticHomotopy
import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
import OAI.Analysis.AsymptoticField.Flow.Representation
import OAI.Analysis.AsymptoticField.SlackFactors
import OAI.Analysis.PotentialTheory.BiotSavart.ProofSingular
import OAI.Analysis.PotentialTheory.BiotSavart.ProofBiot
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.ColEvaluation


open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SmoothRepresentative Calculus.JetBounds
open DifferentialForms.SolenoidalCutoff Harmonic.SolidHarmonic
open IncompressibleFlow.VolumePreserving OAI.Analysis.ODE.CompleteFlow
open PotentialTheory.BiotSavart VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.AsymptoticSynthesis

open AsymptoticField Set Function
open Real (exp)
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise

section Lift

open Filter
open scoped ContDiff Topology

/-! ## Compactly supported representatives

We seek the following from a request at rate a (cost always in
exponents). Static support radius r ≥ 1, lifted to R ≥ 1.
Let b be positive ≥ a; e.g., if a > 0, take b = a.

1. `localize`: by sharp analyticity there is already a time gap on
   which velocity vanishes. Hence ask Gevrey upgrade for ordinary
   representatives with *exact* support in time, radius R + 1/2,
   and rate 3b.
2. `sol_velocity`: correct divergence, for rate 10b.
3. `request_lift`: take the actual flow, using stability from the
   charts; this gives a lift with radius 2R and rate 270b.
-/

section

structure CompactWave (R width A : ℝ) (v : VF) : Prop where
  supp (t) : support (v t) ⊆ Metric.closedBall 0 R
  silent {t} : t ∉ Ioo (0 : ℝ) 1 → v t = 0
  jet (k) : JetBoundOn k 2 width (uncurry v) univ A

variable [Scale]
variable {a b : ℝ} {r : 𝓡} {m : Travel}

open Metric

theorem delay (h : Request a r m) {t x} (ne : m.v t x ≠ 0) :
    ball t (exp (-a)) ⊆ Ioo (0 : 𝓡) 1 := by
  rw [← interior_Icc, isOpen_ball.subset_interior_iff]
  have reg : Regular (fun s => m.v s x) := h.regular_v.after (.prod .id (.const x))
  have jet (s) : JetBound (closedBall 0 (exp (-a))) (fun q => m.v q x) s (exp a) :=
    (time_rate (h.rate_v (s, x))).mono_set (fun _ => mem_closedBall_zero_iff.mp)
  intro y hy
  by_contra hy'
  rw [mem_ball, dist_comm, dist_eq_norm] at hy
  refine ne (reg.taylor_zero isOpen_univ (fun s _ => jet s) (subset_univ _) hy ?_)
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy'] with z hz
  exact congrFun (h.silent (fun hp => hz (Ioo_subset_Icc_self hp))) _

theorem Represents.smooth_of_geo {V : RepresentativeSequence VF} {v} (h : Represents V v)
    (hj : GeoSeq a b (fun i => uncurry (V i))) : SmoothVF V v := by
  obtain ⟨u, hu, _⟩ := hj.descend (X := 𝓡 × E3) (Y := E3)
  let w : FieldC := fun t x => (u (t, CEu.ofVc x)).toVc
  have hw : SmoothVF V w := hu
  rwa [h.eq hw.represents]

variable {R : RepresentativeSequence ℝ}

theorem localize (hm : Request a r m) (hab : a ≤ b) (hb : 0 < b)
    (hr : AsymptoticField.Represents R r) (hr₀ : Ev i, 1 ≤ R i) :
    ∃ V : RepresentativeSequence VF, SmoothVF V m.v ∧ Ev i,
      CompactWave (R i + 1 / 2) (scalePower (-(3 * b)) i) (scalePower (3 * b) i) (V i) := by
  have hu := eu_regular.mpr hm.regular_v
  have hjet (x : 𝓡 × E3) : Rate b (uncurry (eu m.v)) x :=
    ⟨hu.regAt univ_mem, (relax (hm.rate_v x) hab).bound⟩

  let D i := Ioo (0 : ℝ) 1 ×ˢ closedBall (0 : R3) (R i + 1 / 2)
  have tube (x) (ne : uncurry (eu m.v) x ≠ 0) {z y} (hy : AsymptoticField.Represents z y)
      (small : ‖y - x‖ < exp (-b)) : Ev i, z i ∈ D i := by
    rw [Prod.norm_def, max_lt_iff] at small
    have ne : m.v x.1 x.2.toVc ≠ 0 := ne
    have time : y.1 ∈ _ := delay hm ne
      (by rw [mem_ball, dist_eq_norm]; exact small.1.trans_le (by gcongr))
    refine holds_and.mpr
      ⟨(Represents.zero.lt hy.fst time.1).and (hy.fst.lt Represents.one time.2), ?_⟩

    have c : clen x.2.toVc ≤ r := le_of_not_gt (fun le => ne (hm.supp _ le))
    have s : ‖clen y.2.toVc - clen x.2.toVc‖ < 1 :=
      ((norm_clen_sub_le ..).trans_lt small.2).trans (by simpa using hb)
    have lt : clen y.2.toVc - clen x.2.toVc < 1 / 2 := by
      by_contra! le
      exact s.not_ge (by simpa using AsymptoticField.norm_mono (by norm_num) le)
    have half : AsymptoticField.Represents (fun _ => 1 / 2)
      (1 / 2 : 𝓡) := Represents.one.div represents_two two_ne_zero
    have yrep : VRep (fun i => (z i).2) y.2.toVc := hy.snd
    exact (yrep.clen.lt (hr.add half) (by linarith)).mono
      (fun _ h => mem_closedBall_zero_iff.mpr h.le)

  have bound z (hz : Ev i, z i ∈ D i) : PolyGrowth z := by
    apply (hr.poly.add (PolyGrowth.const (1 / 2 : ℝ))).mono'
    filter_upwards [hz, hr₀] with i h hi
    rw [Pi.add_apply, Prod.norm_def, Real.norm_of_nonneg h.1.1.le]
    exact max_le (h.1.2.le.trans (by linarith)) (mem_closedBall_zero_iff.mp h.2)

  obtain ⟨g, hg, paid⟩ := hu.exists_gevRep hjet (s := -(3 * b)) (b := 3 * b)
    (by linarith) (by linarith) tube bound
  refine ⟨fun i => curry (g i), hg, ?_⟩
  filter_upwards [paid] with i hi
  refine ⟨fun t x hx => (hi.1 (show (t, x) ∈ _ from hx)).2, ?_, hi.2⟩
  exact fun {t} ht => funext fun x => not_ne_iff.mp fun ne => ht (hi.1 (show (t, x) ∈ _ from ne)).1

end

/-! ## Divergence correction for a representative velocity

Replace each compactly supported approximate field by curl of the compact
Bogovskii potential, supported in the same ball. The change is rapid, by
the Bogovskii homotopy identity and vanishing Colombeau divergence. -/

section
local notation "K" => Bog.totalCost

section

variable {R s A : ℝ} {v : VF}

theorem CompactWave.smooth (h : CompactWave R s A v) : ContDiff ℝ ∞ (uncurry v) :=
  contDiff_infty.mpr fun k => (h.jet k).contDiff

theorem CompactWave.slice (h : CompactWave R s A v) (t) : ContDiff ℝ ∞ (v t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

def pot (R : ℝ) (v : VF) (t : ℝ) := bogCurl 0 R (v t)
def correct (R : ℝ) (v : VF) : VF := fun t => curl (pot R v t)

def curlL : ((ℝ × R3) →L[ℝ] R3) →L[ℝ] R3 :=
  ∑ i, (curlCoeff i).comp (ContinuousLinearMap.apply ℝ _ (0, unitVec i))

theorem curlL_eq (hv : ContDiff ℝ ∞ (uncurry v)) (t x) :
    curl (v t) x = curlL (fderiv ℝ (uncurry v) (t, x)) := by
  rw [curl_op.apply, curlL, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv, fderiv_right_eq (hv.differentiable (by simp) _)]
  rfl

theorem correct_wave (hr : 0 < R) (hs : 0 < s) (hw : s ≤ R / K)
    (hv : CompactWave R s A v) {s' B : ℝ}
    (hs' : s' ≤ s / 4) (hb : (‖curlL‖ * K * 4) * R * A * s⁻¹ ≤ B) :
    CompactWave R s' B (correct R v) ∧ ∀ t x, coordDivergence (correct R v t) x = 0 := by
  have est := Bog.bogCurl_est ℝ 0 hr
  have prop t := Bog.curl_bogCurl_prop hr (hv.slice t) (hv.supp t)
  refine ⟨⟨fun t => (prop t).2.1, ?_, ?_⟩, fun t => congrFun (prop t).2.2⟩
  · intro t ht
    have e : pot R v t = 0 :=
      funext fun _ => est.eq_zero (fun _ _ => congrFun (hv.silent ht) _) trivial
    rw [correct, e, curl_op.zero]
  · have jp k : JetBoundOn k 2 s (uncurry (pot R v)) univ (K * R * A) :=
      fun p _ => est.jetOn_param (d := univ) le_rfl hs.le hw
        ((hv.jet k).subset (subset_univ _)) p ⟨trivial, trivial⟩
    have smooth := contDiff_infty.mpr fun k => (jp k).contDiff
    have eq : uncurry (correct R v) =
        fun p => curlL (fderiv ℝ (uncurry (pot R v)) p) :=
      funext fun _ => curlL_eq smooth _ _
    intro k p _
    rw [eq]
    have hd := (jp (k + 1) p trivial).fderiv_quarter hs
    exact ((hd.map curlL).shrink hs').weaken
      (le_trans (le_of_eq (by ring)) hb)

end

variable [Scale]

variable {a b : ℝ} {r : 𝓡} {m : Travel}

theorem represents_correct (hm : Request a r m) {L s A : RepresentativeSequence ℝ}
    (hr : PolyGrowth L) (hr₀ : Ev i, 1 ≤ L i)
    {V} (hv : SmoothVF V m.v) (hc : Ev i, CompactWave (L i) (s i) (A i) (V i)) :
    Represents (fun i => correct (L i) (V i)) m.v := by
  intro t₀ t x₀ x ht hx
  refine (hv.represents ht hx).congr_rapid
    (NearlyInternal.bog_correction (f := fun i => V i (t₀ i)) hr
    (hr₀.mono fun _ hi => zero_lt_one.trans_le hi)
    (hc.mono fun _ hi => hi.slice _)
    (hc.mono fun _ hi => hi.supp _) ?_ _)
  intro y₀ hy
  obtain ⟨y, hy'⟩ := VRep.of_poly hy
  exact (hv.divg ht hy').zero_iff.mp (hm.sol t y)

theorem sol_velocity (hm : Request a r m) (hab : a ≤ b) (hb : 0 < b)
    (hr' : ‖r‖ ≤ exp a) {R} (hr : AsymptoticField.Represents R r) (hr₀ : Ev i, 1 ≤ R i) :
    ∃ V : RepresentativeSequence VF, SmoothVF V m.v ∧ Ev i,
      CompactWave (R i + 1 / 2) (scalePower (-(10 * b)) i) (scalePower (10 * b) i) (V i) ∧
        ∀ t x, coordDivergence (V i t) x = 0 := by
  obtain ⟨U, hu, hc⟩ := localize hm hab hb hr hr₀
  let L i := R i + 1 / 2
  let V i := correct (L i) (U i)
  have hL : L ≼ scalePower b := ((hr.norm_le_exp_iff.mp hr').mono_scalePower hab).add
    ((growth_const (1 / 2 : ℝ)).mono_scalePower hb.le)
  have hl : Ev i, 1 ≤ L i := hr₀.mono fun _ hi => by dsimp [L]; linarith
  have hv : Represents V m.v := represents_correct hm hL.polyGrowth hl hu hc
  have curl_cost := (growth_const (‖curlL‖ * K * 4)).mul_scalePower hL
  have unit := Growth.refl (scalePower (3 * b))
  have cost := ((curl_cost.mul_scalePower unit).mul_scalePower unit).lt_scalePower
    (b := 10 * b) (by linarith)
  have good : Ev i,
      CompactWave (L i) (scalePower (-(10 * b)) i) (scalePower (10 * b) i) (V i) ∧
        ∀ t x, coordDivergence (V i t) x = 0 := by
    filter_upwards [hc, hl, cost, holds_mul_scalePower_le (show -(3 * b) < 0 by linarith) K,
      holds_mul_scalePower_le (show -(10 * b) < -(3 * b) by linarith) 4] with i hi hl he hs hw
    have hk : 0 < K := Bog.totalCost_pos
    rw [scalePower_zero, Pi.one_apply] at hs
    exact correct_wave (zero_lt_one.trans_le hl) (scalePower_pos ..)
      ((le_div_iff₀' hk).mpr (hs.trans hl)) hi (by linarith)
      (by rw [scalePower_neg, Pi.inv_apply, inv_inv]; exact (le_abs_self _).trans he.le)
  exact ⟨V, hv.smooth_of_geo (good.mono fun _ hi => hi.1.jet), good⟩

end

/-! ## Lifting a single request to genuine motions

The Colombeau flow charts are stable. Thus actual Jacobians represent the
Colombeau Jacobians; in particular we get mild bounds. Hence genuine
Gevrey motion bounds relative to the input cost exponent (or any positive
exponent when that is zero). -/

section
variable [Scale] {a b : ℝ} {r : 𝓡} {m : Travel}

theorem diff {g : FieldC} (h : Regular (uncurry g)) (t) : Differentiable 𝓡 (g t) :=
  differentiableOn_univ.mp (h.after (.prod (.const t) .id)).diff

theorem bij_df (hm : Request a r m) (t x) :
    Bijective (fderiv 𝓡 (m.f t) x) := by
  have hi : LeftInverse (fderiv 𝓡 (m.b t) (m.f t x)) (fderiv 𝓡 (m.f t) x) := by
    have h := fderiv_comp x (diff hm.regular_b t _) (diff hm.regular_f t x)
    rw [show m.b t ∘ m.f t = id from funext (hm.left_inv t), fderiv_id] at h
    exact DFunLike.congr_fun h.symm
  exact ⟨hi.injective, (LinearMap.injective_iff_surjective
    (f := (fderiv 𝓡 (m.f t) x).toLinearMap)).mp hi.injective⟩

theorem df_chart (hm : Request a r m) (s t x) :
    ‖jacobianWithin univ (m.f t ∘ m.b s) x‖ ≤ exp (2 * a) := by
  rw [jacobianWithin_comp (diff hm.regular_f t _) (diff hm.regular_b s x), two_mul, Real.exp_add]
  exact (norm_matMul_le ..).trans (mul_le_mul (hm.jac_f ..) (hm.jac_b ..) (norm_nonneg _)
    (Real.exp_nonneg _))

theorem stable (hm : Request a r m) (s t : 𝓡) (x : E3) :
    StableFlow (eu m.v) s t x ∧ cflow (eu m.v) s t x = eu m.f t (eu m.b s x) := by
  let z := eu m.b s x
  have hz : eu m.f s z = x := hm.right_inv s _
  have h := StableFlow.of_chart (a := s) (b := t)
    ((eu_regular.mpr hm.regular_v).mono (subset_univ _))
    isOpen_univ ((eu_regular.mpr hm.regular_f).mono (subset_univ _))
    (fun x _ u _ => (hm.ode u x).hasDerivWithinAt)
    (mem_univ z) (fun u _ => bij_df hm u z)
  rwa [hz] at h

theorem df_flow (hm : Request a r m) {F : RepresentativeSequence Motion}
    (hv : SmoothVF (fun i => (F i).velocity) m.v)
    {s₀ t₀ : RepresentativeSequence ℝ} {x₀ : RepresentativeSequence R3}
    (ps : PolyGrowth s₀) (pt : PolyGrowth t₀) (px : PolyGrowth x₀) :
    (fun i => fderiv ℝ (flow (F i).velocity (s₀ i) (t₀ i)) (x₀ i)) ≼ scalePower (2 * a) := by
  obtain ⟨s, hs⟩ := (poly_iff_represents (X := 𝓡)).mp ps
  obtain ⟨t, ht⟩ := (poly_iff_represents (X := 𝓡)).mp pt
  obtain ⟨x, hx⟩ := VRep.of_poly px

  have hg := SMRepOn.cflow (hv.mono (subset_univ _)) ordConnected_univ
    (holds_of_all fun i => ⟨(F i).vc, (F i).smooth_velocity⟩)
  have hr : SMVOn (fun i => flow (F i).velocity (s₀ i) (t₀ i)) (m.f t ∘ m.b s) univ :=
    (hg.comp (.prodMk (.const hs) (.prodMk (.const ht) .id))
      (fun y _ => ⟨trivial, trivial, (stable hm s t y).1⟩)).congr
      (fun y _ => (stable hm s t y).2.symm)
  exact (hr.fderiv isOpen_univ trivial hx).norm_le_exp_iff.mp (df_chart hm s t x)

theorem jac_eventually (hm : Request a r m) (hab : a ≤ b) (hb : 0 < b)
    {F : RepresentativeSequence Motion} (hv : SmoothVF (fun i => (F i).velocity) m.v)
    {L : RepresentativeSequence ℝ} (pl : PolyGrowth L)
    (hsupp : Ev i, (F i).SupportedIn (Metric.closedBall 0 (L i))) :
    Ev i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖fderiv ℝ (flow (F i).velocity s t) x‖ ≤ scalePower (10 * b) i := by
  refine holds_all.mpr fun s => holds_imp.mpr fun hs => holds_all.mpr fun t =>
    holds_imp.mpr fun ht => holds_all.mpr fun x => ?_
  by_cases hx : Ev i, x i ∈ Metric.closedBall 0 (L i)
  · have px := pl.mono (x := x) <| hx.mono fun i hi =>
      (show ‖x i‖ ≤ L i from by simpa using hi).trans (le_abs_self _)
    exact ((df_flow hm hv (poly_interval hs) (poly_interval ht) px).lt_scalePower
      (by linarith)).mono fun _ hi => hi.le
  · filter_upwards [holds_not.mpr hx, hsupp] with i hi hh
    have e : flow (F i).velocity (s i) (t i) =ᶠ[𝓝 (x i)] id := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hi] with y hy
      rw [Motion.flow_velocity, hh.symm _ y hy, hh _ y hy]; rfl
    rw [e.fderiv_eq, fderiv_id]
    simpa using one_le_scalePower (show 0 ≤ 10 * b by positivity) i

omit [Scale] in
theorem flow_exists {R s A : ℝ} {v : VF} (hv : CompactWave R s A v)
    (hd : ∀ t x, coordDivergence (v t) x = 0) :
    ∃ F : Motion, F.IsMove ∧ F.SupportedIn (Metric.closedBall 0 R) ∧ F.velocity = v := by
  obtain ⟨F, hi, rfl, hs⟩ := Motion.exists_velocity_supported hv.smooth hd
    (isCompact_closedBall ..)
    (fun t x hx => by_contradiction fun hg => hx (hv.supp t hg))
  exact ⟨F, Motion.isMove_of_velocity hi (fun t ht => congrFun (hv.silent
    (fun h => ht (Ioo_subset_Icc_self h)))), hs, rfl⟩

theorem request_lift (hm : Request a r m) (hab : a ≤ b) (hb : 0 < b)
    (hr' : ‖r‖ ≤ exp a) {R} (hr : AsymptoticField.Represents R r) (hr₀ : Ev i, 1 ≤ R i) :
    ∃ F, Lifted R (scalePower (270 * b)) m F := by
  obtain ⟨V, hv, hc⟩ := sol_velocity hm hab hb hr' hr hr₀
  obtain ⟨F, hf⟩ := holds_exists.mp (hc.mono fun _ hi => flow_exists hi.1 hi.2)
  have hg : SmoothVF (fun i => (F i).velocity) m.v :=
    hv.congr_represents (fun _ _ _ _ => hf.mono fun _ hi => by simp only [hi.2.2]; exact .rfl)
  have hj := jac_eventually hm hab hb hg (hr.poly.add (PolyGrowth.const (1 / 2 : ℝ)))
    (hf.mono fun _ hi => hi.2.1)
  refine ⟨F, hg.represents, ?_⟩
  filter_upwards [hf, hc, hj, hr₀, holds_le_scalePower (show 0 < 10 * b by positivity) 2]
    with i hi hw hj hr hP
  refine ⟨hi.1, hi.2.1.mono (Metric.closedBall_subset_ball (by linarith)), ?_⟩
  rw [show 270 * b = (10 * b) *
    ((27 : ℕ) : ℝ) by norm_num; ring, scalePower_mul_natCast, Pi.pow_apply]
  refine hi.1.bound_of_stable hP (fun k => ?_) hj
  rw [hi.2.2, ← Pi.inv_apply, ← scalePower_neg]
  exact (hw.1.jet k).subset (subset_univ _)

end

/-! ## Simultaneous lifts

A motion fitting problem permits the whole family to be lifted internally.
For positive cost exponent, we can keep a firm budget. For zero exponent,
we need an extra saturation to choose subpower budgets; here we use KSet. -/

variable [Scale]

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]
variable {R : RepresentativeSequence ℝ}

-- Test candidate by comparing velocity on moderate boxes.
-- `fits` is closed (e.g. in N and F) (`ns_closed`).
def fits (R N : RepresentativeSequence ℝ) (U : RepresentativeSequence VF)
    (F : RepresentativeSequence Motion) :=
  (∀ t x, PolyGrowth t → PolyGrowth x →
    Rapid (fun i => (F i).velocity (t i) (x i) - U i (t i) (x i))) ∧
  (Ev i, PotentialSynthesis.Device.Input (2 * R i) (N i) (F i))

theorem fits_iff {U : RepresentativeSequence VF} {m : Travel} (hu : Represents U m.v) {N F} :
    fits R N U F ↔ Lifted R N m F := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ ht hx => (hu ht hx).congr_rapid (h.1 _ _ ht.poly hx.poly), h.2⟩
  · intro h
    refine ⟨?_, h.input⟩
    intro t x pt px
    obtain ⟨_, ht⟩ := (poly_iff_represents (X := 𝓡)).mp pt
    obtain ⟨_, hx⟩ := VRep.of_poly px
    exact (h.represents ht hx).rapid_sub (hu ht hx)

variable {a h : ℝ} {r W : 𝓡} {S : Set J} {m : J → Travel}

def budget (R : RepresentativeSequence ℝ) (S : Set J)
    (m : J → Travel) (N : RepresentativeSequence ℝ) :=
  (Ev i, 2 * R i ≤ N i) ∧ ∀ j ∈ S, ∃ F, Lifted R N (m j) F

section
variable (U : ∀ i, J₀ i → VF)
variable (hu : ∀ j ∈ S, ∀ z, AsymptoticField.Represents z j → Represents (fun i => U i (z i)) (m j).v)
include hu

theorem closed_budget (hk : KSet S) : NClosed (budget R S m) := by
  obtain ⟨s, compact, shadow_eq⟩ := hk
  have c : NClosed fun N =>
      ∀ z : ∀ i, J₀ i, (Ev i, z i ∈ s i) → ∃ F, fits R N (fun i => U i (z i)) F := by
    unfold fits
    ns_closed
  unfold budget
  refine NClosed.and (by ns_closed) (c.congr fun N => ?_)
  constructor
  · intro f j hj
    obtain ⟨z, hz, hz'⟩ := show j ∈ shadow s from shadow_eq ▸ hj
    exact (f z hz).imp fun _ => (fits_iff (hu j hj z hz')).mp
  · intro f z hz
    obtain ⟨j, hj⟩ := compact z hz
    have hmem : j ∈ S := shadow_eq.symm ▸ show j ∈ shadow s from ⟨z, hz, hj⟩
    exact (f j hmem).imp fun _ => (fits_iff (hu j hmem z hj)).mpr

theorem budget_exists (fam : Family a h r W S m)
    (hr : AsymptoticField.Represents R r) (hr₀ : Ev i, 1 ≤ R i) :
    ∃ N, N ≼ scalePower (270 * a) ∧ budget R S m N := by
  have hR : (fun i => 2 * R i) ≼ scalePower a := by
    simpa using! (growth_const (2 : ℝ)).mul_scalePower (hr.norm_le_exp_iff.mp fam.norm_r)
  have lift (b) (hb : 0 < b) (hab : 270 * a ≤ b) : budget R S m (scalePower b) := by
    refine ⟨(hR.lt_scalePower (by linarith)).mono (fun _ hi => (le_abs_self _).trans hi.le), ?_⟩
    intro j hj
    have step := request_lift (b := b / 270) (fam.request j hj) (by linarith)
      (by positivity) fam.norm_r hr hr₀
    rwa [show 270 * (b / 270) = b by ring] at step
  rcases fam.nonneg.lt_or_eq with ha | ha
  · exact ⟨_, Growth.refl _, lift _ (by positivity) le_rfl⟩
  subst a
  have hk := fam.size.resolve_right (lt_irrefl 0)
  obtain ⟨N, slack, paid⟩ := (closed_budget U hu hk).exists_slack fun b hb =>
    lift b hb (by simpa using hb.le)
  exact ⟨N, by simpa using slack.growth, paid⟩

end

/-- Lift all requests simultaneously and internally (indexed
by representatives of parameters). We pay 270 times the input
cost in exponents, including in the subpower case. -/
theorem Family.lift (fam : Family a h r W S m)
    (hr : AsymptoticField.Represents R r) (hr₀ : Ev i, 1 ≤ R i) :
    ∃ (N : RepresentativeSequence ℝ) (F : ∀ i, J₀ i → Motion),
      N ≼ scalePower (270 * a) ∧ (Ev i, 2 * R i ≤ N i) ∧
        ∀ j ∈ S, ∀ z, AsymptoticField.Represents z j → Lifted R N (m j) (fun i => F i (z i)) := by
  obtain ⟨V, hV⟩ := fam.ni_v
  let U (i) (z : J₀ i) : VF := fun t x => WithLp.toLp 2 (V i (z, t, x.ofLp))
  have hu j (hj : j ∈ S) z (hz : AsymptoticField.Represents z j) :
    Represents (fun i => U i (z i)) (m j).v := by
    intro s t y x ht hx
    apply hV (z := (j, t, x)) ⟨hj, trivial⟩ (hz.prod (ht.prod hx))
  obtain ⟨N, grow, big, paid⟩ := budget_exists U hu fam hr hr₀
  obtain ⟨F, hF⟩ := NClosed.selection (R := fun z G => fits R N (fun i => U i (z i)) G)
    (by unfold fits; ns_closed)
  refine ⟨N, F, grow, big, fun j hj z hz => ?_⟩
  obtain ⟨G, hG⟩ := paid j hj
  exact (fits_iff (hu j hj z hz)).mp (hF z G ((fits_iff (hu j hj z hz)).mpr hG))

end Lift

/-! ## Affine dependence, independence from representatives, and assembly

The affine bound projects: lift the weights keeping the sum
exactly zero, turn a bound downstairs on velocity combinations
into a representative one (with arbitrarily little slack), and
play the ordinary device.

As a corollary, synthesis for a given request is independent of
the lift (on a given stage and stencil). Indeed both projections
have the same velocity, so `Request.unique` applies. Thus with an
NI family of requests, we can use internally chosen lifts to have
a simultaneous representative for maps and velocities, realizing
near internality for the synthesis too.
-/

open scoped FastVJet

variable {ι : Type} [Fintype ι]

theorem finite_affine {d : PotentialSynthesis.Device} {c r U N H}
    (hd : d.Good c r U N H) (F : ι → Motion) (w : ι → ℝ)
    (hf : ∀ k, PotentialSynthesis.Device.Input r N (F k)) (hw : ∑ k, w k = 0) {b : ℝ}
    (hb : ∀ t x, ‖∑ k, w k • (F k).velocity t x‖ ≤ b) (t x) :
    ‖∑ k, w k • d.wave (F k) t x‖ ≤ d.L * H ^ c * b := by
  let e := (Fintype.equivFin ι).symm
  rw [← e.sum_comp]
  exact hd.affine (F ∘ e) (w ∘ e) (fun _ => hf _) ((e.sum_comp _).trans hw)
    (fun s y => by
      have hy := hb s y
      rw [← e.sum_comp] at hy
      exact hy) t x

variable [Scale]

theorem vrep_sum {z : ι → RepresentativeSequence R3}
    {u : ι → AsymptoticVector3} (h : ∀ k, VRep (z k) (u k)) :
    VRep (fun i => ∑ k, z k i) (∑ k, u k) :=
  Represents.sum (x := z) (a := fun k => CEu.ofVc (u k)) h _

theorem weights (w : ι → 𝓡) (hw : ∑ k, w k = 0) :
    ∃ z : ι → RepresentativeSequence ℝ,
      (∀ k, AsymptoticField.Represents (z k) (w k)) ∧ ∀ i, ∑ k, z k i = 0 := by
  classical
  choose z hz using fun k => exists_represents (w k)
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨z, hz, by simp⟩
  | inr h =>
    obtain ⟨l⟩ := h
    have hs := Represents.sum hz Finset.univ
    rw [hw] at hs
    refine ⟨fun k i => z k i - if k = l then ∑ j, z j i else 0, fun k => ?_, ?_⟩
    · by_cases hk : k = l
      · simpa [hk] using (hz l).sub hs
      · simpa [hk] using hz k
    · simp [Finset.sum_sub_distrib]

namespace Stage

variable {a h : ℝ} {r W : 𝓡} (s : Stage a h r W)

section

variable {m : ι → Travel} {F : ι → RepresentativeSequence Motion}
variable {w : ι → 𝓡} {D : ℝ}

theorem raw_sum (hf : ∀ k, s.Ready (m k) (F k))
    (hb : ∀ t x, ‖∑ k, w k • (m k).v t x‖ ≤ D)
    {z : ι → RepresentativeSequence ℝ}
      (hz : ∀ k, AsymptoticField.Represents (z k) (w k)) {q} (hq : D < exp q) :
    Ev i, ∀ t x, ‖∑ k, z k i • (F k i).velocity t x‖ ≤ scalePower q i := by
  have box : Ev i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball 0 (2 * s.R i),
      ‖∑ k, z k i • (F k i).velocity t x‖ < scalePower q i := by
    refine holds_all.mpr fun u => holds_imp.mpr fun hu =>
      holds_all.mpr fun y => holds_imp.mpr fun hy => ?_
    have py : PolyGrowth y :=
      (represents_two.mul s.represents_r).poly.mono (hy.mono fun i hi =>
        (show ‖y i‖ < 2 * s.R i from by simpa using hi).le.trans (le_abs_self _))
    obtain ⟨t, ht⟩ := (poly_iff_represents (X := 𝓡)).mp (poly_interval hu)
    obtain ⟨x, hx⟩ := VRep.of_poly py
    exact (vrep_sum (fun k => ((hf k).2.represents ht hx).smul (hz k))).eventually_lt
      ((hb t x).trans_lt hq)
  filter_upwards [box, holds_all_fin.mpr (fun k => (hf k).2.input)] with i hi hh t x
  by_cases hm : t ∈ Icc (0 : ℝ) 1 ∧ x ∈ Metric.ball 0 (2 * s.R i)
  · exact (hi t hm.1 x hm.2).le
  have he k : (F k i).velocity t x = 0 := by
    rcases le_total t 0 with ht | ht
    · exact congrFun ((hh k).move.velocity_start t ht) x
    rcases le_total 1 t with ht' | ht'
    · exact congrFun ((hh k).move.velocity_stop t ht') x
    exact (hh k).supp.velocity t (fun hx => hm ⟨⟨ht, ht'⟩, hx⟩)
  simpa [he] using (scalePower_pos q i).le

theorem affine (hf : ∀ k, s.Ready (m k) (F k))
    {p : ι → Travel} (hp : ∀ k, Projects (s.out (F k)) (p k))
    (hw : ∑ k, w k = 0) (hb : ∀ t x, ‖∑ k, w k • (m k).v t x‖ ≤ D)
    (t x) :
    ‖∑ k, w k • (p k).v t x‖ ≤ exp (cost * h) * D := by
  apply (div_le_iff₀' (Real.exp_pos _)).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hDb
  apply (div_le_iff₀' (Real.exp_pos _)).mpr
  let q := Real.log b
  have he : exp q = b := Real.exp_log ((norm_nonneg _).trans_lt ((hb t x).trans_lt hDb))
  have hq : D < exp q := he.symm ▸ hDb
  rw [← he, ← Real.exp_add]
  obtain ⟨z, hz, hz'⟩ := weights w hw
  obtain ⟨u, hu⟩ := exists_represents t
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  apply (vrep_sum (fun k =>
    (s.represents_wave (hf k) (hp k) hu hy).smul (hz k))).norm_le_exp_iff.mpr
  apply ((s.rate_growth.mono_scalePower (base_le s.h_nonneg)).mul_scalePower (Growth.refl _)).mono
  filter_upwards [s.raw_sum hf hb hz hq, s.good,
    holds_all_fin.mpr (fun k => (hf k).2.input)] with i hi hd hf'
  exact (finite_affine hd _ _ hf' (hz' i) hi (u i) (y i)).trans (le_abs_self _)

end

theorem unique_velocity {m p p' : Travel} {F G : RepresentativeSequence Motion}
    (hf : s.Ready m F) (hg : s.Ready m G)
    (hp : Projects (s.out F) p) (hp' : Projects (s.out G) p') :
    p.v = p'.v := by
  have hm (k : Fin 2) : s.Ready m (![F, G] k) := by
    fin_cases k
    · exact hf
    · exact hg
  have hq (k : Fin 2) : Projects (s.out (![F, G] k)) (![p, p'] k) := by
    fin_cases k
    · exact hp
    · exact hp'
  funext t x
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using
    s.affine (m := fun _ => m) hm hq (w := ![1, -1]) (by simp [Fin.sum_univ_two])
      (D := 0) (by simp [Fin.sum_univ_two]) t x

theorem plays (σ : Stencil) {m F} (hf : s.Ready m F) :
    ∃ p, Success cost a h r W m (σ.piece p) ∧
      ∀ G, s.Ready m G → Projects (s.out G) p := by
  obtain ⟨p, hp, hp'⟩ := s.play σ hf
  refine ⟨p, hp', fun G hg => ?_⟩
  obtain ⟨q, hq, hq'⟩ := s.play σ hg
  have he : p = q := hp'.toRequest.unique hq'.toRequest (s.unique_velocity hf hg hp hq)
  rwa [he]

variable {J : Type} {J₀ : ℕ → Type} [Model J J₀]
variable {S : Set J} {m : J → Travel}

theorem ni_of_represents (v : J → FieldC) (V : ∀ i, J₀ i → VF)
    (h : ∀ j ∈ S, ∀ z, AsymptoticField.Represents z j → SmoothVF (fun i => V i (z i)) (v j)) :
    NearlyInternalOn (fun p : J × 𝓡 × AsymptoticVector3 => v p.1 p.2.1 p.2.2) (S ×ˢ univ) :=
  ⟨fun i p => (V i p.1 p.2.1 (WithLp.toLp 2 p.2.2)).ofLp,
   fun {_ _} hp hx => (h _ hp.1 _ hx.1).represents hx.2.1 hx.2.2⟩

theorem works (σ : Stencil) (F : ∀ i, J₀ i → Motion)
    (hf : ∀ j ∈ S, ∀ z, AsymptoticField.Represents z j → s.Ready (m j) (fun i => F i (z i))) :
    ∃ g, Works cost a h r W S m g := by
  classical
  let f (j : J) i := F i (reprSeq j i)
  have hf' j (hj : j ∈ S) : s.Ready (m j) (f j) := hf j hj _ (represents_reprSeq j)
  have : Nonempty Travel := ⟨⟨0, 0, 0⟩⟩
  choose! p hp using fun j hj => s.plays σ (hf' j hj)
  let G i z := (s.d i).refMotion (F i z)
  have hg j (hj : j ∈ S) z (hz : AsymptoticField.Represents z j) :
    Projects (fun i => G i (z i)) (p j) :=
    (hp j hj).2 _ (hf j hj z hz)
  have hv := ni_of_represents (fun j => (p j).v) (fun i z => (G i z).velocity)
    (fun j hj z hz => (hg j hj z hz).v)
  refine ⟨fun j => σ.piece (p j), {
    success := fun j hj => (hp j hj).1
    ni_v := hv
    ni_cmd := σ.ni p hv
    ni_f := ni_of_represents (fun j => (p j).f) (fun i z => (G i z).toFun)
      (fun j hj z hz => (hg j hj z hz).f)
    ni_b := ni_of_represents (fun j => (p j).b) (fun i z => (G i z).symm.toFun)
      (fun j hj z hz => (hg j hj z hz).b)
    affine := ?_
  }⟩
  intro κ _ w j D hw hj hb t
  have ha := s.affine (m := m ∘ j) (F := f ∘ j) (p := p ∘ j)
    (fun k => hf' _ (hj k)) (fun k => hg _ (hj k) _ (represents_reprSeq _)) hw hb t
  exact ⟨σ.affine w (p ∘ j) ha, ha⟩

end Stage

/-- Colombeau harmonic synthesis. See `API` for the specifications. -/
public theorem synthesize
    {J : Type} {J₀ : ℕ → Type} [Model J J₀] {a h r W} {S : Set J} {m}
    (hm : Family a h r W S m) :
    ∃ g, Works cost a h r W S m g := by
  have := rieszTheory
  have := kernelTheory
  have := HarmProof.theory
  have := HarmProof.col
  let R i := max (reprSeq r i) 1
  have hr : AsymptoticField.Represents R r := by
    simpa only [max_eq_left hm.one_le] using (represents_reprSeq r).max Represents.one
  obtain ⟨N, F, hN, hn, hf⟩ := hm.lift hr (holds_of_all fun _ => le_max_right ..)
  obtain ⟨U, hu⟩ := exists_represents (3 * W)
  obtain ⟨s, e, rfl, _⟩ := Stage.setup PotentialSynthesis.synthesis hm.nonneg hm.budget hm.one_le
    hm.workspace hm.norm_W hr hu hn hN
  rw [← e] at hf
  obtain ⟨σ⟩ := stencil_exists
  exact s.works σ F (fun j hj z hz => ⟨hm.request j hj, hf j hj z hz⟩)

end VorticityPreparation.AsymptoticSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
