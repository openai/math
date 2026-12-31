module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Endpoint.ParticleControlAndExtraction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Descent
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seeley.SmoothExtensionOffIntervalInTime
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GalileanScaling.Rescale
import OAI.Analysis.ODE.CompleteFlow.Regularity


open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Preparing emission targets

Input targets on [0,1] are here extended with bounds (Seeley), then
viewed in the moderate regularity category and rescaled to terminal time.
This produces precisely intent data for the emission construction.
-/

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Function Endpoint
open scoped ContDiff FastVector FastNormed FastRealJet

namespace GalileanScaling

section

def targetGain : ℝ := 0.001 * Ex.g

theorem targetGain_pos : 0 < targetGain := by unfold targetGain Ex.g; positivity

abbrev unitTime : Set ℝ := Icc 0 1

variable [Scale]

/-- A family as in single-layer emission, sampled along the scale. -/
structure Input {d : ℕ} (p : RepresentativeSequence (ℝ → VJet d)) : Prop where
  smooth (i) : ContDiffOn ℝ ∞ (p i) unitTime
  bound (j : ℕ) : ∃ C : ℝ, Ev i, ∀ t ∈ unitTime,
    ‖iteratedDerivWithin j (p i) unitTime t‖ ≤ C * scalePower targetGain i

theorem bounds {d : ℕ} {p : RepresentativeSequence (ℝ → VJet d)}
    (hp : Input p) (k : ℕ) :
    ∃ C : ℝ, Ev i, ∀ j < k, ∀ t ∈ unitTime,
      ‖iteratedFDerivWithin ℝ j (p i) unitTime t‖ ≤ C * scalePower targetGain i := by
  induction k with
  | zero => exact ⟨0, Eventually.of_forall (by simp)⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hp.bound k
    refine ⟨max a b, ?_⟩
    filter_upwards [ha, hb] with i ha hb
    intro j hj t ht
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
    · exact (ha j h t ht).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (scalePower_pos ..).le)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact (hb t ht).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (scalePower_pos ..).le)

theorem signalAux {d : ℕ} {p : RepresentativeSequence (ℝ → VJet d)}
    (hp : Input p) (a : VJet d →L[ℝ] ℝ) :
    ∃ (g : RepresentativeSequence (ℝ → ℝ)) (f : 𝓡 → 𝓡),
      (∀ i, EqOn (g i) (a ∘ p i) unitTime) ∧
      SMRep g f ∧ ∀ t, JetBound {v | ‖v‖ ≤ 1} f t (Real.exp targetGain) := by
  obtain ⟨C, -, ext⟩ := Seeley.interval (F := VJet d)
  choose q hq eq bq using fun i => ext _ (hp.smooth i)
  let g i := a ∘ q i
  have bg (t : RepresentativeSequence ℝ) k :
    (fun i => iteratedFDeriv ℝ k (g i) (t i)) ≼ scalePower targetGain := by
    obtain ⟨B, hB⟩ := bounds hp (k + 1)
    refine BoundedBy.growth ⟨max (‖a‖ * C k * B) 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
    filter_upwards [hB] with i h
    have e := bq i k _ (fun j hj => h j (Nat.lt_succ_of_le hj)) (t i)
    dsimp only [g]
    rw [a.iteratedFDeriv_comp_left (hq i).contDiffAt (nat_le_infty _), abs_of_pos (scalePower_pos ..)]
    calc
      _ ≤ ‖a‖ * _ := a.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖a‖ * (C k * (B * scalePower targetGain i)) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc (C k), ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (scalePower_pos ..).le
  have tame : TameOn g (univ : Set 𝓡) := by
    intro t _ _ _
    exact ⟨fun k => Eventually.of_forall fun i =>
      ((a.contDiff.comp (hq i)).of_le (nat_le_infty _)).contDiffAt, fun k => (bg t k).polyGrowth⟩
  obtain ⟨f, hf⟩ := tame.exists_sMRepOn 𝓡
  refine ⟨g, f, fun i _ ht => congrArg a (eq i ht), hf, fun t => ?_⟩
  rw [← Real.exp_zero]
  apply (SMRepOn.cjet_iff_growth hf isOpen_univ (mem_univ _) (represents_reprSeq t)).mpr
  simpa only [zero_mul, sub_zero] using bg (reprSeq t)

theorem rescaled {f : 𝓡 → 𝓡}
    (h : ∀ t, JetBound {v | ‖v‖ ≤ 1} f t (Real.exp targetGain)) (t) :
    JetBound {v | ‖v‖ ≤ ‖emissionTimescale‖} (fun s => emissionTimescale⁻¹ *
      f (emissionTimescale⁻¹ * s)) t (Real.exp (targetGain - 1)) := by
  have map : PositiveOrderJetBound {v | ‖v‖ ≤ ‖emissionTimescale‖}
    (fun s => emissionTimescale⁻¹ * s) t {v | ‖v‖ ≤ 1} := by
    have a : ∀ v : 𝓡, ‖v‖ ≤ ‖emissionTimescale‖ → ‖emissionTimescale⁻¹ * v‖ ≤ 1 := by
      intro v hv
      rw [norm_mul, norm_inv]
      exact (inv_mul_le_one₀ (norm_pos_iff.mpr (cpowN_pos _).ne')).mpr hv
    simpa only [add_zero] using
      PositiveOrderJetBound.scalar_affine (t := t) (S := {v | ‖v‖ ≤ ‖emissionTimescale‖})
        (R := {v | ‖v‖ ≤ 1}) emissionTimescale⁻¹ 0 (by simp) a
  have val : Real.exp (targetGain - 1) = ‖emissionTimescale⁻¹‖ * Real.exp targetGain := by
    rw [norm_inv, emissionTimescale, norm_cpowN, Real.exp_sub, div_eq_inv_mul]
  rw [val]
  exact (JetBound.const _).mul ((h _).comp map)

variable [Capacity]

/-- Manufacture an intent whose physical-time readout target has a
smooth representative agreeing exactly with the input coordinates on
the observation interval. -/
theorem prepare {p : RepresentativeSequence (ℝ → VJet degree)} (hp : Input p)
    (a : VJet degree →L[ℝ] (ObsKey degree → ℝ)) :
    ∃ (_ : Intent) (g : RepresentativeSequence (ℝ → ObsKey degree → ℝ)),
      (∀ i, EqOn (g i) (a ∘ p i) unitTime) ∧
      SMRep g (fun t l => emissionTimescale * Intent.target l (emissionTimescale * t)) := by
  choose g f eg sm jet using fun l => signalAux hp ((ContinuousLinearMap.proj l).comp a)
  let inst : Intent := {
    target := fun l t => emissionTimescale⁻¹ * f l (emissionTimescale⁻¹ * t)
    regular := by
      intro l
      apply RegularOn.mul
      · fun_prop
      · exact (sm l).regOn.comp (by fun_prop) (mapsTo_univ ..)
    bound := fun l => rescaled (jet l) }
  refine ⟨inst, fun i t l => g l i t, fun i _ ht => funext (fun l => eg l i ht),
    (SMRepOn.pi sm).congr (fun t _ => funext fun l => ?_)⟩
  have ht : emissionTimescale ≠ 0 := (cpowN_pos _).ne'
  change emissionTimescale *
    (emissionTimescale⁻¹ * f l (emissionTimescale⁻¹ * (emissionTimescale * t))) = _
  rw [inv_mul_cancel_left₀ ht, mul_inv_cancel_left₀ ht]

/-- If decoded error has zero representative signal on the unit time
interval, its derivatives there are rapid. -/
theorem decode {f : RepresentativeSequence (ℝ → ObsKey degree → ℝ)}
    (hf : SMRepOn f (0 : 𝓡 → ObsKey degree → 𝓡) (Icc 0 1))
    (b : (ObsKey degree → ℝ) →L[ℝ] VJet degree)
    {g : RepresentativeSequence (ℝ → VJet degree)} (eq : Ev i, EqOn (g i) (b ∘ f i) unitTime)
    (k : ℕ) (t : RepresentativeSequence ℝ) (ht : Ev i, t i ∈ unitTime) :
    Rapid (fun i => iteratedDerivWithin k (g i) unitTime (t i)) := by
  obtain ⟨_, mt, rt⟩ := Represents.capture_Icc Represents.zero Represents.one ht
  have rp : Rapid (fun i => iteratedFDeriv ℝ k (f i) (t i) (fun _ => 1)) := by
    have h := hf.cds (col_uniqueDiffOn_Icc zero_lt_one)
      (v := fun _ : Fin k => 1) (u := fun _ _ => 1) (fun _ => Represents.one)
    have r := h.repOn mt rt
    change Represents _ (cds _ _ (fun _ => 0) _) at r
    rw [cds_zero] at r
    rw [← sub_zero (fun i => iteratedFDeriv ℝ k (f i) (t i) (fun _ => 1))]
    exact r.rapid_sub Represents.zero
  apply (PolyGrowth.const b).mul_bound_rapid rp
  filter_upwards [eq, ht, (hf.tameOn mt rt).contDiffAt k] with i he hti hc
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr he hti,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
      (b.contDiff.contDiffAt.comp _ hc) hti,
    b.iteratedFDeriv_comp_left hc le_rfl]
  exact b.le_opNorm _

end

/-! ## Recovering emission to high accuracy -/

section
variable [Scale]

abbrev timeScale : RepresentativeSequence ℝ := scalePower Ex.T

variable {K : ℕ → ℝ}

/-- Velocity signal for the observation, evaluated directly in the Raw frame. -/
def signal (r : Raw K timeScale emissionTimescale) (i : ℕ) (t : ℝ) (x : R3) :=
  timeScale i • r.b i (timeScale i * t) x

theorem scaledTime (i : ℕ) {t} (ht : t ∈ unitTime) :
    timeScale i * t ∈ Icc 0 (timeScale i) :=
  ⟨mul_nonneg (scalePower_pos ..).le ht.1, mul_le_of_le_one_right (scalePower_pos ..).le ht.2⟩

theorem signal_pot [HarmTheory] (r : Raw K timeScale emissionTimescale) :
    Ev i, ∀ t ∈ unitTime, IsPotentialAt (signal r i t) 0 := by
  filter_upwards [r.solution, r.layer, r.radius] with i sol lay bound
  intro t ht
  have ht' := scaledTime i ht
  apply IsPotentialAt.smul
  have sm : ContDiffAt ℝ ∞ (r.b i (timeScale i * t)) 0 :=
    (sol.u_smooth _ ht' 0).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨sm.of_le (nat_le_infty _), Eventually.of_forall (sol.div _ ht'), ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  by_contra ne
  exact hx.not_ge (bound _ ht' x (interior_subset (lay.vort _ ht' ne))).1.le

variable [Capacity]

section
variable [Intent]

/-- Read sparse coordinates on the raw signal and identify their data. -/
theorem raw_coordinate (r : Raw K timeScale emissionTimescale)
    (read : Reads emissionTimescale r.u ObsKey.i ObsKey.word Intent.target) (l : ObsKey degree) :
    SMRepOn (fun i t => iteratedPartialDeriv l.word (signal r i t) 0 l.i)
      (fun t => emissionTimescale * Intent.target l (emissionTimescale * t)) (Icc 0 1) := by
  let u (s : 𝓡) (x : CEu 3) := CEu.ofVc (r.u s x.toVc)
  let S : Set (𝓡 × CEu 3) := Ioo (-(1 / 4)) (emissionTimescale + 1 / 4) ×ˢ univ
  have sm : SMRepOn (fun i => uncurry (r.b i)) (uncurry u) S :=
    SMRepOn.euclidean_joint.mpr r.rep
  have scaled : SMRepOn (fun i t => timeScale i * t) (fun t => emissionTimescale * t) (Icc 0 1) :=
    (SMRepOn.const (represents_cpowN _)).mul SMRepOn.id
  have ht {t : 𝓡} (h : t ∈ Icc 0 1) : emissionTimescale * t ∈ Icc 0 emissionTimescale :=
    ⟨mul_nonneg (cpowN_pos _).le h.1, mul_le_of_le_one_right (cpowN_pos _).le h.2⟩
  have map : MapsTo (fun t => (emissionTimescale * t, 0)) (Icc 0 1) S := by
    have hpos : (0 : 𝓡) < 1 / 4 := by norm_num
    intro t h
    exact ⟨⟨(neg_neg_of_pos hpos).trans_le (ht h).1,
      (ht h).2.trans_lt (lt_add_of_pos_right _ hpos)⟩, mem_univ _⟩
  have sm' := ((CEu.toVc_smooth.comp_univ
    (sm.iteratedPartialDeriv_snd (slice_open (isOpen_Ioo.prod isOpen_univ)) l.word)).proj l.i).comp
      (scaled.prodMk (SMRepOn.const Represents.zero)) map
  have sm'' : SMRepOn (fun i t => iteratedPartialDeriv l.word (r.b i (timeScale i * t)) 0 l.i)
      (fun t => Intent.target l (emissionTimescale * t)) (Icc 0 1) :=
    sm'.congr (fun t h => (read _ (ht h) l).symm)
  unfold signal
  simp_rw [iteratedPartialDeriv_const_smul]
  exact (SMRepOn.const (represents_cpowN _)).mul sm''

end

/-- Decoded error is rapid, as seen via the zero sparse-coordinate
error in the quotient and the linear decoder from `exists_coordinates`. -/
theorem aligned [HarmTheory] (source : ∀ [Intent], ∃ r : Raw K timeScale emissionTimescale,
      Reads emissionTimescale r.u ObsKey.i ObsKey.word Intent.target)
    {p : RepresentativeSequence (ℝ → VJet degree)} (hp : Input p) :
    ∃ r : Raw K timeScale emissionTimescale,
      ∀ (k : ℕ) (t : RepresentativeSequence ℝ), (Ev i, t i ∈ unitTime) →
        Rapid (fun i => iteratedDerivWithin k
          (fun s => VJet.taylor degree (signal r i s) 0 - p i s) unitTime (t i)) := by
  obtain ⟨a, b, inv, val⟩ := exists_coordinates degree
  obtain ⟨inst, g, eq, rep⟩ := prepare hp a
  obtain ⟨r, read⟩ := source
  let f i t (l : ObsKey degree) := iteratedPartialDeriv l.word (signal r i t) 0 l.i
  have sm : SMRepOn (fun i t => f i t - g i t) (0 : 𝓡 → ObsKey degree → 𝓡) (Icc 0 1) :=
    SMRepOn.pi (fun l => ((raw_coordinate r read l).sub
      ((rep.mono (subset_univ _)).proj l)).congr (fun _ _ => (sub_self _).symm))
  refine ⟨r, decode sm b ?_⟩
  filter_upwards [signal_pot r] with i pot
  intro t ht
  have e : a (VJet.taylor degree (signal r i t) 0) = f i t :=
    funext (val _ _ (pot t ht))
  rw [comp_apply, map_sub, ← e, inv, eq i ht, comp_apply, inv]

end

/-! ## Curl cost from velocity cost -/

abbrev curlMap := diffCLMRight ℝ (curlCoeff (𝕜 := ℝ))

theorem curl_le {b : ℝ → R3 → R3} {z} (h : ContDiffAt ℝ ∞ (uncurry b) z) :
    ContDiffAt ℝ ∞ (uncurry (fun t => curl (b t))) z ∧
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (uncurry (fun t => curl (b t))) z‖ ≤
      ‖curlMap‖ * ‖iteratedFDeriv ℝ (k + 1) (uncurry b) z‖ := by
  have e : uncurry (fun t => curl (b t)) =ᶠ[nhds z] curlMap ∘ fderiv ℝ (uncurry b) := by
    filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)]
      with y hy using curl_op.clm_right (hy.differentiableAt (by simp))
  have d : ContDiffAt ℝ ∞ (fderiv ℝ (uncurry b)) z := h.fderiv_right (by simp)
  refine ⟨(curlMap.contDiff.contDiffAt.comp z d).congr_of_eventuallyEq e, fun k => ?_⟩
  rw [(e.iteratedFDeriv ℝ k).eq_of_nhds, ← norm_iteratedFDeriv_fderiv]
  exact curlMap.norm_iteratedFDeriv_comp_left d (nat_le_infty _)

/-! ## Cost exponents -/

def base (K : ℕ → ℝ) (k : ℕ) :=
  max (max 0 Ex.T) ((Finset.range (k + 2)).sup' (by simp) K)

/-- Basic budget after rescaling: one cost for the velocity multiplier,
two costs for spacetime stretch for each derivative up through k + 1
(including curl), one cost to cover the field and background size
along with raw derivatives. -/
def budget (K : ℕ → ℝ) (k : ℕ) :=
  (base K k + (base K k + base K k) * ((k + 1 : ℕ) : ℝ)) + base K k

theorem base_nonneg (K k) : 0 ≤ base K k := le_max_of_le_left (le_max_left ..)

theorem le_base (K) {k j} (hj : j ≤ k + 1) : K j ≤ base K k :=
  le_max_of_le_right (Finset.le_sup' K (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem base_double (K k) : base K k ≤ base K k + base K k :=
  le_add_of_nonneg_right (base_nonneg ..)

theorem within (K k) : base K k + base K k ≤ budget K k := by
  unfold budget
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (base_nonneg ..) (base_nonneg ..)) (Nat.cast_nonneg _))) le_rfl

theorem covered (K) {k j} (hj : j ≤ k + 1) : K j ≤ budget K k :=
  (le_base K hj).trans ((base_double ..).trans (within ..))

section Estimates
open Rescale

variable [Scale]

theorem jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b} (hab : a < b) {f : RepresentativeSequence (E → R3)} {x : RepresentativeSequence E} {k : ℕ}
    (cd : Ev i, ContDiffAt ℝ ∞ (f i) (x i))
    (h : ∀ j ≤ k, (fun i => iteratedFDeriv ℝ j (f i) (x i)) ≼ scalePower a) :
    Ev i, JetBoundAt k 1 1 (f i) (x i) (scalePower b i) := by
  simpa [scalePower_zero] using ev_jetAt_of_growth 1 hab
    (cd.mono fun _ c => c.of_le (nat_le_infty k))
    (r := 0) (fun j hj => by simpa using h j hj)

variable {K : ℕ → ℝ} (r : Raw K timeScale emissionTimescale)

abbrev drift (r : Raw K timeScale emissionTimescale) i := timeScale i • r.U i
abbrev field (r : Raw K timeScale emissionTimescale) i := vel (timeScale i) (r.U i) (r.b i)
abbrev load (r : Raw K timeScale emissionTimescale) i := rhs (timeScale i) (r.U i) (r.f i)
abbrev shell (r : Raw K timeScale emissionTimescale) i := region (timeScale i) (r.U i) (r.S i)

theorem scale_bound (K k) : timeScale ≼ scalePower (base K k) :=
  growth_scalePower (le_max_of_le_left (le_max_right ..))

theorem origin_bound (k) : r.U ≼ scalePower (base K k) :=
  r.origin.mono_scalePower (le_base K (Nat.zero_le _))

theorem drift_bound (k) : drift r ≼ scalePower (base K k + base K k) :=
  (scale_bound K k).smul_scalePower (origin_bound r k)

theorem stretch_bound (k) :
    (fun i => stretch (timeScale i) (r.U i)) ≼ scalePower (base K k + base K k) := by
  have one : (1 : RepresentativeSequence ℝ) ≼ scalePower (base K k + base K k) := by
    rw [← scalePower_zero]
    exact growth_scalePower (add_nonneg (base_nonneg ..) (base_nonneg ..))
  exact ((scale_bound K k).mono_scalePower (base_double ..)).mag.add
    (one.add (drift_bound r k).mag)

abbrev clock (t : RepresentativeSequence ℝ) i := timeScale i * t i

abbrev loc (r : Raw K timeScale emissionTimescale)
    (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) i :=
  back (timeScale i) (r.U i) (t i) (x i)

theorem time {t : RepresentativeSequence ℝ} (h : Ev i, t i ∈ unitTime) :
    Ev i, clock t i ∈ Icc 0 (timeScale i) :=
  h.mono (fun _ hi => scaledTime _ hi)

theorem load_rapid (j : ℕ) (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ unitTime) :
    Rapid (fun i => iteratedFDeriv ℝ j (uncurry (load r i)) (t i, x i)) := by
  have factors := ((scale_bound K 0).mag.pow_scalePower 2).mul_scalePower
    ((stretch_bound r 0).pow_scalePower j)
  apply factors.polyGrowth.mul_bound_rapid (r.force j _ (loc r t x) (time ht))
  filter_upwards [time ht, r.solution] with i hi sol
  apply (norm_rhs _ _ j _ _ (sol.f_smooth _ hi (loc r t x i))).trans
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

theorem field_bound {j k : ℕ} (hj : j ≤ k + 1)
    (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ unitTime) :
    (fun i => iteratedFDeriv ℝ j (uncurry (field r i)) (t i, x i)) ≼ scalePower (budget K k) := by
  have raw := (r.cost j _ (loc r t x) (time ht)).mono_scalePower (le_base K hj)
  have stretch := ((stretch_bound r k).pow_scalePower j).mono_scalePower
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj)
      (add_nonneg (base_nonneg ..) (base_nonneg ..)))
  apply (((scale_bound K k).mag.mul_scalePower stretch).mul_scalePower
    (raw.mag.add (origin_bound r k).mag)).mono
  filter_upwards [time ht, r.solution] with i hi sol
  exact (norm_vel _ _ j _ _ (sol.u_smooth _ hi (loc r t x i))).trans (le_abs_self _)

/-- Qualitative conclusions. -/
structure Outcome (r : Raw K timeScale emissionTimescale) (i : ℕ) : Prop where
  sol : SmoothFlow (field r i) (rhs (timeScale i) (r.U i) (r.P i)) (load r i) unitTime
  dec : Decays (field r i) unitTime
  layer : Layer unitTime (field r i) (load r i) (shell r i)
  fresh : ∀ t ∈ unitTime, Disjoint (shell r i t) (Metric.closedBall (-(t • drift r i)) (1 / 2))
  raw : CompleteVelocity ∞ (r.b i) (Icc 0 (timeScale i))
  vc : CompleteVelocity ∞ (field r i) unitTime

theorem outcome : Ev i, Outcome r i := by
  filter_upwards [r.solution, r.decays, r.layer, r.radius] with i sol dec lay rad
  have pos : 0 ≤ timeScale i := (scalePower_pos ..).le
  have vc := complete (r.U i) sol dec
  have s := solution (r.U i) pos sol
  have d := decay (r.U i) pos sol dec
  have v := complete_decay s d
  exact ⟨s, d, layer _ pos vc v lay,
    fun t ht => clearance _ t (fun x hx => (rad _ (scaledTime _ ht) x hx).1), vc, v⟩

theorem curl_bound {j k : ℕ} (hj : j ≤ k)
    (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ unitTime) :
    (fun i => iteratedFDeriv ℝ j (uncurry (fun t => curl (field r i t))) (t i, x i)) ≼
      scalePower (budget K k) := by
  rw [← one_mul (scalePower _)]
  apply (Growth.const curlMap).mul_bound (field_bound r (Nat.succ_le_succ hj) t x ht)
  filter_upwards [ht, outcome r] with i hi o
  exact (curl_le (o.sol.u_smooth _ hi _)).2 j

/-- Add a final buffer for returning to representatives. -/
def limit (K k) := budget K k + 1

omit [Scale] in
theorem buffer (K k) : budget K k < limit K k := lt_add_one _

theorem drift_limit (k) : Ev i, ‖drift r i‖ ≤ scalePower (limit K k) i :=
  growth_iff_le_scalePower.mp (drift_bound r k) _ ((within ..).trans_lt (buffer ..))

theorem shell_limit (k) :
    Ev i, ∀ t ∈ unitTime, shell r i t ⊆ Metric.closedBall 0 (scalePower (limit K k) i) := by
  refine holds_all.mpr (fun t => holds_imp.mpr (fun ht =>
    holds_all.mpr (fun x => holds_imp.mpr (fun hx => ?_))))
  simp only [Metric.mem_closedBall, dist_zero_right]
  have g : loc r t x ≼ scalePower (K 0) := by
    apply Growth.of_le_scalePower
    filter_upwards [time ht, hx, r.radius] with i hi xi rad
    exact (rad _ hi _ xi).2
  refine growth_iff_le_scalePower.mp ?_ _ (buffer ..)
  apply (g.mono_scalePower (covered K (Nat.zero_le _))).add_bound
    ((drift_bound r k).mono_scalePower (within ..))
  exact ht.mono fun _ hi => norm_recover _ hi _

theorem flow_limit (k : ℕ) :
    Ev i, ∀ s ∈ unitTime, ∀ t ∈ unitTime,
      JetBoundOn k 1 1 (flow (field r i) s t) (shell r i s) (scalePower (limit K k) i) := by
  refine holds_all.mpr fun s => holds_imp.mpr fun hs =>
    holds_all.mpr fun t => holds_imp.mpr fun ht =>
      holds_all.mpr fun x => holds_imp.mpr fun hx => jets (buffer ..) ?_ (fun j hj => ?_)
  · filter_upwards [hs, ht, outcome r] with i si ti o
    exact (o.vc.flow_contDiff si ti).contDiffAt
  apply ((r.particles j _ _ (loc r s x) (time hs) (time ht) hx).mono_scalePower
    (covered K (Nat.le.step hj))).add_bound ((drift_bound r k).mono_scalePower (within ..))
  filter_upwards [hs, ht, outcome r] with i si ti o
  exact norm_flow_vel _ (scalePower_pos ..).le o.raw o.vc _ si ti _

theorem field_limit (a : ℝ) (k : ℕ) :
    Ev i, JetBoundOn k 1 1 (uncurry (load r i)) (unitTime ×ˢ univ) (scalePower a i) ∧
      JetBoundOn k 1 1 (uncurry (field r i)) (unitTime ×ˢ univ) (scalePower (limit K k) i) ∧
      JetBoundOn k 1 1 (uncurry (fun t => curl (field r i t))) (unitTime ×ˢ univ)
        (scalePower (limit K k) i) := by
  rw [holds_and, holds_and]
  refine ⟨?_, ?_, ?_⟩ <;> refine holds_all.mpr fun z => holds_imp.mpr fun hz => ?_
  all_goals
    let t i := (z i).1
    let x i := (z i).2
    have ht : Ev i, t i ∈ unitTime := hz.mono fun _ h => h.1
  · refine jets (sub_one_lt a) ?_ (fun j _ => load_rapid r j t x ht _)
    filter_upwards [ht, outcome r] with i hi o
    exact o.sol.f_smooth _ hi _
  · refine jets (buffer ..) ?_ (fun j hj => field_bound r (Nat.le.step hj) t x ht)
    filter_upwards [ht, outcome r] with i hi o
    exact o.sol.u_smooth _ hi _
  · refine jets (buffer ..) ?_ (fun j hj => curl_bound r hj t x ht)
    filter_upwards [ht, outcome r] with i hi o
    exact (curl_le (o.sol.u_smooth _ hi _)).1

theorem frame (i t) :
    (fun x => field r i t (x - t • drift r i) + drift r i) = signal r i t :=
  funext (readout _ t)

end Estimates

end GalileanScaling

/-! ## All requirements together -/

open GalileanScaling

variable [HarmTheory] [PacketReadout.Solver] [KernelTheory] [NearlyInternal.ColKernelTheory]

theorem along [Scale] [Capacity] {p : RepresentativeSequence (ℝ → VJet degree)}
    (hp : Input p) (a : ℝ) (k : ℕ) :
    Ev i, Emits (p i) k (scalePower (limit (price (1000 * PacketReadout.budget)) k) i)
      (scalePower a i) := by
  have source [Intent] := extract (represents_cpowN _)
    (cpowN_pos _) (by norm_num [PacketReadout.budget])
    PacketReadout.program.frequently
  obtain ⟨r, fast⟩ := aligned source hp
  have acc : Ev i, ∀ j : Fin (k + 1), ∀ t ∈ unitTime,
      ‖iteratedDerivWithin j.val (observed degree (field r i) (drift r i) - p i)
        unitTime t‖ ≤ scalePower a i := by
    refine holds_all_fin.mpr fun j => holds_all.mpr fun t => holds_imp.mpr fun ht => ?_
    have eq i : observed degree (field r i) (drift r i) =
        fun t => VJet.taylor degree (signal r i t) 0 := by
      funext t
      rw [observed, frame]
    simp only [eq]
    exact rapid_iff_le_scalePower.mp (fast j.val t ht) a
  filter_upwards [outcome r, signal_pot r, acc, field_limit r a k, shell_limit r k,
    drift_limit r k, flow_limit r k] with i o pot ac fld sh dr fl
  refine ⟨_, _, _, _, drift r i, o.sol, Rescale.energy o.dec, o.dec, o.layer, o.fresh, ?_,
    fun s hs t ht x => ⟨flow_self_apply .., o.vc.flow_deriv hs ht _, o.vc.flow_cancel hs ht _⟩,
    fld.1, fun j hj => ac ⟨j, Nat.lt_succ_of_le hj⟩, sh, dr, fld.2.1, fld.2.2, fl⟩
  intro t ht j hj
  rw [observed, frame]
  exact VJet.deriv_taylor _ (pot _ ht) hj

public theorem singleLayerEmissionProof : SingleLayerEmission := by
  refine ⟨targetGain, limit (price (1000 * PacketReadout.budget)), targetGain_pos, ?_, ?_⟩
  · intro d p hp A k
    let : Capacity := ⟨d, 0⟩
    refine eventually_of_nat_scales fun n two huge => ?_
    let := Scale.ofNat n two huge
    refine along (p := fun _ => p) ⟨fun _ => hp, fun j => ?_⟩ (-A) k
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hp.continuousOn_iteratedDerivWithin (nat_le_infty j) (uniqueDiffOn_Icc zero_lt_one))
    refine ⟨C, Eventually.of_forall fun i t ht => ?_⟩
    exact (hC t ht).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hC t ht))
      (one_le_scalePower targetGain_pos.le _))
  · intro d p hp b A k
    let : Capacity := ⟨d, 0⟩
    refine eventually_of_nat_scales fun n two huge => ?_
    let := Scale.ofNat n two huge
    refine along (p := fun i => p (n i)) ⟨fun _ => hp _, fun j => ?_⟩ (-A) k
    obtain ⟨c, h⟩ := b j
    exact ⟨c, (tendsto_atTop.mpr huge).eventually h⟩

public theorem emissionTheorem : EmissionTheorem :=
  ⟨singleLayerEmissionProof⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
