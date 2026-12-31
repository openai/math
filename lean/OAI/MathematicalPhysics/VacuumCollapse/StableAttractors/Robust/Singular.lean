module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar.Atlas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Pair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionStability -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGeneratorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Robust propagation on the torus

[V] L2.1–2.

* `op`: energy bounds on the full interval. Bridge from baseline
  level 4 to classical solutions and back; apply the infinitesimal
  chart estimates from Atlas; concatenate; use density.
* `star`: strong-star convergence to the fixed reference propagator.
  Establish the `RingCost` hypotheses of Pair on infinitesimal
  intervals (including Hardy by zero-length chart estimate). These
  in particular give smallness of generator perturbation from
  levels 1 to 0 and 2 to 1. Apply Duhamel comparison as usual.
* `hf`: propagation of high-frequency observables. Rebase on
  the reference equation, treating the perturbation as a source.
  The crucial pairing test is again checked on infinitesimal
  intervals via Pair, using also the subpower bulk budget from the
  chart estimates. Conclude by regular high-frequency propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Singular

set_option autoImplicit false

noncomputable section

open scoped Price Sat.Tactic
open scoped Accelerate FastAdditive
open Wave Torus

variable {ι : Type} [Fintype ι] {K : Scale} {I : ℋ (Set ℝ)}
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

-- begin internal

open Set Filter Topology
open Radar MeasureTheory

/-! ## Bridge to classical solutions

`x.jet` are Fourier coefficients of the index-matched physical
legs. Hence the physical plain energy `light` is comparable to
the square of the energy norm (`light_le`, `light_ge`); and the
`gain`, `rich` quantities control weighted Sobolev norms (`wt_exit`,
`wt_bulk`). And we can `realize` at level 4.
-/

abbrev Leg := Option (Fin 4)

def leg (u : WaveField ι) : Leg → WaveField ι
  | none => u
  | some i => pd i u

lemma plain_legs (u : WaveField ι) (x) : Mor.plain u x = ∑ k, ‖leg u k x‖^2 := by
  rw [Mor.plain, Mor.jetSq, div_one, Fintype.sum_option, add_comm]
  rfl

lemma leg_le (u : WaveField ι) (k x i) : ‖leg u k x i‖^2 ≤ Mor.plain u x := by
  rw [plain_legs]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2).trans
    (Finset.single_le_sum (f := fun k => ‖leg u k x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- The classical field `u` (solving the wave equation at time `t`)
has state `v` at that time. -/
structure Realizes (a : LinearEq ι) (u : WaveField ι) (t : ℝ) (v : State ι) : Prop extends
    AtTime a u t where
  state : (ydata u t).state = v
  has : (Y ι).Has 1 v

namespace Realizes
variable {a : LinearEq ι} {u : WaveField ι} {t : ℝ} {v : State ι} (h : Realizes a u t v)
include h

lemma coord (k i) : v.jet k i = fc (fun x => slice (leg u k) t x i) := by
  have hu : ContDiff ℝ 1 (slice u t) :=
    contDiff_iff_contDiffAt.mpr fun x => cAt_slice ((h.reg _ rfl).lower (by decide))
  refine (congrArg (fun v : State ι => v.jet k i) h.state.symm).trans ?_
  refine (YData.state_jet (y := ydata u t) hu h.per k i).trans (congrArg fc (funext fun x => ?_))
  rw [jet_ydata ((h.reg _ rfl).diff (by decide))]
  cases k with
  | none => rfl
  | some k => cases k using Fin.cases <;> rfl

lemma cont (k i) : Continuous (fun x => slice (leg u k) t x i) := by
  apply Continuous.comp (continuous_apply i)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  cases k with
  | none => exact (cAt_slice (h.reg _ rfl)).continuousAt
  | some i => exact (cAt_slice ((h.reg _ rfl).pd i (l := 1) le_rfl)).continuousAt

lemma leg_sq (k i) :
    (tor 3).norm 0 (v.jet k i)^2 = ∫ x, ‖slice (leg u k) t x i‖^2 ∂μ 3 := by
  rw [h.coord, norm_fc, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact memLp_μ (h.cont k i) _

omit h in
lemma pi_bound (y : ι → ℂ) : ‖y‖^2 ≤ ∑ i, ‖y i‖^2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun i => ‖y i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma light_le : light u t ≤ (Y ι).norm 1 v ^ 2 := by
  have hi (k i) : Integrable (fun x => ‖slice (leg u k) t x i‖^2) (μ 3) :=
    integrable_μ ((h.cont k i).norm.pow _)
  have hj (k) := integrable_finsetSum Finset.univ fun i _ => hi k i
  rw [Y.norm_sq_jet h.has, Finset.sum_comm]
  simp only [h.leg_sq, ← integral_finsetSum _ (fun i _ => hi _ i)]
  rw [← integral_finsetSum _ (fun k _ => hj k)]
  refine integral_mono h.toAtTime.plain_int (integrable_finsetSum _ (fun k _ => hj k)) (fun x => ?_)
  rw [slice, plain_legs]
  exact Finset.sum_le_sum fun _ _ => pi_bound _

lemma light_ge : (Y ι).norm 1 v ^ 2 ≤ (Fintype.card ι * (Fintype.card Leg : ℝ)) * light u t := by
  rw [Y.norm_sq_jet h.has]
  have hh (i k) : (tor 3).norm 0 (v.jet k i) ^ 2 ≤ light u t := by
    rw [h.leg_sq]
    exact integral_mono (integrable_μ ((h.cont k i).norm.pow _))
      h.toAtTime.plain_int (fun x => leg_le ..)
  calc
    _ ≤ ∑ _i : ι, ∑ _k : Leg, light u t :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hh i k
    _ = _ := by simp [mul_assoc]

lemma weighted (k i) {w g : X 3 → ℝ} (hw : Continuous w) (hg : Integrable g (μ 3))
    (he : ∀ x, w x ^ 2 * ‖slice (leg u k) t x i‖^2 ≤ g x) :
    (tor 3).Bd 0 (mulD (fcr w) (v.jet k i)) (√(∫ x, g x ∂μ 3)) := by
  have hw' : Continuous (fun x => (w x : ℂ)) := Complex.continuous_ofReal.comp hw
  have hv := h.cont k i
  have hf : Continuous (fun x => (w x : ℂ) * slice (leg u k) t x i) := hw'.mul hv
  rw [h.coord, fcr, ← fc_mul (memLp_μ hw' _) (memLp_μ hv _)]
  refine (has_fc (memLp_μ hf _)).bd.mono ?_
  rw [norm_fc (memLp_μ hf _)]
  refine Real.sqrt_le_sqrt (integral_mono (integrable_μ (hf.norm.pow _)) hg (fun x => ?_))
  simpa [mul_pow] using he x

variable [Cur]

omit h [Fintype ι] in
lemma wt_cont (K : Scale) (S : Finset Patch) (t) : Continuous (wt K S t) :=
  continuous_iff_continuousAt.mpr fun _ => (wt_smooth K S t _ trivial).continuousAt

lemma wt_bulk (K : Scale) (S : Finset Patch) (k i) :
    (tor 3).Bd 0
      (mulD (fcr fun x => (√(wt K S t x))⁻¹) (v.jet k i))
      (√(rich K S u t)) := by
  have hp (x) := (wt_range K S t x).1
  have hc := h.toAtTime.gain_cont K S
  refine h.weighted k i ((wt_cont K S t).sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (hp x)).ne')
    (integrable_μ (((wt_cont K S t).inv₀ fun x => (hp x).ne').mul hc)) (fun x => ?_)
  rw [inv_pow, Real.sq_sqrt (hp x).le]
  exact mul_le_mul_of_nonneg_left ((leg_le ..).trans (plain_gain ..)) (inv_nonneg.mpr (hp x).le)

lemma wt_exit (K : Scale) (S : Finset Patch) (i) :
    (tor 3).Bd 0 (mulD (fcr fun x => (wt K S t x)⁻¹) (v.1 i)) (√(gain K S u t)) := by
  refine h.weighted none i ((wt_cont K S t).inv₀ fun x => (wt_range K S t x).1.ne')
    (integrable_μ (h.toAtTime.gain_cont ..)) (fun x => ?_)
  unfold gainFn Mor.jetSq
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [div_eq_inv_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) (sq_nonneg _)

end Realizes

/-- Nondegenerate compact interval. -/
def Solid (I : Set ℝ) := ∃ c d, c < d ∧ I = Icc c d

lemma Solid.uniqueDiff {I} (h : Solid I) : UniqueDiffOn ℝ I := by
  obtain ⟨c, d, h, rfl⟩ := h
  exact uniqueDiffOn_Icc h

lemma realize {I} (hi : Solid I) {a : LinearEq ι} (hv : a.Valid .raw I 1)
    {s} (hs : s ∈ I) {x : State ι} (hx : (Y ι).Has 4 x) :
    ∃ u, ∀ t ∈ I, Realizes a u t (a.U .raw t s x) := by
  obtain ⟨c, d, hi, rfl⟩ := hi
  obtain ⟨M, hl⟩ := hv.low
  have ha : a.Valid .raw (Icc c d) ↑(4 : ℕ) := hv.of_low _ (by norm_num) (by norm_num)
  have hx' : (Y ι).Has (4 : ℕ) x := by exact_mod_cast hx
  obtain ⟨u, hu, e⟩ := ha.cauchy hi hs le_rfl (State.has_fields hx' (by decide)) (f := 0) HPath.zero
  have hp (t) (ht : t ∈ Icc c d) : Per (slice u t) := (hu.path.has t ht).1.per
  have hsol := LinearEq.solves_of_classical hi hl.cont (fun t ht => (hl.bd t ht).1.per)
    hu.smooth hp hu.eqn
  have hz : (fun t => ofFields 0 (slice (0 : WaveField ι) t)) = 0 := by
    ext <;> simp [ofFields, slice, fc]
  rw [hz] at hsol

  refine ⟨u, fun t ht => ?_⟩
  have he := ha.duhamel (hu.path.state (by decide)) hsol ((Y ι).intble_zero ..) hs ht
  rw [LinearEq.run_zero ha hs ht, e, State.state_fields hx' (by decide)] at he
  rw [← he]
  refine ⟨⟨fun p h => hu.smooth p (show p 0 ∈ Icc c d from h.symm ▸ ht),
    fun p h => ?_, hp t ht, fun i =>
      per_slice_pd (uniqueDiffOn_Icc hi) (hu.smooth.lower (by decide)) hp i t ht⟩,
    rfl, ((hu.path.has t ht).state (by decide)).lower (by norm_num)⟩
  exact (hu.eqn p (show p 0 ∈ Icc c d from h.symm ▸ ht)).trans (add_zero _)

variable {s t : ℋ ℝ}

/-! ## Concatenation and density helpers -/

lemma limit (h : Window I) (hs : Ev (s ∈ I)) : ∃ s₀, Cv s s₀ := by
  obtain ⟨C, hc⟩ := h.bd
  have he : Ev (s ∈ Icc (-C) C) := by evt [hs, hc]; exact abs_le.mp (hc s hs)
  obtain ⟨s₀, -, hh⟩ := exists_cv_mem isCompact_Icc he
  exact ⟨s₀, hh⟩

/-- Concatenate. A transitive property with saturated failure set
need only be checked on infinitesimal subintervals. -/
lemma prolong (hw : Window I) (P : (ℋ ℝ) → (ℋ ℝ) → Prop)
    (hsat : Sat fun z : ℋ (ℝ × ℝ) => ¬ P z.1 z.2)
    (trans : ∀ {a b c : ℋ ℝ}, Ev (a ∈ I) → Ev (b ∈ I) → Ev (c ∈ I) → P a b → P b c → P a c)
    (near : ∀ {a b : ℋ ℝ} {r}, Ev (a ∈ I) → Ev (b ∈ I) → Cv a r → Cv b r → P a b)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) : P s t := by
  -- If there are bad pairs, their length has a uniform positive lower bound ...
  have bad : Sat fun z : ℋ (ℝ × ℝ) => Ev (z.1 ∈ I) ∧ Ev (z.2 ∈ I) ∧ ¬ P z.1 z.2 := by sati
  obtain ⟨n, hn⟩ := bad.uniform (Q := fun n z => Ev (1 ≤ n * |z.1 - z.2|)) (by intro; sati)
    (fun _ _ _ hij h => h.mono fun h => h.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (abs_nonneg _)))
    (fun z ⟨hx, hy, he⟩ => by
      obtain ⟨_, hb⟩ := limit hw hy
      have hf : ¬ Cv (z.1 - z.2) 0 :=
        fun h => he (near hx hy (by simpa using h.add hb) hb)
      rw [cv_zero_iff, not_not] at hf
      obtain ⟨C, h⟩ := hf
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine ⟨n, ?_⟩
      simp only [norm_one, Real.norm_eq_abs, abs_abs] at h
      exact h.mono fun h => h.trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _)))
  -- ... which we can repeatedly double, impossible.
  have lower (k : ℕ) {a b : ℋ ℝ} (ha : Ev (a ∈ I)) (hb : Ev (b ∈ I)) (h : ¬ P a b) :
      Ev (2^k ≤ n * |a-b|) := by
    induction k generalizing a b with
    | zero => simpa only [pow_zero] using hn (a, b) ⟨ha, hb, h⟩
    | succ k ih =>
      let m : ℋ ℝ := (a+b)/2
      have hm : Ev (m ∈ I) := by
        evt [ha, hb, hw.interval] with ha hb hI
        simpa [midpoint_eq_smul_add, m, div_eq_inv_mul] using
          (show midpoint ℝ a b ∈ I from hI.convex.midpoint_mem ha hb)
      simp only [pow_succ]
      by_cases he : P a m
      · exact (ih hm hb (fun g => h (trans ha hm hb he g))).mono fun h => by
          unfold m at h; price! only [h]
      · exact (ih ha hm he).mono fun h => by unfold m at h; price! only [h]
  by_contra h
  obtain ⟨C, hc⟩ := hw.bd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (n * (C+C)) (by norm_num : (1:ℝ) < 2)
  exact hk.not_ge (Ev.const_iff.mp (by
    evt [hs, ht, hc, lower k hs ht h] with hs ht hc hl
    exact hl.trans (mul_le_mul_of_nonneg_left (by price only [hc s hs, hc t ht]) (by positivity))))

/-- To upgrade a priori operator estimates to uniform bounds,
suffices to have pointwise domination on fast data. -/
lemma op_fast {E F A : Type} [Nonempty A] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {S : HScale E} {T : HScale F} {r q : ℝ}
    {f : ℋ (A → E → F)} {D : ℋ (Set A)}
    (h : Ev (∀ a ∈ D, ∃ C, S.Op r T q (f a) C))
    (hp : ∀ {a : ℋ A}, Ev (a ∈ D) → ∀ {x : ℋ E}, Ev (S.Fast x) →
      ordinary.Dom (T.norm q (f a x) ^ 2) (S.norm r x ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ a ∈ D, S.Op r T q (f a) C) := by
  obtain ⟨C, hC, e⟩ := Gauge.Dom.uniform_ordinary (p := fun ax : A × E => ax.1 ∈ D ∧ S.Fast ax.2)
    (x := fun ax => T.norm q (f ax.1 ax.2)^2) (a := fun ax => S.norm r ax.2 ^ 2)
    (fun ax h => hp (h.mono And.left) (h.mono And.right))
  refine ⟨√C, by positivity, ?_⟩
  evt [h, e]
  intro a ha
  obtain ⟨_, hop⟩ := h a ha
  refine HScale.op_of_clm hop.clm (hop.clm.opNorm_le_bound (by positivity) ?_) (fun _ => rfl)
  intro x
  refine closure_minimal (s := {x : S.Space r | S.Fast x.val}) (t := {x | ‖hop.clm x‖ ≤ √C * ‖x‖}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (S.dense_fast r x)

  intro y hy
  change ‖hop.clm y‖ ≤ √C * ‖y‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hC.le]
  have he := e (a, y.val) ⟨ha, hy⟩
  rwa [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)] at he

/-! ## Energy bound -/

/-- Nondegenerate case. -/
structure Env (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι))
    (L : LinearEq ι) : Prop where
  base : Singular K I a L
  solid : Ev (Solid I)

/-- An infinitesimal interval with its chart cover. -/
structure Near (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι))
    (L : LinearEq ι) (t₀ : ℝ) (S : Finset Patch) (J : ℋ (Set ℝ)) : Prop where
  env : Env K I a L
  cover : Cover K I a L t₀ S
  sub : Ev (J ⊆ I)
  interval : Ev (OrdConnected J)
  time (t : ℋ ℝ) : Ev (t ∈ J) → Cv t t₀

variable {t₀ : ℝ} {S : Finset Patch} {J : ℋ (Set ℝ)}

lemma span (hw : Window I) (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) : Ev (uIcc s t ⊆ I) := by
  evt [hw.interval, hs, ht] with hw hs ht
  exact hw.uIcc_subset hs ht

lemma Env.near (h : Env K I a L)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) (cs : Cv s t₀) (ct : Cv t t₀) :
    ∃ S, Near K I a L t₀ S (uIcc s t) := by
  obtain ⟨S, hS⟩ := cover h.base t₀
  refine ⟨S, h, hS, ?_, Ev.all ordConnected_uIcc, fun r hr => ?_⟩
  · exact span h.base.window hs ht
  · simpa using exists_cv_uIcc cs ct hr

variable {x : ℋ (State ι)}

lemma Env.realize (h : Env K I a L) (hs : Ev (s ∈ I)) (hx : Ev ((Y ι).Has 4 x)) :
    ∃ u : ℋ (WaveField ι), Ev (∀ t ∈ I, Realizes a u t (a.U .raw t s x)) ∧
      Ev (Realizes a u s x) := by
  have he : Ev (∃ u, ∀ t ∈ I, Realizes a u t (a.U .raw t s x)) := by
    evt [hs, hx, h.solid, h.base.valid] with hs hx hi hv
    exact Singular.realize hi hv hs hx
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp he
  refine ⟨u, hu, ?_⟩
  evt [hs, hx, h.base.valid, hu] with hs hx hv hu
  simpa only [hv.U_self hs (hx.lower (by norm_num))] using hu s hs

namespace Near
variable (h : Near K I a L t₀ S J)
include h

lemma mem (ht : Ev (t ∈ J)) : Ev (t ∈ I) := by
  evt [ht, h.sub] with ht hs; exact hs ht

lemma energy {u : ℋ (WaveField ι)}
    (hs : Ev (s ∈ J)) (ht : Ev (t ∈ J)) (hu : Ev (∀ t ∈ I, AtTime a u t)) :
    ordinary.Dom (gain K S u t) (light u s) ∧
    K.g.Dom (∫ τ in s..t, rich K S u τ) (light u s) := by
  refine Radar.energy h.cover (fun r hr => ?_)
  have hj : Ev (r ∈ J) := by
    evt [hs, ht, hr, h.interval] with hs ht hr h
    exact h.uIcc_subset hs ht hr
  have hi := h.mem hj
  exact ⟨h.time _ hj, hi, by evt [hi, hu]; exact hu _ hi⟩

end Near

lemma light_dom {u : ℋ (WaveField ι)} (hx : Ev (Realizes a u s x)) :
    ordinary.Dom (light u s) ((Y ι).norm 1 x ^ 2) :=
  .of_le (hx.mono fun h => by
    rw [Real.norm_of_nonneg (light_pos ..)]
    exact h.light_le.trans (le_abs_self _))

lemma Env.norm (h : Env K I a L) (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I))
    (hx : Ev ((Y ι).Has 4 x)) :
    ordinary.Dom ((Y ι).norm 1 (a.U .raw t s x)^2) ((Y ι).norm 1 x^2) := by
  obtain ⟨u, hu, he⟩ := h.realize hs hx
  have cost : ordinary.Dom (light u t) (light u s) := by
    refine prolong h.base.window (fun s t => ordinary.Dom (light u t) (light u s)) (by sati)
      (fun _ _ _ hd he => he.trans hd) ?_ hs ht
    intro s t t₀ hs ht cs ct
    obtain ⟨S, hn⟩ := h.near hs ht cs ct
    obtain ⟨hg, -⟩ := hn.energy (Ev.all left_mem_uIcc) (Ev.all right_mem_uIcc)
      (hu.mono fun g _ hr => (g _ hr).toAtTime)
    refine Gauge.Dom.trans (.of_le ?_) hg
    evt [hu, ht]
    rw [Real.norm_of_nonneg (light_pos ..)]
    exact ((hu t ht).light_gain ..).trans (le_abs_self _)
  refine Gauge.Dom.trans ⟨Fintype.card ι * (Fintype.card Leg : ℝ), ?_⟩
    (cost.trans (light_dom he))
  evt [hu, ht]
  rw [Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (light_pos ..)]
  exact (hu t ht).light_ge

lemma cases (h : Singular K I a L) : Env K I a L ∨ Ev I.Subsingleton := by
  by_cases he : Ev (Solid I)
  · exact .inl ⟨h, he⟩
  right
  evt [Ev.not_iff.mpr he, h.window.compact, h.window.interval] with hn hc hi
  by_contra hs
  have eq := eq_Icc_of_connected_compact
    ⟨(not_subsingleton_iff.mp hs).nonempty, hi.isPreconnected⟩ hc
  rw [eq, subsingleton_Icc_iff, not_le] at hs
  exact hn ⟨_, _, hs, eq⟩

-- end internal

/-- Uniform propagation, by the infinitesimal estimate, density,
and concatenation. -/
public theorem op (h : Singular K I a L) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ s ∈ I, ∀ t ∈ I, (Y ι).Op 1 (Y ι) 1 (a.U .raw t s) C) := /-impl-/ by
  rcases cases h with h|hsub
  · obtain ⟨C, hC, hg⟩ := op_fast (S := Y ι) (T := Y ι) (r := 1) (q := 1)
      (D := I ×ˢ I) (f := fun z => a.U .raw z.2 z.1)
      (h.base.valid.mono fun hv z hz => hv.op_U.imp fun _ hf => hf _ hz.2 _ hz.1)
      (fun {_} hz {_} hx => h.norm (hz.mono And.left) (hz.mono And.right) (hx.mono fun h => h 4))
    exact ⟨C, hC, hg.mono fun g s hs t ht => g (s, t) ⟨hs, ht⟩⟩
  refine ⟨1, zero_lt_one, ?_⟩
  evt [hsub, h.valid] with hsub hv
  intro s hs t ht
  rw [hsub ht hs]
  exact ((Y ι).op_lower le_rfl).congr fun _ hx => (hv.U_self hs hx).symm

-- begin internal

lemma op_at (h : Singular K I a L)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) :
    ∃ C : ℝ, Ev ((Y ι).Op 1 (Y ι) 1 (a.U .raw t s) C) := by
  obtain ⟨C, -, he⟩ := op h
  exact ⟨C, by evt [hs, ht, he]; exact he _ hs _ ht⟩

/-! ## Ring bounds -/

lemma weight_op [Cur] (K : Scale) (S : Finset Patch) (t) :
    ∃ C, (tor 3).Op 1 (tor 3) 0 (mulD (fcr fun x => (wt K S t x)⁻¹)) C := by
  have ht : Test (fun x => ((wt K S t x)⁻¹ : ℝ)) := by
    constructor
    · intro x n; simp only [wt_per K S t x n]
    · refine contDiff_iff_contDiffAt.mpr fun x => ?_
      have := (wt_smooth K S t x trivial).inv (wt_range ..).1.ne'
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp x this
  obtain ⟨C, hc⟩ := ht.fast.op 0
  exact ⟨_, hc.comp ((tor 3).op_lower zero_le_one)⟩

namespace Near
open scoped Dominance
variable (h : Near K I a L t₀ S J)
include h

/-- Uniform Hardy inequality. Need a component to pass scalar test
data through the energy estimate. Use `wt_exit`. -/
lemma hardy [Nonempty ι] :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ t ∈ J,
      (tor 3).Op 1 (tor 3) 0 (mulD (fcr fun x => (wt K S t x)⁻¹)) C) := by
  refine op_fast (f := fun t => mulD (fcr fun x => (wt K S t x)⁻¹))
    (Ev.all fun t _ => weight_op K S t) ?_
  intro t ht v hv
  let x : ℋ (State ι) := (fun _ => v, 0)
  have hx : Ev ((Y ι).Has 4 x) :=
    hv.mono fun h => Y.has_iff.mpr ⟨fun _ => h 4, fun _ => HScale.has_zero _ _⟩
  obtain ⟨u, hu, he⟩ := h.env.realize (h.mem ht) hx
  have hg := (h.energy ht ht (hu.mono fun h r hr => (h r hr).toAtTime)).1.trans (light_dom he)

  refine Gauge.Dom.trans (.of_le ?_) (hg.trans ⟨Fintype.card ι, ?_⟩)
  · evt [he]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    rw [← Real.le_sqrt (HScale.norm_nonneg ..)
      ((light_pos ..).trans (he.toAtTime.light_gain K S))]
    exact (he.wt_exit K S (Classical.arbitrary ι)).norm_le
  · evt [he]
    rw [Real.norm_of_nonneg (sq_nonneg _), Y.norm_sq he.has, abs_of_nonneg (sq_nonneg _)]
    simp [x, HScale.norm_zero]

/-- Assemble ring hypotheses on an infinitesimal interval:
standard weight upper bound, Lipschitz and Hardy constants;
moderate crude smoothness budget; power-small perturbation. -/
lemma rings [Nonempty ι] (B : ℝ) :
    ∃ C : ℝ, ∃ ε : ℝ, ∃ M : ℋ ℝ, B ≤ C ∧ 0 < ε ∧ K.Modt M ∧
      Ev ((∀ t ∈ J, RingCost (slice (a-L) t) (wt K S t) C (K.val ^ (-ε)) M) ∧
        ∀ q, q 0 ∈ J → wt K S (q 0) q.tail * ‖pd 0 (a-L).wp q‖ ≤ K.val ^ (-ε)) := by
  obtain ⟨A, hA⟩ := h.env.base.window.bd
  obtain ⟨N, hN⟩ := (h.env.base.ref.valid (by decide) (-A) A).low
  obtain ⟨Na, pa, ha⟩ := h.env.base.low
  obtain ⟨Nw, pw, hw⟩ := wt_bd K S
  obtain ⟨D, hd⟩ := wt_lip K S
  obtain ⟨E, -, he⟩ := h.hardy
  obtain ⟨ε, hε, hr⟩ := h.cover.red_all (h.env.solid.mono Solid.uniqueDiff)
    (J := J) (fun t ht => ⟨h.time t ht, h.mem ht⟩)
  let C := max (max B 1) (max D E)
  let M : ℋ ℝ := max (Na + N) (max Nw (costWt K S))
  obtain ⟨⟨cB, c1⟩, cD, cE⟩ : (B ≤ C ∧ 1 ≤ C) ∧ D ≤ C ∧ E ≤ C := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C, ε, M, cB, hε, by have := costWt_poly K S; unfold M; dominance, ?_⟩
  evt [hA, ha, hw, hd, he, hr, h.sub, diff_reg h.env.base] with hA ha hw hd he hr hs hc
  obtain ⟨ma, mw, mK⟩ : Na + N ≤ M ∧ Nw ≤ M ∧ costWt K S ≤ M := by
    rw [← max_le_iff, ← max_le_iff]
  constructor
  · intro t ht
    have hi := hs ht
    have ht' : t ∈ uIcc (-A) A := Icc_subset_uIcc (abs_le.mp (hA _ hi))
    exact {
      weight := wt_smooth K S t
      w_bd := (hw t).mono mw
      range := fun x => ⟨(wt_range ..).1, (wt_inverse ..).trans mK, (wt_range ..).2.trans c1⟩
      lip := fun x => (hd t x).trans cD
      hardy := ((he t ht).mono cE).bd
      p_bd := ((ha.bd t hi).sub (hN.bd t ht')).mono ma
      wp := fun x => (hr t ht x).wp
      low := fun x => (hr t ht x).low
      grad := fun x => (hr t ht x).dx (wt_range ..).1 (hc _ hi)
    }
  · intro q hq
    simpa only [X.cons_tail] using (hr _ hq q.tail).dt (wt_range ..).1

end Near

/-! ## Strong-star convergence -/

/-- Generator perturbation size, both for level 2 inputs and
level 1 inputs (with result in level -1). -/
lemma Env.acc (h : Env K I a L) {s : ℝ} (hs : s = 1 ∨ s = 2) :
    ∃ d : ℝ, 0 < d ∧ Ev (∀ t ∈ I, ∀ {x B}, (Y ι).Bd s x B →
      (HF.H 3 ι).Bd (s-2) ((a-L).gen .raw t x).2 (K.val ^ (-d) * B)) := by
  apply Spillover.right
  intro d hd _
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  rcases isEmpty_or_nonempty ι with _|_
  · refine Ev.all ?_
    intro _ x B hb
    rw [Subsingleton.elim ((a-L).gen _ t x).2 0]
    exact ((HF.H 3 ι).bd_zero _).mono (mul_nonneg (Real.rpow_nonneg K.pos.le _) hb.nonneg)
  obtain ⟨t₀, hc⟩ := limit h.base.window ht
  obtain ⟨S, hn⟩ := h.near ht ht hc hc
  obtain ⟨C, ε, M, -, he, -, hr⟩ := hn.rings 1
  obtain ⟨A, -, ha⟩ := ring_small ι C
  have hb : K.Bd (-ε) (A * K.val ^ (-ε)) := .of_dom (.const_mul .refl _)
  have hk := infinitesimal_pow (Scale.not_lo_iff.mpr ⟨_, neg_neg_of_pos he, hb⟩) hd
  evt [hr, hk]
  intro x B hx
  exact (ha (hr.1 _ left_mem_uIcc) hs hx).mono
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) hx.nonneg)

lemma cv_pow {d : ℝ} (hd : 0 < d) : Cv (K.val ^ (-d)) 0 :=
  Scale.Bd.cv_of_neg (K := K) (.of_dom .refl) (neg_neg_of_pos hd)

lemma outer (h : Singular K I a L) :
    ∃ J : Set ℝ, L.Valid .raw J 1 ∧ Ev (I ⊆ J) := by
  obtain ⟨C, hC⟩ := h.window.bd
  exact ⟨_, h.ref.valid (by norm_num) (-C) C,
    hC.mono fun h _ hr => Icc_subset_uIcc (abs_le.mp (h _ hr))⟩

lemma ref_valid (h : Singular K I a L) : Ev (L.Valid .raw I 1) := by
  obtain ⟨J, hJ, hj⟩ := outer h
  evt [hj, h.window.interval, h.window.compact] with hj hi hc
  exact hJ.subset hj hi hc

lemma ref_op (h : Singular K I a L) (j : ℝ) (hj : -1 ≤ j) (hj' : j ≤ 6) :
    ∃ C, Ev (∀ t ∈ I, ∀ s ∈ I, (Y ι).Op j (Y ι) j (L.U .raw t s) C) := by
  obtain ⟨J, hJ, hi⟩ := outer h
  obtain ⟨C, he⟩ := (hJ.of_low .raw hj hj').op_U
  exact ⟨C, hi.mono fun hi _ ht _ hs => he _ (hi ht) _ (hi hs)⟩

lemma gen_sub {a : LinearEq ι} {I} (ha : a.Valid .raw I 1) (hL : L.Valid .raw I 1)
    {t} (ht : t ∈ I) {x} (hx : (Y ι).Has 1 x) :
    a.gen .raw t x - L.gen .raw t x = (0, ((a - L).gen .raw t x).2) := by
  refine Prod.ext (sub_self x.2) ?_
  exact (Mode.sub_acc (ha.low.choose_spec.bd t ht).has (hL.low.choose_spec.bd t ht).has
    hx (by norm_num)).symm

lemma gen_gap (h : Env K I a L) {j : ℝ} (hj : j = 1 ∨ j = 2) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧ Ev (∀ t ∈ I, (Y ι).Op j (Y ι) (j - 1)
      (fun x => a.gen .raw t x - L.gen .raw t x) δ) := by
  obtain ⟨ε, he, hacc⟩ := h.acc hj
  let δ : ℋ ℝ := K.val ^ (-ε)
  refine ⟨δ, cv_pow he, ?_⟩
  evt [h.base.valid, ref_valid h.base, hacc] with ha hL hacc
  intro t ht
  have jl : -1 ≤ j := by price only [hj]
  have ju : j ≤ 6 := by price only [hj]
  obtain ⟨_, ea⟩ := (ha.of_low .raw jl ju).op_gen
  obtain ⟨_, eL⟩ := (hL.of_low .raw jl ju).op_gen
  constructor
  · intro _ _ hx hy
    rw [(ea t ht).add hx hy, (eL t ht).add hx hy, add_sub_add_comm]
  · intro z _ hx
    rw [(ea t ht).smul z hx, (eL t ht).smul z hx, smul_sub]
  · intro x B hx
    rw [gen_sub ha hL ht (hx.has.lower (by price))]
    let z := ((a - L).gen .raw t x).2
    have hz : ((HF.H 3 ι).shift (-1)).Bd (j - 1) z (δ * B) := by
      rw [HScale.shift_bd, show j - 1 + -1 = j - 2 by ring]
      exact hacc t ht hx
    simpa only [zero_add] using! ((HF.H 3 ι).bd_zero _).prod hz

lemma op_flip {f g : State ι → State ι} {j k C}
    (h : (Y ι).Op j (Y ι) k (fun x => f x - g x) C) :
    (Y ι).Op j (Y ι) k (fun x => g x - f x) C :=
  h.neg_op.congr fun _ _ => neg_sub ..

/-- Duhamel comparison with one lost derivative. Put the perturbed
propagator always at level 1: after the generator gap if `j = 2`,
before the gap if `j = 1`. -/
lemma prop_gap (h : Singular K I a L)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) {j : ℝ} (hj : j = 1 ∨ j = 2) :
    ∃ d : ℋ ℝ, Cv d 0 ∧ Ev ((Y ι).Op j (Y ι) (j - 1)
      (fun x => a.U .raw t s x - L.U .raw t s x) d) := by
  rcases cases h with he|he
  swap
  · refine ⟨0, tendsto_const_nhds, ?_⟩
    evt [he, h.valid, ref_valid h, hs, ht] with he ha hL hs ht
    rw [he ht hs]
    refine ((Y ι).op_zero _ _ _).congr (fun x hx => ?_)
    have hx' := hx.lower (show 1 ≤ j by price)
    rw [ha.U_self hs hx', hL.U_self hs hx', sub_self]
    rfl
  obtain ⟨δ, hd, gen⟩ := gen_gap he hj
  obtain ⟨s₀, cs⟩ := limit h.window hs
  obtain ⟨t₀, ct⟩ := limit h.window ht
  have cv (c : ℝ) : Cv (c * δ * |t - s|) 0 := by
    simpa only [mul_zero, zero_mul] using
      ((show Tendsto @δ curU (𝓝 0) from hd).const_mul c).mul (Tendsto.abs (ct.sub cs))
  obtain ⟨A, -, ha⟩ := op h
  rcases hj with rfl|rfl
  · obtain ⟨B, hb⟩ := ref_op h 0 (by norm_num) (by norm_num)
    rw [sub_self] at gen ⊢
    refine ⟨_, cv (B * A), ?_⟩
    evt [hs, ht, ha, hb, h.valid, ref_valid h, gen] with hs ht ha hb hv hw gen
    have sub := hv.interval.uIcc_subset hs ht
    exact op_flip (LinearEq.subtract_op (hw.of_low .raw (by norm_num) (by norm_num))
      (hw.of_low .raw (by norm_num) (by norm_num)) hv ht hs
      (fun _ hp => hb _ ht _ (sub hp))
      (fun _ hp => ha _ hs _ (sub hp))
      (fun _ hp => op_flip (gen _ hp)))
  · obtain ⟨B, hb⟩ := ref_op h 2 (by norm_num) (by norm_num)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at gen ⊢
    refine ⟨_, cv (A * B), ?_⟩
    evt [hs, ht, ha, hb, h.valid, ref_valid h, gen] with hs ht ha hb hv hw gen
    have sub := hv.interval.uIcc_subset hs ht
    exact LinearEq.subtract_op hv (hv.of_low .raw (by norm_num) (by norm_num))
      (hw.of_low .raw (by norm_num) (by norm_num)) ht hs
      (fun _ hp => ha _ (sub hp) _ ht)
      (fun _ hp => hb _ (sub hp) _ hs) gen

-- end internal

/-- Strong-star convergence as both times vary. `LinearEq.with_ref`
does the final step (density; continuity in reference times). -/
public theorem star (h : Singular K I a L) {s t : ℋ ℝ} {s₀ t₀ : ℝ}
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) (hs₀ : Cv s s₀) (ht₀ : Cv t t₀) :
    StrongStarAt (fun i => letI : Cur := i; (Y ι).asCLM 1 (Y ι) 1 (a.U .raw t s))
      curU ((Y ι).asCLM 1 (Y ι) 1 (L.U .raw t₀ s₀)) := /-impl-/ by
  obtain ⟨J, hJ, hi⟩ := outer h
  have hs' : Ev (s ∈ J) := by evt [hs, hi]; exact hi hs
  have ht' : Ev (t ∈ J) := by evt [ht, hi]; exact hi ht
  obtain ⟨C, he⟩ := op_at h hs ht
  have cl := hJ.compact.isClosed
  refine LinearEq.with_ref hJ (by norm_num) (cl.mem_of_tendsto ht₀ ht') (cl.mem_of_tendsto hs₀ hs')
    (tendsto_nhdsWithin_iff.mpr ⟨ht₀, ht'⟩) (tendsto_nhdsWithin_iff.mpr ⟨hs₀, hs'⟩) he ?_
  intro j hj ε hε
  obtain ⟨d, hd, hop⟩ := prop_gap h hs ht (j := j + 1) (by rcases hj with rfl|rfl <;> norm_num)
  rw [add_sub_cancel_right] at hop
  have hd' : Ev (d ≤ ε) := hd.ev (ge_mem_nhds hε)
  exact ((hop.and hd').mono fun ⟨ho, hd⟩ _ hx => (ho.mono hd).norm_le hx)

-- begin internal

/-! ## High-frequency transport -/

lemma pairData {a : LinearEq ι} {I : Set ℝ} {v : ℝ → State ι} {C}
    (ho : OrdConnected I) (hc : (Y ι).ContOn 2 v I)
    (he : a.Solves .raw I v 0)
    (hb : ∀ t ∈ I, (Y ι).Bd 1 (v t) C) : PairData I v C := by
  refine ⟨hc, fun t ht i k => ?_, hb⟩
  have hp : (tor 3).Prim (fun r => (v r).1 i) (fun r => (v r).2 i) I := by
    simp only [LinearEq.Solves, Pi.zero_apply, add_zero] at he
    exact (Y.prim_iff.mp he).1 i
  obtain ⟨h1, h2⟩ := Y.contOn_iff.mp hc
  let h := (h1 i).lower (show (2 : ℝ)-1 ≤ 2 by norm_num)
  have hd := hp.deriv (h2 i) ho ht (h.has ht)
  have hL := (((tor 3).coord (2-1) k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  change HasDerivWithinAt (fun r => ((tor 3).pack (2-1) ((v r).1 i)).val k)
    (((tor 3).pack (2-1) ((v t).2 i)).val k) I t at hL
  rw [((h2 i).has ht).pack_val] at hL
  exact hL.congr_of_mem (fun _ hr => by rw [(h.has hr).pack_val]) ht

variable {v : ℋ (ℝ → State ι)} {u : ℋ (WaveField ι)} {B : ℝ}

/-- Budget `z` in Pair: take `√(1 + rich)` from `wt_bulk`. -/
lemma Near.ringPair [Nonempty ι] (h : Near K I a L t₀ S (uIcc s t))
    (hu : Ev (∀ t ∈ I, Realizes a u t (v t)))
    (hv : Ev (PairData I v B)) :
    ∃ z : ℋ (ℝ → ℝ), ∃ C : ℝ, ∃ d M : ℋ ℝ, (¬ K.Lo 0 d) ∧ K.Modt M ∧
      K.Bd 0 (∫ r in s..t, z r ^ 2) ∧
      Ev (RingPair (uIcc s t) (a-L) v (wt K S) z C d M) := by
  obtain ⟨C, ε, M, hC, hε, hM, he⟩ := h.rings B
  have hrich : Ev (ContinuousOn (rich K S u) (uIcc s t)) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    exact (h.cover.rich_c (h.time r hr) (u := u) (by
      evt [hu, h.mem hr] with hu hr; exact (hu r hr).toAtTime)).mono fun hc =>
        hc.continuousWithinAt
  have hs : Ev (s ∈ uIcc s t) := Ev.all left_mem_uIcc
  have ht : Ev (t ∈ uIcc s t) := Ev.all right_mem_uIcc
  have hg := (h.energy hs ht (hu.mono fun hu r hr => (hu r hr).toAtTime)).2

  refine ⟨fun r => √(1 + rich K S u r), C, K.val ^ (-ε), M,
    Scale.not_lo_iff.mpr ⟨-ε, by price, .of_dom .refl⟩, hM, .of_dom ?_, ?_⟩
  · simp only [Real.rpow_zero]
    have hb : ordinary.Dom (light u s) 1 := by
      refine ⟨B^2, ?_⟩
      evt [hu, hv, h.mem hs] with hu hv hs
      rw [Real.norm_of_nonneg (light_pos ..), abs_one, mul_one]
      exact (hu s hs).light_le.trans
        (pow_le_pow_left₀ ((Y ι).norm_nonneg ..) (hv.bound s hs).norm_le 2)
    have hd : ordinary.Dom (t-s) 1 := Cv.dom ((h.time _ ht).sub (h.time _ hs))
    refine (hd.of_ordinary.add (hg.trans hb.of_ordinary)).congr ?_
    evt [hrich]
    simp only [Real.sq_sqrt (add_nonneg zero_le_one (rich_pos ..))]
    rw [intervalIntegral.integral_add (intervalIntegrable_const) hrich.intervalIntegrable]
    simp
  · evt [hu, hv, diff_reg h.env.base, h.sub, he, hrich] with hu hv ha hs he hrich
    exact {
      smooth := fun q hq => ha q (hs hq)
      slice := he.1
      dt := he.2
      data := ⟨hv.cont.mono hs, (fun r hr i k => (hv.dt r (hs hr) i k).mono hs),
        fun r hr => (hv.bound r (hs hr)).mono hC⟩
      cost := (continuousOn_const.add hrich).sqrt
      lower := fun _ _ => Real.one_le_sqrt.mpr (le_add_of_nonneg_right (rich_pos ..))
      weighted := fun r hr k i => ((hu r (hs hr)).wt_bulk K S k i).mono
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
    }

lemma integral_small {f : ℋ (ℝ → ℝ)} (hw : Window (uIcc s t))
    (hl : ∀ {b c : ℋ ℝ} {t₀}, Ev (b ∈ uIcc s t) → Ev (c ∈ uIcc s t) → Cv b t₀ → Cv c t₀ →
      ¬ K.Lo 0 (∫ r in b..c, f r)) :
    Cv (∫ r in s..t, f r) 0 := by
  by_cases hi : Ev (IntervalIntegrable f volume s t)
  swap
  · exact Cv.congr_ev tendsto_const_nhds
      ((Ev.not_iff.mpr hi).mono fun h => (intervalIntegral.integral_undef h).symm)
  have h : ¬ K.Lo 0 (∫ r in s..t, f r) := by
    refine prolong hw (fun b c => ¬ K.Lo 0 (∫ r in b..c, f r)) (by sati) ?_ hl
      (Ev.all left_mem_uIcc) (Ev.all right_mem_uIcc)
    simp only [Scale.not_lo_iff]
    rintro b c d hb hc hd ⟨_, hp, h₁⟩ ⟨_, hq, h₂⟩
    refine ⟨_, max_lt hp hq, (h₁.add_max h₂).congr ?_⟩
    evt [hi, hb, hc, hd]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (ordConnected_uIcc.uIcc_subset hb hc))
      (hi.mono_set (ordConnected_uIcc.uIcc_subset hc hd))
  obtain ⟨_, hp, h⟩ := Scale.not_lo_iff.mp h
  exact h.cv_of_neg hp

open PDO Wave.HF
open scoped Matrix.Norms.Elementwise

/-- Perturbation pairing test. The real pairing with Hermitian Weyl
operators applied to a differentiated jet leg has infinitesimal
integral, by concatenation of `ring_pair`. -/
lemma Env.pair (h : Env K I a L)
    (hu : Ev (∀ t ∈ I, Realizes a u t (v t))) (hv : Ev (PairData I v B))
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I))
    {J : Set ℝ} (hJ : IsOpen J) (hj : Ev (uIcc s t ⊆ J))
    {p : ℋ (ℝ → Symb 3 (EndMat ι))}
    (hp : plan.TStrong (clock J (Ev.all hJ)) 1 1 10 0 1 p)
    (hh : Ev (∀ r ∈ J, ∀ y, Matrix.conjTranspose (p r y) = p r y)) (k : Fin 4) :
    Cv (∫ r in s..t, rpair ((a-L).gen .raw r (v r)).2
      (opM (1/2) (p r) ((v r).jet (some k)))) 0 := by
  rcases isEmpty_or_nonempty ι with _|_
  · simp [rpair]
  have hsub := span h.base.window hs ht
  have hw : Window (uIcc s t) := by
    obtain ⟨A, hA⟩ := h.base.window.bd
    refine ⟨Ev.all (fun [Cur] => isCompact_uIcc), Ev.all ordConnected_uIcc, A, ?_⟩
    evt [hA, hsub]; exact fun r hr => hA _ (hsub hr)
  refine integral_small (K := K) hw (fun {b c t₀} hb hc cb cc => ?_)
  obtain ⟨S, hS⟩ := h.near (by evt [hb, hsub]; exact hsub hb)
    (by evt [hc, hsub]; exact hsub hc) cb cc

  obtain ⟨z, C, d, M, hd, hm, hz, hp'⟩ := hS.ringPair hu hv
  refine ring_pair hp' hd hm hz hJ ?_ hp hh k
  evt [hb, hc, hj]
  exact (ordConnected_uIcc.uIcc_subset hb hc).trans hj

lemma weak_U (h : Singular K I a L)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I))
    (hx : HF.Weak (Y ι) 1 x) :
    HF.Weak (Y ι) 1 (a.U .raw t s x) := by
  obtain ⟨B, hb⟩ := hx.bd
  obtain ⟨C, he⟩ := op_at h hs ht
  obtain ⟨D, hr⟩ := ref_op h 0 (by norm_num) (by norm_num)
  obtain ⟨d, hd, hg⟩ := prop_gap h hs ht (.inl rfl)
  rw [sub_self] at hg
  have hr' : Ev ((Y ι).Op 0 (Y ι) 0 (L.U .raw t s) D) := by
    evt [hr, ht, hs]; exact hr _ ht _ hs
  have hl := (hx.small zero_lt_one).op hr'
  have hg' : HF.Small (Y ι) 0 (a.U .raw t s x - L.U .raw t s x) := by
    refine HF.Small.of_bd (C := d * B) ((hg.and hb).mono fun ⟨hg, hb⟩ => hg.bd hb) ?_
    simpa only [zero_mul] using hd.mul_const B
  exact HF.Weak.of_small ⟨_, (he.and hb).mono fun ⟨he, hb⟩ => he.bd hb⟩
    ((hg'.add hl).congr (Ev.all (sub_add_cancel ..)))

/-- Write as forced reference solution, with a pure acceleration
force. -/
lemma rebase {a : LinearEq ι} {I} (ha : a.Valid .raw I 1) (hL : L.Valid .raw I 1)
    {v} (hc : (Y ι).ContOn 2 v I) (hv : a.Solves .raw I v 0) :
    let f r := ((a - L).gen .raw r (v r)).2
    (HF.H 3 ι).ContOn 0 f I ∧ L.Solves .raw I v (fun r => (0, f r)) := by
  intro f
  have he {r} (hr : r ∈ I) : a.gen .raw r (v r) - L.gen .raw r (v r) = (0, f r) :=
    gen_sub ha hL hr ((hc.has hr).lower (by norm_num))
  constructor
  · have hd := ((ha.of_low .raw (by norm_num) (by norm_num)).cont_gen hc).sub
      ((hL.of_low .raw (by norm_num) (by norm_num)).cont_gen hc)
    have hc' := (Y.snd_op _).contOn hd
    rw [show (2 : ℝ) - 1 - 1 = 0 by norm_num] at hc'
    exact hc'.congr (fun _ hr => by beta_reduce; rw [he hr])
  · refine HScale.Prim.congr hv ha.interval (fun _ _ => rfl) ?_
    filter_upwards [ae_restrict_mem ha.compact.measurableSet] with r hr
    rw [← he hr, add_sub_cancel, Pi.zero_apply, add_zero]

lemma small_sub {x y : ℋ (State ι)} (e : Ev (x = y)) :
    HF.Small (Y ι) 1 (x - y) :=
  (HF.Small.zero _ _).congr (e.mono fun h => (sub_eq_zero.mpr h).symm)

/-- Transport on level-4 data. Use `rebase` then
`HF.perturbed` with `weak_U`, `Env.acc`, `Env.pair`. -/
lemma transport [DecidableEq ι] {s₀ : ℝ} (he : Env K I a L)
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) (cs : Cv s s₀) (ct : Cv t t₀)
    (hx : HF.Weak (Y ι) 1 x) (hx4 : Ev ((Y ι).Has 4 x)) :
    HF L 1 s₀ t₀ x (a.U .raw t s x) := by
  have h := he.base
  have hsI := span h.window hs ht
  have mem {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s t)) : Ev (r ∈ I) := by evt [hsI, hr]; exact hsI hr
  let v : ℋ (ℝ → State ι) := fun r => a.U .raw r s x
  let f : ℋ (ℝ → V 3 ι) := fun r => ((a - L).gen .raw r (v r)).2

  have hc : Ev ((Y ι).ContOn 2 v I) := by
    evt [h.valid, hs, hx4] with ha hs hx4
    exact (ha.of_low _ (by norm_num) (by norm_num)).cont_U hs (hx4.lower (by norm_num))
  have hv : Ev (a.Solves .raw I v 0) := by
    evt [h.valid, hs, hx.has] with ha hs hx'
    exact ha.solves_U hs hx'
  have hf : Ev ((HF.H 3 ι).ContOn 0 f I ∧ L.Solves .raw I v (fun r => (0, f r))) := by
    evt [h.valid, ref_valid h, hc, hv] with ha hL hc hv
    exact rebase ha hL hc hv

  obtain ⟨C, -, hop⟩ := op h
  obtain ⟨B, hb⟩ := hx.bd
  have hp : Ev (PairData I v (C * B)) := by
    evt [h.window.interval, hc, hv, hop, hs, hb] with hi hc hv hop hs hb
    exact pairData hi hc hv (fun _ hr => (hop _ hs _ hr).bd hb)
  have small (r : ℋ ℝ) (hr : Ev (r ∈ I)) : HF.Small (HF.H 3 ι) (-1) (f r) := by
    obtain ⟨ε, he', hg⟩ := he.acc (.inl rfl)
    refine HF.Small.of_bd (C := K.val ^ (-ε) * (C * B)) ?_ ?_
    · evt [hg, hp, hr]
      rw [show (-1 : ℝ) = 1 - 2 by norm_num]
      exact hg _ hr (hp.bound _ hr)
    · simpa using (cv_pow (K := K) he').mul_const (C * B)

  have backdrop : L.Backdrop 100 univ :=
    ⟨h.ref.smooth.lower (by norm_num), fun r _ => h.ref.per r, fun x _ => h.ref.good x⟩
  obtain ⟨u, hu, -⟩ := he.realize hs hx4
  have hprop : HF L 1 s₀ t₀ (v s) (v t) :=
    HF.perturbed backdrop cs ct
      (by evt [hc, hsI]; exact hc.mono hsI)
      (by evt [hf, hsI]; exact hf.1.mono hsI)
      (by evt [hf, hsI]; exact HScale.Prim.subset hf.2 hsI)
      (fun _ hr => weak_U h hs (mem hr) hx)
      (fun _ hr => small _ (mem hr))
      (fun _ hJ hj _ hP => he.pair hu hp hs ht hJ hj hP)
  refine hprop.congr (small_sub ?_) (small_sub (Ev.all rfl))
  evt [h.valid, hs, hx.has] with ha hs hx'
  exact (ha.U_self hs hx').symm

lemma approx (hx : Ev ((Y ι).Has 1 x)) :
    ∃ y : ℋ (State ι), Ev ((Y ι).Has 4 y) ∧ HF.Small (Y ι) 1 (x - y) := by
  obtain ⟨ε, hε, hp⟩ := exists_pos_cv_zero
  have near : Ev (∃ y, (Y ι).Has 4 y ∧ (Y ι).Bd 1 (x - y) ε) := by
    evt [hx, hp]
    obtain ⟨y, hy, hd⟩ := ((Y ι).dense_fast 1).exists_dist_lt ⟨x, hx⟩ hp
    rw [dist_eq_norm] at hd
    exact ⟨_, hy 4, (hx.sub y.property).bd.mono hd.le⟩
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp near
  exact ⟨y, hy.mono fun h => h.1, HF.Small.of_bd (hy.mono fun h => h.2) hε⟩

-- end internal

/-- Weakly null level-1 data propagate according to the
high-frequency relation of the reference. -/
public theorem hf (h : Singular K I a L) [DecidableEq ι] {s t : ℋ ℝ} {s₀ t₀ : ℝ}
    (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I)) (hs₀ : Cv s s₀) (ht₀ : Cv t t₀)
    {x : ℋ (State ι)} (hx : HF.Weak (Y ι) 1 x) :
    HF L 1 s₀ t₀ x (a.U .raw t s x) := /-impl-/ by
  rcases cases h with he|he
  · obtain ⟨y, hy4, hxy⟩ := approx hx.has
    have hy := hx.of_sub hxy
    obtain ⟨C, hop⟩ := op_at h hs ht
    refine (transport he hs ht hs₀ ht₀ hy hy4).congr hxy ((hxy.op hop).congr ?_)
    evt [hop, hx.has, hy.has] with hop hx' hy'
    exact hop.sub hx' hy'
  · have ets : Ev (t = s) := by evt [he, hs, ht]; exact he ht hs
    have ets₀ : t₀ = s₀ := tendsto_nhds_unique (ht₀.congr_ev ets) hs₀
    subst t₀
    refine (HF.refl (h.ref.ready (by norm_num) _) hx).congr
      (small_sub (Ev.all rfl)) (small_sub ?_)
    evt [ets, h.valid, hs, hx.has] with ets ha hs hx'
    rw [ets, ha.U_self hs hx']

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Singular
