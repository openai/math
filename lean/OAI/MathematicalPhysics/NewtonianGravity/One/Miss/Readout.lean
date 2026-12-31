module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Level
import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Velocity
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Simultaneous readings of signals

Papers I §ZD; IV §§3–5 and §9. Given signals from past/future misses,
obtain bounds for position and velocity readings at specified times.
These are simultaneous bounds from above on norms and from below on
projections in two special directions.

* `readout` says for each signal launch the readings succeed on half
  the sweep times, for observation times comparable with a scale M
  sufficiently large compared with the time to start of the tail and
  duration of the sweep. Positions work throughout, by displacement;
  velocity readings use the analytic sublevel argument.
* `azimuth`: for transferring to events requiring projections in
  many directions at once, on prescribed angular momentum and at
  cost only a constant volume factor. Use a finite menu of rotations.

Constants are uniform for bounded numbers of observations and
compact families of nonzero directions and normalized times.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set Filter MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology

variable {d : ℕ}

/-!
## Rotating a list of vectors, with prescribed angular momentum

For testing projections in many directions simultaneously. To get uniform
nonzero projections after rotation, arrange uniform nonzero projections
in two orthogonal directions `a,b` before rotation. Indeed every vector
then generates under azimuth even in space (it has both axial and transverse
part when we take `a` as the rotation axis). Hence almost all azimuths
work; to get a menu with fixed bounds we use compactness.
-/

namespace Azimuth

def a (d) : V d := (3 / 5 : ℝ) • axis d 0 + (4 / 5 : ℝ) • axis d 1
def b (d) : V d := (4 / 5 : ℝ) • axis d 0 + (-3 / 5 : ℝ) • axis d 1

/-- Two orthogonal unit directions in the test cone. -/
public def eyes (d : ℕ) : Finset (V d) := by classical exact {a d, b d}

lemma eye (hd : d = 2 ∨ d = 3) {e : V d} (he : e ∈ eyes d) :
    ‖e‖ = 1 ∧ 3 / 5 ≤ ⟪e, axis d 0⟫ := by
  classical
  have : e = a d ∨ e = b d := by simpa [eyes] using he
  rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, ← real_inner_self_eq_norm_sq]
  rcases this with rfl | rfl <;>
    simp only [a, b, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] <;>
      norm_num [show 0 < d by omega, show 1 < d by omega]

def pole : ∀ d, Biv d
  | 3 => a 3
  | d => north d

lemma a_mem (d) : a d ∈ eyes d := by classical simp [eyes]
lemma b_mem (d) : b d ∈ eyes d := by classical simp [eyes]

lemma pole_norm (hd : d = 2 ∨ d = 3) : ‖pole d‖ = 1 := by
  rcases hd with rfl | rfl
  · exact norm_north (Or.inl rfl)
  · exact (eye (Or.inr rfl) (a_mem 3)).1

lemma ba : ⟪b 3, pole 3⟫ = 0 := by
  norm_num [pole, a, b, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]

lemma wedge_ne {x y : V d} (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪x, y⟫ = 0) : wedge x y ≠ 0 := by
  intro e
  simpa [e, h, hx, hy] using norm_wedge_sq x y

lemma cyclic (hd : d = 2 ∨ d = 3) {x y : V d} (hx : ∀ e ∈ eyes d, ⟪e, x⟫ ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ⟪y, turn (pole d) θ x⟫ ≠ 0 := by
  have cont : AnalyticOnNhd ℝ (fun θ => ⟪y, turn (pole d) θ x⟫) univ := fun θ _ =>
    without_expected_type ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ (V d) x)).analyticAt _
      |>.comp (analyticAt_turn (pole d) θ)
  by_contra e
  have tr (θ) : ⟪y, turn (pole d) θ x⟫ = 0 :=
    cont.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) e (mem_univ θ)
  have h : ⟪y, x⟫ = 0 := by simpa using tr 0
  have h2 : ⟪y, spin (pole d) (spin (pole d) x)⟫ = 0 := by
    simpa [turn_apply, inner_add_right, real_inner_smul_right, h] using tr Real.pi
  have h1 : ⟪y, spin (pole d) x⟫ = 0 := by
    simpa [turn_apply, inner_add_right, h, h2] using tr (Real.pi / 2)
  have nx : x ≠ 0 := fun e => hx _ (a_mem d) (by rw [e, inner_zero_right])
  have un := pole_norm hd
  rcases hd with rfl | rfl
  · rw [show pole 2 = north 2 by rfl, spin_north_two, real_inner_comm, inner_perp_left] at h1
    apply wedge_ne nx hy ((real_inner_comm ..).trans h)
    rw [← norm_eq_zero, norm_biv_two, h1, abs_zero]
  · rw [spin_three] at h1
    have hax : ⟪pole 3, x⟫ ≠ 0 := hx _ (a_mem 3)
    have ya : ⟪y, pole 3⟫ = 0 := by
      simpa [spin_sq_three, inner_sub_right, real_inner_smul_right, h, hax] using h2
    have wn : wedge (pole 3) x ≠ 0 := by
      intro e
      obtain ⟨t, rfl⟩ := (wedge_eq_zero_iff (by simp [← norm_ne_zero_iff, un])).mp e
      exact hx _ (b_mem _) (by rw [real_inner_smul_right, ba, mul_zero])
    exact wedge_ne hy wn h1 (by rw [wedge_wedge', h, ya, zero_smul, zero_smul, sub_self])

lemma finite_menu {ι X : Type} [Finite ι] [TopologicalSpace X]
    {K : Set X} (hc : IsCompact K)
    (f : ℝ → ι → X → ℝ) (hf : ∀ θ i, Continuous (f θ i))
    (h : ∀ x ∈ K, ∃ θ, ∀ i, 0 < f θ i x) :
    ∃ δ > 0, ∃ S : Finset ℝ, ∀ x ∈ K, ∃ θ ∈ S, ∀ i, δ ≤ f θ i x := by
  let U (p : ℝ × Set.Ioi (0 : ℝ)) : Set X := {x | ∀ i, p.2.1 < f p.1 i x}
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun p => by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hf ..)) (by
      intro x hx
      obtain ⟨θ, hθ⟩ := h x hx
      have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < f θ i x :=
        eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (hθ i))
      obtain ⟨δ, hδ, h⟩ := (eventually_mem_nhdsWithin.and this).exists
      exact mem_iUnion.mpr ⟨(θ, ⟨δ, hδ⟩), h⟩)
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : s, δ < p.1.2.1 :=
    eventually_all.mpr fun p => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds p.1.2.2)
  obtain ⟨δ, hδ, hd⟩ := (eventually_mem_nhdsWithin.and this).exists
  refine ⟨δ, hδ, s.image Prod.fst, fun x hx => ?_⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨p.1, Finset.mem_image_of_mem _ hp, fun i => ((hd ⟨p, hp⟩).trans (h i)).le⟩

def good (d) (C : ℝ) : Set (V d) :=
  {x | ‖x‖ ≤ C ∧ ∀ e ∈ eyes d, C⁻¹ ≤ |⟪e, x⟫|}

lemma good_compact (C) : IsCompact (good d C) := by
  simp only [good, ofPred_and, ofPred_forall]
  apply IsCompact.inter_right
  · simpa [Metric.closedBall] using
      isCompact_closedBall (0 : V d) C
  · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_const.inner continuous_id).abs

lemma good_of_scale {x : V d} {C v : ℝ} (hv : 0 < v) (hx : ‖x‖ ≤ C * v)
    (he : ∀ e ∈ eyes d, v / C ≤ |⟪e, x⟫|) : v⁻¹ • x ∈ good d C := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hv).mpr hx
  · intro e he'
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hv), le_inv_mul_iff₀ hv]
    exact he e he'

local notation "End" d:arg => V d →L[ℝ] V d
open ContinuousLinearMap

lemma align (hd : d = 2 ∨ d = 3) (J : Biv d) :
    ∃ J₀, ‖J₀‖ = ‖J‖ ∧ ∃ R : End d, IsRot R ∧
      ∀ θ, wedgeMap (R * turn (pole d) θ) J₀ = J := by
  by_cases h : J = 0
  · subst J; exact ⟨0, rfl, 1, .one, fun _ => map_zero _⟩
  have un := pole_norm hd
  rcases hd with rfl | rfl
  · refine ⟨J, rfl, 1, .one, fun θ => ?_⟩
    rw [one_mul, (isRot_turn (Or.inl rfl) un θ).wedgeMap_two, one_apply_eq_self]
  · have hd : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := Or.inr rfl
    obtain ⟨R, hR, e⟩ := exists_isRot_map hd un (norm_unitDir h)
    refine ⟨‖J‖ • pole 3, by simp [norm_smul, un], R, hR, fun θ => ?_⟩
    rw [map_smul, wedgeMap_mul, mul_apply_eq_comp, wedgeMap_turn_self hd un, hR.wedgeMap_three,
      e, norm_smul_unitDir]

variable (ι : Type) [Finite ι]

variable (α : Type) [Finite α] {l : ℝ}

lemma menu₀ (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 < C) (hl : 0 < l) (u : ℝ) :
    ∃ δ > 0, ∃ S : Finset ℝ, ∀ (x : ι → V d), (∀ i, x i ∈ good d C) →
      ∀ y : α → V d, (∀ e, ‖y e‖ ∈ Icc l u) →
        ∃ θ ∈ S, ∀ i e, δ ≤ |⟪y e, turn (pole d) θ (x i)⟫| := by
  have ann : IsCompact {v : V d | ‖v‖ ∈ Icc l u} :=
    (isCompact_closedBall 0 u).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      (fun _ hv => mem_closedBall_zero_iff.mpr hv.2)
  obtain ⟨δ, hδ, S, hS⟩ := finite_menu
    ((isCompact_pi_infinite (fun _ : ι => good_compact (d := d) C)).prod
      (isCompact_pi_infinite (fun _ : α => ann)))
    (fun θ (j : ι × α) z => |⟪z.2 j.2, turn (pole d) θ (z.1 j.1)⟫|)
    (fun θ j => (((continuous_apply j.2).comp continuous_snd).inner
      ((turn (pole d) θ).continuous.comp
        ((continuous_apply j.1).comp continuous_fst))).abs)
    (fun z hz => by
      apply Eventually.exists (f := 𝓝[≠] (0 : ℝ))
      refine eventually_all.mpr fun j => ?_
      simp only [abs_pos]
      refine cyclic hd (fun e he => abs_pos.mp
        ((inv_pos.mpr hC).trans_le ((hz.1 j.1).2 e he))) ?_
      exact norm_pos_iff.mp (hl.trans_le (hz.2 j.2).1))
  refine ⟨δ, hδ, S, fun x hx y hy => ?_⟩
  obtain ⟨θ, hθ, h⟩ := hS (x, y) ⟨hx, hy⟩
  exact ⟨θ, hθ, fun i e => h (i, e)⟩

/-- Fixed finite menu of rotations taking the same angular momentum into `J`.
One of them gives uniform bounds from below for all the tests. -/
theorem menu (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 < C)
    (hl : 0 < l) (u : ℝ) :
    ∃ D, C ≤ D ∧ ∃ S : Finset ℝ, ∀ J : Biv d,
      ∃ J₀, ‖J₀‖ = ‖J‖ ∧ ∃ R : ℝ → End d, (∀ θ, IsRot (R θ) ∧ wedgeMap (R θ) J₀ = J) ∧
        ∀ (x : ι → V d) (v : ι → ℝ), (∀ i, 0 < v i) →
          (∀ i, ‖x i‖ ≤ C * v i ∧ ∀ e ∈ eyes d, v i / C ≤ |⟪e, x i⟫|) →
          ∀ y : α → V d, (∀ e, ‖y e‖ ∈ Icc l u) →
            ∃ θ ∈ S, ∀ i e, v i / D ≤ |⟪y e, R θ (x i)⟫| := by
  obtain ⟨δ, hδ, S, hS⟩ := menu₀ ι α hd hC hl u
  refine ⟨max C δ⁻¹, le_max_left .., S, fun J => ?_⟩
  obtain ⟨J₀, hJ, P, hP, h⟩ := align hd J
  refine ⟨J₀, hJ, fun θ => P * turn (pole d) θ,
    fun θ => ⟨hP.mul (isRot_turn hd (pole_norm hd) θ), h θ⟩, ?_⟩
  intro x v hv hx y hy
  obtain ⟨θ, hθ, l⟩ := hS _ (fun i => good_of_scale (hv i) (hx i).1 (hx i).2)
    (fun e => vadj P (y e)) (fun e => by rw [hP.isOrth.vadj]; exact hy e)
  refine ⟨θ, hθ, fun i e => le_trans
    (div_le_div_of_nonneg_left (hv i).le (inv_pos.mpr hδ) (le_max_right ..)) ?_⟩
  specialize l i e
  rw [vadj_inner_left, map_smul, map_smul, real_inner_smul_right, abs_mul,
    abs_of_pos (inv_pos.mpr (hv i)), le_inv_mul_iff₀ (hv i)] at l
  rw [div_inv_eq_mul]
  exact l

end Azimuth

open Azimuth

variable {ι : Type} [Fintype ι]

/-- Observed positions and velocities at a single time. Size bounds
and lower bounds on projections in the test directions U. -/
public structure Lit (K M v : ℝ) (x : Phase ι d) (U : Set (V d)) : Prop where
  q : ‖x.1‖ ≤ K * (M * v)
  speed : ‖x.2‖ ≤ K * v
  low (i : ι) (e : V d) (he : e ∈ U) :
    M * v / K ≤ |⟪e, x.1 i⟫| ∧ v / K ≤ |⟪e, x.2 i⟫|

public lemma Lit.le_speed {K M v : ℝ} {x : Phase ι d} (hd : d = 2 ∨ d = 3)
    (hx : Lit K M v x (eyes d)) (i : ι) :
    v / K ≤ ‖x.2 i‖ :=
  (hx.low i _ (a_mem d)).2.trans ((abs_real_inner_le_norm ..).trans (by
    rw [(eye hd (a_mem d)).1, one_mul]))

/-- To lower-bound joint volume of a target, it suffices to lower-bound
volume of a source event on another joint, with membership guarantee:
if given observations are lit for the special directions, and *any*
rotation which lights up the requested directions would put us in the
target, then we are in the source. Cost is a constant factor; energy and
angular-momentum magnitude preserved.

Indeed one such rotation suffices; use the finite menu to cover by rotated
copies of the target. -/
public theorem azimuth (m : Mass ι) (hd : d = 2 ∨ d = 3) (β α : Type) [Finite β] [Finite α]
    {K l : ℝ} (hK : 0 < K) (hl : 0 < l) (u : ℝ) :
    ∃ D, K ≤ D ∧ ∃ L : ℝ, 0 < L ∧
    ∀ (E : ℝ) (J : Biv d) (B : Set (Phase ι d)), ∃ J₀, ‖J₀‖ = ‖J‖ ∧
      ∃ A, m.vol (.joint E J₀) A ≤ ENNReal.ofReal L * m.vol (.joint E J) B ∧
        ∀ x M (v : β → ℝ) (y : β → Phase ι d), 0 < M → (∀ i, 0 < v i) →
        (∀ i, Lit K M (v i) (y i) (eyes d)) →
        ∀ dirs : α → V d, (∀ e, ‖dirs e‖ ∈ Icc l u) →
          (∀ R, IsRot R → (∀ i, Lit D M (v i) (rotatePhase R (y i)) (range dirs)) →
            rotatePhase R x ∈ B) → x ∈ A := by
  obtain ⟨D, hD, P, hP⟩ := menu (β × ι × Bool) α hd hK hl u
  refine ⟨D, hD, P.card.succ, by positivity, fun E J B => ?_⟩
  obtain ⟨J₀, hJ, R, hR, h⟩ := hP J
  refine ⟨J₀, hJ, ⋃ θ ∈ P, rotatePhase (R θ) ⁻¹' B, ?_, ?_⟩
  · rw [ENNReal.ofReal_natCast]
    refine (measure_biUnion_finset_le ..).trans (le_trans ?_
      (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ P.card)) _))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun θ _ => ?_
    have rot := m.transform_rotate (.joint E J₀) (hR θ).1.norm_map
    change LevelTransform _ _ _ (.joint E (wedgeMap (R θ) J₀)) _ _ at rot
    rw [(hR θ).2] at rot
    rw [← rot.vol_image_one]
    exact measure_mono (image_preimage_subset _ _)
  intro x M v y hM hv lit dirs hb target
  obtain ⟨θ, hθ, low⟩ := h (fun (i,j,b) => if b then (y i).2 j else (y i).1 j)
    (fun (i,_,b) => if b then v i else M * v i)
    (by rintro ⟨i,j,⟨⟩⟩; exacts [mul_pos hM (hv i), hv i])
    (by
      rintro ⟨i,j,⟨⟩⟩
      · exact ⟨(norm_le_pi_norm _ j).trans (lit i).q, fun _ he => ((lit i).low _ _ he).1⟩
      · exact ⟨(norm_le_pi_norm _ j).trans (lit i).speed, fun _ he => ((lit i).low _ _ he).2⟩)
    dirs hb
  have rot := (hR θ).1
  refine mem_iUnion₂.mpr ⟨θ, hθ, target _ rot fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [rotatePhase_fst, norm_rotateConfig rot.norm_map]
    exact (lit i).q.trans (mul_le_mul_of_nonneg_right hD (mul_pos hM (hv i)).le)
  · rw [rotatePhase_snd, norm_rotateConfig rot.norm_map]
    exact (lit i).speed.trans (mul_le_mul_of_nonneg_right hD (hv i).le)
  · rintro j _ ⟨e, rfl⟩
    exact ⟨low (i,j,false) e, low (i,j,true) e⟩

/-! ## Sweep readings -/

variable {m : Mass ι}

structure Room (t h R C K M : ℝ) : Prop where
  /-- Tail starts early enough. -/
  before : R ≤ t - h
  /-- Upper position budget from tail speed. -/
  upper : R + C * (t + h) ≤ K * M
  /-- Room to see displacement yield a large position projection. -/
  lower : C * (M / K + R + h) < t - h - R

lemma rooms {a C : ℝ} (ha : 0 < a) (hc : 0 < C) (b : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ M : ℝ, 0 < M →
      ∀ h R, 0 ≤ h → 0 ≤ R → h + R ≤ M / K →
      ∀ t ∈ Icc (a * M) (b * M), Room t h R C K M := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 + C * (b + 1)),
    eventually_gt_atTop ((2*C + 1) / a)] with K hk hu hl
  rintro M hm h R hh hr hs t ⟨ht,ht'⟩
  have low : (2*C + 1) * (M / K) < t := by est [hl,ha,hm,hk,ht]
  have high : 1 * M + C * (b * M + M) ≤ K * M := by est [hu,hm]
  constructor
  · est [low,hc,hs,hh,hr]
  · est [high,hc,ht',hs,hm,hk,hh,hr]
  · est [low,hc,hs]


public lemma Signal.time {s : Side} {C W v t : ℝ} {x : Phase ι d}
    (sig : Signal m s C W v x) (ht : 0 ≤ t) :
    s.time t ∈ (m.vf d).times x :=
  (m.vf d).life_top_iff.mp sig.normal.2.1 t ht

lemma window (s : Side) {h u : ℝ} (hu : u ∈ Icc 0 h) (t : ℝ) :
    ∃ b ∈ Icc (t - h) (t + h), s.time t + u = s.time b := by
  refine ⟨t + s.time u, ?_, by rw [Side.time_add, Side.time_time]⟩
  have lo := hu.1
  have up := hu.2
  cases s <;> constructor <;> simp only [Side.time] <;> est [lo,up]

public lemma Signal.velocity {s : Side} {C W v t h u : ℝ} {x : Phase ι d}
    (sig : Signal m s C W v x) (ht : C * W ≤ t - h) (hu : u ∈ Icc 0 h) :
    ‖((m.vf d).flow (s.time t + u) x).2‖ ≤ C * v := by
  obtain ⟨a, ha, _, tail⟩ := sig.tail
  obtain ⟨b,hb,e⟩ := window s hu t
  rw [e]
  exact (tail b ((ha.2.trans ht).trans hb.1)).1

public lemma grow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (s : Side) {a b M : ℝ}
    (hd : ∀ t ≥ a, HasDerivAt f (f' (s.time t)) (s.time t))
    (hab : a ≤ b) (h : ∀ t, a ≤ t → ‖f' (s.time t)‖ ≤ M) :
    ‖f (s.time b)‖ ≤ ‖f (s.time a)‖ + M * (b - a) := by
  refine (norm_le_norm_add_norm_sub ..).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev]
  have hs (t) : HasDerivAt s.time (s.time 1) t := by
    cases s
    · exact hasDerivAt_id _
    · exact (hasDerivAt_id _).neg
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => ((hd _ ht.1).scomp t (hs t)).hasDerivWithinAt) ?_
    b (right_mem_Icc.mpr hab)
  intro t ht
  rw [norm_smul, show ‖s.time 1‖ = 1 by cases s <;> simp, one_mul]
  exact h t ht.1

lemma positions (hd : d = 2 ∨ d = 3) {x : Phase ι d}
    {s : Side} {t h W C K M u v : ℝ} (hC : 0 < C) (hv : 0 < v)
    (err : (v ^ 3)⁻¹ ≤ h) (sig : Signal m s C W v x)
    (r : Room t h (C * W) C K M) (hu : u ∈ Icc 0 h) :
    let y := (m.vf d).flow (s.time t + u) x
    ‖y.1‖ ≤ K * (M * v) ∧ ∀ i, ∀ e ∈ eyes d, M * v / K ≤ |⟪e, y.1 i⟫| := by
  obtain ⟨a, ha, pa, tail⟩ := sig.tail
  rw [← mul_assoc] at pa
  obtain ⟨b,wb,e⟩ := window s hu t
  rw [e]
  have ab := ha.2.trans (r.before.trans wb.1)
  constructor
  · have bound := grow (f' := fun t => ((m.vf d).flow t x).2) s
      (fun t ht => m.hasDerivAt_flow_fst (sig.time (ha.1.trans ht)))
      ab (fun t ht => (tail t ht).1)
    rw [← mul_assoc K]
    apply bound.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right r.upper hv.le)
    rw [add_mul, mul_right_comm C (t + h)]
    exact add_le_add pa (mul_le_mul_of_nonneg_left ((sub_le_self _ ha.1).trans wb.2)
      (mul_pos hC hv).le)
  intro i e he
  obtain ⟨en, ec⟩ := eye hd he
  have disp := (tail a le_rfl).2 b ab i e en ec
  rw [inner_sub_right] at disp
  by_contra! small
  apply (mul_lt_mul_of_pos_left r.lower hv).not_ge
  apply ((mul_le_mul_of_nonneg_left (sub_le_sub wb.1 ha.2) hv.le).trans disp).trans
  rw [mul_left_comm v C, mul_add v, mul_add v, mul_comm v (C * W)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [mul_comm M v, mul_div_assoc] at small
  refine add_le_add ((abs_sub ..).trans (add_le_add small.le
    ((abs_real_inner_le_norm ..).trans ?_))) ?_
  · rw [en, one_mul]
    exact (norm_le_pi_norm _ _).trans pa
  · apply le_trans _ (mul_le_mul_of_nonneg_left err hv.le)
    rw [pow_succ v 2, mul_inv_rev, mul_inv_cancel_left₀ hv.ne']

lemma half_clear (J : Type) [Finite J] :
    ∃ ε > 0, ∀ h : ℝ, 0 ≤ h → ∀ (bad : J → Set ℝ) (good : Set ℝ),
      (∀ j, volume (bad j) ≤ ENNReal.ofReal (ε * h)) →
      (∀ u ∈ Icc 0 h, (∀ j, u ∉ bad j) → u ∈ good) →
      ENNReal.ofReal (h / 2) ≤ volume good := by
  let := Fintype.ofFinite J
  let a : ℝ := Fintype.card J
  obtain ⟨ε, he, small⟩ : ∃ ε > 0, a * ε < 1 / 2 := by
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    exact eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      ((tendsto_id.const_mul a).eventually_lt_const (by norm_num)))
  refine ⟨ε, he, fun h hh bad good hb hg => ?_⟩
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (h / 2))
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ← sub_zero h, ← Real.volume_Icc, sub_zero]
  have sub : Icc 0 h ⊆ good ∪ ⋃ j, bad j := fun u hu =>
    or_iff_not_imp_right.mpr (fun h => hg u hu (fun j hu => h (mem_iUnion.mpr ⟨j, hu⟩)))
  apply ((measure_mono sub).trans (measure_union_le ..)).trans
  apply add_le_add le_rfl
  apply ((measure_iUnion_fintype_le ..).trans (Finset.sum_le_sum (fun j _ => hb j))).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc, show h / 2 = 1 / 2 * h by ring]
  exact mul_le_mul_of_nonneg_right small.le hh

/-- Many readings simultaneously on at least half of a launch sweep,
given uniform signal estimates. The position bounds hold throughout; for
each velocity probe the fraction of sweep times spoiled can be made smaller
than a fixed tolerance chosen to allow summing over all probes. -/
public theorem readout (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (β : Type) [Finite β] {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (b : ℝ) :
    ∃ K, C ≤ K ∧
    ∀ (M h W : ℝ), 0 < M → 0 ≤ h → 0 ≤ W → h + C * W ≤ M / K →
    ∀ (x : Phase ι d) (s : β → Side) (v t : β → ℝ),
      (∀ j, t j ∈ Icc (a * M) (b * M)) →
      (∀ j, 0 < v j ∧ (v j ^ 3)⁻¹ ≤ h ∧ Signal m (s j) C W (v j) x) →
      ENNReal.ofReal (h / 2) ≤ volume
        {u ∈ Icc 0 h | ∀ j, Lit K M (v j)
          ((m.vf d).flow ((s j).time (t j) + u) x) (eyes d)} := by
  obtain ⟨ε, he, half⟩ := half_clear (β × ι × ↥(eyes d))
  obtain ⟨L, hL, vel⟩ := velocity m d hm hC he
  obtain ⟨K, ck, lk, room⟩ := ((eventually_ge_atTop C).and
    ((eventually_ge_atTop L).and (rooms ha hC b))).exists
  refine ⟨K, ck, fun M h W hM hh hW len x s v t ht sigs => ?_⟩
  have r j := room M hM h _ hh (mul_nonneg hC.le hW) len _ (ht j)
  apply half _ hh (fun (j, i, e) =>
    {u ∈ Icc 0 h |
      |⟪e.1, ((m.vf d).flow ((s j).time (t j) + u) x).2 i⟫| < v j / L})
  · rintro ⟨j, i, e⟩
    obtain ⟨hv, err, sig⟩ := sigs j
    obtain ⟨a, ha, _, tail⟩ := sig.tail
    obtain ⟨en, ec⟩ := eye hd e.2
    exact vel _ x a (fun _ h => sig.time (ha.1.trans h)) _ hv i e en
      (fun b hb => ⟨(tail b hb).1, fun c hc => (tail b hb).2 c hc i e en ec⟩)
      _ _ (ha.2.trans (r j).before) err
  · intro u hu clear
    refine ⟨hu, fun j => ?_⟩
    obtain ⟨hv, err, sig⟩ := sigs j
    obtain ⟨bound, low⟩ := positions hd hC hv err sig (r j) hu
    exact ⟨bound, (sig.velocity (r j).before hu).trans (mul_le_mul_of_nonneg_right ck hv.le),
      fun i e he => ⟨low i e he, (div_le_div_of_nonneg_left hv.le hL lk).trans
        (le_of_not_gt fun bad => clear (j, i, ⟨e, he⟩) ⟨hu, bad⟩)⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
