module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Output
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Tracking the generator in the expanding chamber

For the cost of the flight through E, we first want a purely positional
estimate, `Shadow`. Compare Ao1.3. The target horizon generator is set
by an exit condition at the fold. After many blocks, the path is close
to the horizon in radial height by `BriefPast`. Here we show it is close
to the correct generator, by propagating a cone condition backward from
exit.

### Proof idea

A useful cone condition at section `i` is `dist² ≤ Rᵢ y` (angular discrepancy
squared at most a large multiple of height). Here `Rᵢ` are positive, bounded
and can be made as large as needed. By bunching we can propagate this
*backward* through a block, provided the forward height multiplier is
bounded above approximately by the infinitesimal height multiplier, and
angular error at exit has square at most a constant times entering height.
Strict contraction absorbs the error. On the shallow blocks where we do not
assume contraction, we first allow `Rᵢ` to grow to compensate for finite
losses (`weighted`). Uniform smallness of height then gives small angular
discrepancy on the whole itinerary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

open Real Set Filter

section
namespace Discrete

variable {X : Type*} [MetricSpace X]

/-- Dynamics and bunching assumptions used in the comparison.
Block `i` runs from section `i + 1` to section `i`, transporting angles
by `F i` and infinitesimal heights by the multiplier `exp (a i ·)`.
`deep` says that the inverse angular Lipschitz cost multiplied by the
square root of the height multiplier gives strict contraction, in the
range of small angular errors. -/
structure Good (K : Set X) (F : ℕ → X → X) (a : ℕ → X → ℝ) : Prop where
  bound : ∃ C, ∀ i, ∀ x ∈ K, |a i x| ≤ C
  shallow : ∀ i, ∃ C, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ C * dist (F i x) (F i y)
  deep : ∃ r > 0, ∀ᶠ i in atTop, ∀ x ∈ K, ∀ y ∈ K, dist (F i x) (F i y) < r →
    dist x y ^ 2 * exp (a i x) ≤ dist (F i x) (F i y) ^ 2 / 16

variable {K : Set X} {F : ℕ → X → X} {a : ℕ → X → ℝ}

-- Allow finite losses in backwards estimates on an initial segment.

lemma weights (N : ℕ) (L : ℕ → ℝ) (M : ℝ) :
    ∃ R : ℕ → ℝ, Monotone R ∧ (∀ i, M ≤ R i) ∧ (∃ B, ∀ i, R i ≤ B) ∧
      ∀ i < N, L i * R i ≤ R (i + 1) := by
  let A : ℕ → ℝ := Nat.rec M fun i x => max x (L i * x)
  have hm : Monotone A := monotone_nat_of_le_succ fun _ => le_max_left ..
  refine ⟨fun i => A (min i N), fun i j h => hm (min_le_min_right _ h),
    fun i => hm (Nat.zero_le _), ⟨A N, fun i => hm (min_le_right _ _)⟩, ?_⟩
  intro i hi
  dsimp only
  rw [min_eq_left hi.le, min_eq_left hi]
  exact le_max_right ..

lemma Good.weighted (h : Good K F a) {M : ℝ} (hM : 0 ≤ M) :
    ∃ r > 0, ∃ R : ℕ → ℝ, (∀ i, M ≤ R i) ∧ (∃ B, ∀ i, R i ≤ B) ∧
      ∀ i, ∀ p ∈ K, ∀ q ∈ K, dist (F i p) (F i q) < r →
        (8 * R i * exp (a i p)) * dist p q ^ 2 ≤ R (i + 1) * dist (F i p) (F i q) ^ 2 := by
  obtain ⟨r, hr, hd⟩ := h.deep
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  obtain ⟨A, hA⟩ := h.bound
  choose L hL using h.shallow
  obtain ⟨R, hm, hM', hB, hR⟩ := weights N (fun i => 8 * exp A * L i ^ 2) M
  refine ⟨r, hr, R, hM', hB, ?_⟩
  intro i p hp q hq hd'
  have hpR : 0 ≤ R i := hM.trans (hM' _)
  rcases le_or_gt N i with hi | hi
  · calc
      _ = (8 * R i) * (dist p q ^ 2 * exp (a i p)) := by ring
      _ ≤ (8 * R i) * (dist (F i p) (F i q) ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (hN i hi p hp q hq hd') (by positivity)
      _ = (R i / 2) * dist (F i p) (F i q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((half_le_self hpR).trans (hm (Nat.le_succ i))) (sq_nonneg _)
  · calc
      _ ≤ (8 * R i * exp A) * (L i * dist (F i p) (F i q)) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ dist_nonneg (hL i p hp q hq) _)
            (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_of_abs_le (hA i p hp)))
            (by positivity)
      _ = ((8 * exp A * L i ^ 2) * R i) * dist (F i p) (F i q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR i hi) (sq_nonneg _)

lemma small {B D r s : ℝ} (hB : 0 < B) (hD : 0 < D) (hr : 0 < r) (hs : 0 < s) :
    ∃ δ > 0, B * δ < r ∧ D * δ < s := by
  obtain ⟨δ, hδ, hh⟩ := exists_between (show 0 < min (r / B) (s / D) by positivity)
  exact ⟨δ, hδ, (lt_div_iff₀' hB).mp (lt_min_iff.mp hh).1,
    (lt_div_iff₀' hD).mp (lt_min_iff.mp hh).2⟩

-- Cone estimate propagated from the output to the input of a block.

lemma Good.cone (h : Good K F a) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ R : ℕ → ℝ, (∀ i, 0 ≤ R i) ∧ (∀ i, C ≤ R i) ∧
      (∀ i, ∀ p ∈ K, C ≤ R i * exp (a i p)) ∧
      (∀ i, R i * δ ≤ ε^2) ∧
      ∀ i, ∀ p ∈ K, ∀ q ∈ K, ∀ v ≤ δ,
      dist (F i p) (F i q) ^ 2 ≤ (8 * R i * exp (a i p)) * v →
      dist p q ^ 2 ≤ R (i + 1) * v := by
  obtain ⟨A, hA⟩ := h.bound
  let M := max 1 (max C (C / exp (-A)))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨r, hr, R, hlo, ⟨B, hhi⟩, hR⟩ := h.weighted hM.le
  have hpos (i) : 0 < R i := hM.trans_le (hlo i)
  have hB : 0 < B := (hpos 0).trans_le (hhi _)
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ := small (show 0 < 8 * B * exp A by positivity) hB
    (pow_pos hr 2) (pow_pos he 2)
  refine ⟨δ, hδ, R, fun i => (hpos i).le,
    fun i => le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (hlo i)), ?_, ?_, ?_⟩
  · intro i p hp
    calc
      C ≤ R i * exp (-A) :=
        (div_le_iff₀ (exp_pos _)).mp
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (hlo i)))
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (hA i p hp)).1)
        (hpos i).le
  · exact fun _ => (mul_le_mul_of_nonneg_right (hhi _) hδ.le).trans hδ₂.le
  intro i p hp q hq v hv hd
  have hr' := hpos i
  have hw : 0 < 8 * R i * exp (a i p) := by positivity
  have hout : dist (F i p) (F i q) < r := by
    apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    refine hd.trans_lt (lt_of_le_of_lt ?_ hδ₁)
    calc
      _ ≤ (8 * R i * exp (a i p)) * δ := mul_le_mul_of_nonneg_left hv hw.le
      _ ≤ _ := by
        gcongr
        · exact hhi _
        · exact le_of_abs_le (hA i p hp)
  apply le_of_mul_le_mul_left _ hw
  rw [mul_left_comm _ (R (i + 1))]
  exact (hR i p hp q hq hout).trans (mul_le_mul_of_nonneg_left hd (hpos _).le)

lemma sq_triangle (p q r : X) :
    dist p r ^ 2 ≤ 2 * dist p q ^ 2 + 2 * dist q r ^ 2 := by
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle p q r) 2).trans ?_
  linarith only [sq_nonneg (dist p q - dist q r)]

lemma outgoing {R A v η : ℝ} (p q r : X)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hη : η ≤ 1)
    (hp : dist p q ^ 2 ≤ R * exp A * v)
    (hq : dist q r ^ 2 ≤ R * (v * exp (A + η))) :
    dist p r ^ 2 ≤ 8 * R * exp A * v := by
  have he : exp (A + η) ≤ exp A * 3 := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hη).trans exp_one_lt_three.le)
      (exp_pos _).le
  have hq' : dist q r ^ 2 ≤ R * (v * (exp A * 3)) :=
    hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hv) hR)
  linarith only [sq_triangle p q r, hp, hq']

end Discrete
end

/-! ## Transferring bunching from a limiting block map

The discrete comparison hypotheses follow on a compact invariant set
from local C¹ convergence of the angular maps, continuous convergence of
the logarithmic multipliers, and a sufficiently strong bunching inequality
on the limit. This uses **ambient** C¹ convergence near the set, but
bunching on the limit only needs to hold between close points *of* the set.

For compactness arguments we take limits along a fixed free ultrafilter to
avoid bookkeeping with sub-subsequences.
-/

open scoped Topology

section
namespace Discrete

local notation "U" => ((Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ)

lemma free : U ≤ atTop := Ultrafilter.of_le _

lemma large {i : ℕ → ℕ} (h : ∀ n, n ≤ i n) : Tendsto i U atTop :=
  tendsto_atTop_mono h (tendsto_id.mono_left free)

noncomputable def tiny (n : ℕ) : ℝ := 1 / (n + 1)

lemma tiny_pos (n) : 0 < tiny n := by unfold tiny; positivity

lemma close {Y : Type*} [PseudoMetricSpace Y] {x y : ℕ → Y} {p : Y} (h : Tendsto x U (𝓝 p))
    (hd : ∀ n, dist (x n) (y n) < tiny n) : Tendsto y U (𝓝 p) :=
  h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left free))

section Rate

variable {E : Type*} [MetricSpace E] {K : Set E}

lemma limit_point (hK : IsCompact K) {x : ℕ → E} (hx : ∀ n, x n ∈ K) :
    ∃ p ∈ K, Tendsto x U (𝓝[K] p) := by
  have hm : ∀ᶠ n in U, x n ∈ K := .of_forall hx
  obtain ⟨p, hp, hxp⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK
    ((Ultrafilter.of atTop).map x) (le_principal_iff.mpr hm)
  exact ⟨p, hp, tendsto_nhdsWithin_iff.mpr ⟨hxp, hm⟩⟩

variable {a : ℕ → E → ℝ} {a₀ : E → ℝ}
variable (ha : ∀ p ∈ K, Tendsto (fun z => a z.1 z.2) (atTop ×ˢ 𝓝[K] p) (𝓝 (a₀ p)))
include ha

-- Continuous convergence implies continuity of the limit along sequences
-- in the compact set.

lemma rate_limit {x : ℕ → E} {p : E} (hx : ∀ n, x n ∈ K)
    (hp : p ∈ K) (hxp : Tendsto x U (𝓝[K] p)) :
    Tendsto (fun n => a₀ (x n)) U (𝓝 (a₀ p)) := by
  have hm (n) : ∃ i ≥ n, dist (a i (x n)) (a₀ (x n)) < tiny n := by
    have ht : Tendsto (fun i => a i (x n)) atTop (𝓝 (a₀ (x n))) :=
      (ha _ (hx n)).comp (tendsto_id.prodMk
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, .of_forall fun _ => hx n⟩))
    exact ((eventually_ge_atTop n).and (ht.eventually (Metric.ball_mem_nhds _ (tiny_pos n)))).exists
  choose i hi hd using hm
  exact close ((ha _ hp).comp ((large hi).prodMk hxp)) hd

variable (hc : ∀ i, ContinuousOn (a i) K)
include hc

lemma rate_converges (i : ℕ → ℕ) {p} (hp : p ∈ K) :
    ∃ b, ∀ x : ℕ → E, Tendsto x U (𝓝[K] p) →
      Tendsto (fun n => a (i n) (x n)) U (𝓝 b) := by
  rcases ((Ultrafilter.of atTop).map i).le_cofinite_or_eq_pure with hi | ⟨j, hj⟩
  · have hi' : Tendsto i U atTop := hi.trans_eq Nat.cofinite_eq_atTop
    exact ⟨_, fun x hx => (ha _ hp).comp (hi'.prodMk hx)⟩
  · have hi : ∀ᶠ n in U, i n = j := by
      change {j} ∈ (Ultrafilter.of atTop).map i
      simp [hj]
    refine ⟨a j p, fun x hx => ((hc j p hp).tendsto.comp hx).congr' ?_⟩
    filter_upwards [hi] with n hn
    rw [hn]
    rfl

lemma rate_bound (hK : IsCompact K) : ∃ C, ∀ i, ∀ x ∈ K, |a i x| ≤ C := by
  by_contra! hu
  choose i x hx hd using fun n : ℕ => hu n
  obtain ⟨p, hp, hxp⟩ := limit_point hK hx
  obtain ⟨b, hb⟩ := rate_converges ha hc i hp
  have hhigh : ∀ᶠ (n : ℕ) in U, |b| + 1 ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.mono_left free).eventually (eventually_ge_atTop _)
  obtain ⟨n, h₁, h₂⟩ :=
    (hhigh.and ((hb x hxp).abs.eventually (gt_mem_nhds (lt_add_one |b|)))).exists
  exact (h₁.trans_lt (hd n)).not_ge h₂.le

end Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {F : ℕ → E → E} {F₀ : E → E}

variable {a : ℕ → E → ℝ} {a₀ : E → ℝ}

lemma transfer
    (hK : IsCompact K)
    (hF : TendsCOn 1 atTop F F₀ K)
    (hF₀ : InjOn F₀ K)
    (ha : ∀ x ∈ K,
      Tendsto (fun z => a z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (a₀ x)))
    (hb : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
      8 * exp (a₀ x / 2) * dist x y ≤ dist (F₀ x) (F₀ y)) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ K, ∀ y ∈ K, dist (F i x) (F i y) < tiny N →
      4 * exp (a i x / 2) * dist x y ≤ dist (F i x) (F i y) := by
  obtain ⟨δ, hδ, hb⟩ := hb
  by_contra! hu
  choose i hi x hx y hy ht hbad using hu
  -- A violating pair must converge to the same point by limiting injectivity.
  obtain ⟨p, hp, hxp⟩ := limit_point hK hx
  obtain ⟨q, hq, hyq⟩ := limit_point hK hy
  have hx' := (tendsto_nhdsWithin_iff.mp hxp).1
  have hy' := (tendsto_nhdsWithin_iff.mp hyq).1
  have hp' : Tendsto (fun n => F (i n) (y n)) U (𝓝 (F₀ p)) :=
    close ((hF p hp).tendsto.comp ((large hi).prodMk hx')) ht
  have hpq : p = q :=
    hF₀ hp hq (tendsto_nhds_unique hp' ((hF q hq).tendsto.comp ((large hi).prodMk hy')))
  subst q
  -- The slack between 4 and 8 absorbs both the log multiplier error
  -- and a small Lipschitz perturbation of the limiting map.
  let c := exp (a₀ p / 2)
  have hc : 0 < c := exp_pos _
  have ha₁ : Tendsto (fun n => a (i n) (x n)) U (𝓝 (a₀ p)) :=
    (ha p hp).comp ((large hi).prodMk hxp)
  have ha₂ := rate_limit ha hx hp hxp
  have hslack : ∀ᶠ n in U,
      4 * exp (a (i n) (x n) / 2) + c < 8 * exp (a₀ (x n) / 2) :=
    (((ha₁.div_const 2).rexp.const_mul 4).add_const c).eventually_lt
      ((ha₂.div_const 2).rexp.const_mul 8)
      (show 4 * c + c < 8 * c by linarith only [hc])
  have hd : ∀ᶠ n in U, dist (x n) (y n) ≤ δ :=
    (hx'.dist hy').eventually (ge_mem_nhds (by simpa using hδ))
  have hLip := hF.eventually_lipschitzOnWith_sub hK le_rfl (ε := ⟨c, hc.le⟩) hc
  have he : ∀ᶠ n in U, 4 * exp (a (i n) (x n) / 2) * dist (x n) (y n) ≤
      dist (F (i n) (x n)) (F (i n) (y n)) := by
    filter_upwards [(large hi).eventually hLip, hd, hslack]
      with n hL hsmall hsl
    have hdist := hL.dist_le_mul _ (hx n) _ (hy n)
    have e : dist (F₀ (x n)) (F₀ (y n)) ≤
        dist (F (i n) (x n)) (F (i n) (y n)) + c * dist (x n) (y n) := by
      simpa only [Pi.sub_apply, sub_sub_cancel] using!
        dist_sub_sub_le_of_le (le_refl (dist (F (i n) (x n)) (F (i n) (y n)))) hdist
    have hle := hb _ (hx n) _ (hy n) hsmall
    have hle' := (mul_le_mul_of_nonneg_right hsl.le dist_nonneg).trans
      (hle.trans e)
    rwa [add_mul, add_le_add_iff_right] at hle'
  obtain ⟨n, hn⟩ := he.exists
  exact (hbad n).not_ge hn

/-- Sufficient conditions for `Good` (discrete comparison hypotheses).

The estimate in `hb` is a strict limiting bunching margin on the chosen
block length: angular distances do not contract by more than a factor
whose inverse times the square root of the height multiplier is at
most `1/8` (and must expand when the height multiplier is one). Only
close pairs on the compact set are tested.

`hInv` ensures angular coverage and inverse Lipschitz bounds even for
shallow blocks; the limits only control deep blocks. -/
theorem good_of_tends
    (hK : IsCompact K)
    (hF : TendsCOn 1 atTop F F₀ K)
    (hF₀ : InjOn F₀ K)
    (hInv : ∀ i, BijOn (F i) K K ∧
      ∃ G, LeftInvOn G (F i) K ∧ ∀ x ∈ K, ContDiffAt ℝ 1 G x)
    (ha : ∀ x ∈ K,
      Tendsto (fun z => a z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (a₀ x)))
    (hc : ∀ i, ContinuousOn (a i) K)
    (hb : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
      8 * exp (a₀ x / 2) * dist x y ≤ dist (F₀ x) (F₀ y)) :
    Good K F a where
  bound := rate_bound ha hc hK
  shallow := by
    intro i
    obtain ⟨hbj, G, hl, hd⟩ := hInv i
    have hloc : LocallyLipschitzOn K G := by
      intro x hx
      obtain ⟨c, t, ht, hc⟩ := (hd x hx).exists_lipschitzOnWith
      exact ⟨c, t, mem_nhdsWithin_of_mem_nhds ht, hc⟩
    obtain ⟨c, hc⟩ := hloc.exists_lipschitzOnWith_of_compact hK
    refine ⟨c, fun x hx y hy => ?_⟩
    simpa only [hl hx, hl hy] using hc.dist_le_mul _ (hbj.mapsTo hx) _ (hbj.mapsTo hy)
  deep := by
    obtain ⟨N, hN⟩ := transfer hK hF hF₀ ha hb
    refine ⟨tiny N, tiny_pos N, ?_⟩
    filter_upwards [eventually_ge_atTop N] with i hi x hx y hy hsmall
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ = (4 * exp (a i x / 2) * dist x y) ^ 2 := by
        nth_rw 1 [← add_halves (a i x)]
        rw [exp_add]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hN i hi x hx y hy hsmall) _

end Discrete
end

open Graph Graph.HJ SphereField
open scoped ContDiff Matrix.Norms.Elementwise

variable {g : V 4 → Mat 4 4}
local notation "E" => chamber (Iic 0)

lemma split {S : Set (V 4)} {p z : V 4} (h : (Lor.ofSlice g).Causal S p z)
    {t : ℝ} (lo : p 0 ≤ t) (hi : t ≤ z 0) :
    ∃ p' : V 4, p' 0 = t ∧ (Lor.ofSlice g).Causal S p p' ∧
      (Lor.ofSlice g).Causal S p' z := by
  obtain ⟨c, hc, m, rfl, rfl⟩ := h
  have ht : ContinuousOn (fun u => c u 0) (Icc (0 : ℝ) 1) :=
    (continuous_apply 0).comp_continuousOn hc.continuousOn
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one ht ⟨lo, hi⟩
  have l : Icc 0 u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hu.2
  have r : Icc u 1 ⊆ Icc 0 1 := Icc_subset_Icc hu.1 le_rfl
  exact ⟨_, he, (hc.mono l).causal hu.1 (m.mono_left l), (hc.mono r).causal hu.2 (m.mono_left r)⟩

variable {G : Horizon} {t : ℝ} {L : NNReal} {lo : ℝ}

lemma spatial {p : V 4} (hp : p ∈ E)
    (ht : p 0 = t)
    (front : Repair.Front lo L (fun x => G.r (t, x)))
    {a : V 3} (ha : rad a = 1) :
    dist (sp p) (sp (G.pt (t, a))) ≤
      |G.gap p| + (↑L + World.stop) * dist (angle (sp p)) a := by
  have hr : rad (sp p) ≤ World.stop := hp.2.2
  let x := angle (sp p)
  calc
    _ = dist (rad (sp p) • x) (G.r (t, a) • a) := by
      rw [rad_smul_angle]
      simp [RadGraph.pt]
    _ ≤ dist (rad (sp p) • x) (rad (sp p) • a) +
        dist (rad (sp p) • a) (G.r (t, a) • a) := dist_triangle ..
    _ ≤ World.stop * dist x a + (|G.gap p| + L * dist x a) := by
      apply add_le_add
      · rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (rad_nonneg _)]
        exact mul_le_mul_of_nonneg_right hr dist_nonneg
      · rw [dist_eq_norm, ← sub_smul, norm_smul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_rad _).trans ha.le)).trans ?_
        rw [← dist_eq_norm]
        refine (dist_triangle _ (G.r (t, x)) _).trans
          (add_le_add ?_ (front.lip.dist_le_mul _ (rad_angle _) _ ha))
        subst t
        exact le_rfl
    _ = _ := by unfold x; ring

variable [Lor.PathTheory] {F : ℕ → V 3 → V 3} {a : ℕ → V 3 → ℝ} {T : ℝ}

def tube (G : Horizon) (δ : ℝ) : Set (V 4) :=
  {p ∈ E | -G.gap p ∈ Icc 0 δ}

/-- Uniform shadowing of angles, inside a thin tube, assuming a block
estimate. We induct on the number of blocks up to fold, with the cone
condition at the fold as our base case. -/
lemma angle_bound (hT : 0 < T) (good : (Lor.ofSlice g).GoodOn E)
    (temp : (Lor.ofSlice g).TemporalOn (fun p : V 4 => p 0) E)
    (bunched : Discrete.Good {x | rad x = 1} F a)
    (upper : ∃ δ > 0, ∃ C > 0, ∀ (n : ℕ) (p q : V 4),
      p 0 = seam T (n + 1) → q 0 = seam T n →
      (Lor.ofSlice g).Causal (tube G δ) p q →
      -G.gap q ≤ -G.gap p * exp (a n (angle (sp p)) + 1) ∧
      dist (F n (angle (sp p))) (angle (sp q)) ^ 2 ≤ C * -G.gap p)
    (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ n (x : ℕ → V 3), (∀ i, rad (x i) = 1) → (∀ i, F i (x (i + 1)) = x i) →
      ∀ p z : V 4, p 0 = seam T n → z 0 = 0 →
        (Lor.ofSlice g).Causal (tube G δ) p z →
        dist (angle (sp z)) (x 0) ^ 2 ≤ C * -G.gap z →
        dist (angle (sp p)) (x n) ≤ ε := by
  obtain ⟨r, hr, K, -, step⟩ := upper
  obtain ⟨δ, hδ, R, hR, hC, hm, hsmall, cone⟩ := bunched.cone (max C K) he
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro n x hx hF p z hp hz walk hd
  suffices dist (angle (sp p)) (x n) ^ 2 ≤ R n * -G.gap p from
    (sq_le_sq₀ dist_nonneg he.le).mp (this.trans
      ((mul_le_mul_of_nonneg_left (walk.left_mem.2.2.trans (min_le_right ..)) (hR n)).trans
        (hsmall n)))
  induction n generalizing p with
  | zero =>
    have e : p = z := by
      by_contra ne
      have h := (walk.mono (fun _ h => h.1)).temporal_lt good temp ne
      simp [hp, hz, seam] at h
    subst p
    exact hd.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (hC 0)) walk.left_mem.2.1)
  | succ n ih =>
    obtain ⟨q, hq, cut, after⟩ := split walk (t := seam T n)
      (by rw [hp]; linarith only [seam_succ T n, hT]) (by rw [hz]; exact seam_nonpos hT.le n)
    obtain ⟨hy, herr⟩ := step _ _ _ hp hq (cut.mono fun _ h => ⟨h.1, h.2.1,
      h.2.2.trans (min_le_left ..)⟩)
    apply cone n _ (rad_angle _) _ (hx _) _ (cut.left_mem.2.2.trans (min_le_right ..))
    rw [hF]
    have pos := cut.left_mem.2.1
    exact Discrete.outgoing _ _ _ (hR n) pos le_rfl
      (herr.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (hm _ _ (rad_angle _))) pos))
      ((ih _ hq after).trans (mul_le_mul_of_nonneg_left hy (hR n)))

/-- Positional shadowing through deep E blocks. -/
public theorem shadow [BarrierAPI] [Block.API]
    {g₀ : V 4 → Mat 4 4} {m : NSModel} {χ o : ℝ} {k : ℕ} {gate cap : RadGraph}
    (hk : 2 ≤ k)
    (input : Block.Input m g₀ g T χ)
    (model : m.Good T)
    (cd : ContDiff ℝ 1 g) (sliced : ∀ p, Sliced (g p))
    (valid : G.Valid k o T lo L gate cap m g) :
    Shadow g G T := by
  obtain ⟨v, depth, along⟩ := valid.along
  have ho : 0 < o := along.field.zero_mem
  have sub : Iic 0 ⊆ Iio o := fun _ h => lt_of_le_of_lt h ho
  have mem (n : ℕ) := sub (seam_nonpos model.T_pos.le n)
  obtain ⟨a, block⟩ := Block.API.solve model.T_pos ho hk input
    (fun p _ => ⟨sliced p, cd.contDiffAt⟩)
    valid.basic valid.null valid.tends model.field along.field along.tends along.flow
  -- Verify discrete hypotheses by convergence.
  let F := fun n x => (odeC v).flow (seam T (n + 1)) x (seam T n)
  have bunch : Discrete.Good {x | rad x = 1} F a := by
    refine Discrete.good_of_tends (isCompact_rad_eq 1)
      (fun _ => NS.block_tends model.field along.tends)
      ((model.field.bijOn_flow trivial trivial).injOn) ?_
      block.limit block.continuous input.bunch
    intro i
    refine ⟨along.field.bijOn_flow (mem _) (mem _),
      (fun x => (odeC v).flow (seam T i) x (seam T (i + 1))), ?_, ?_⟩
    · intro x hx
      exact (along.field.flow_flow (mem _) (mem _) (mem _) hx).trans (Evolution.flow_self ..)
    · intro x hx
      exact (along.field.cd_flow (mem i) (mem (i + 1)) hx).comp x
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  intro ε he C
  have hL : 0 < (L : ℝ) + World.stop := add_pos_of_nonneg_of_pos L.coe_nonneg World.stop_pos
  have hs : ∀ x ∈ E, Sliced (g x) := fun x _ => sliced x
  have temp := Lor.temporalOn_ofSlice hs
  obtain ⟨δ, hδ, track⟩ := angle_bound model.T_pos
    (Lor.goodOn_ofSlice hs cd.continuous.continuousOn) temp bunch
    (G := G) (block.upper 1 zero_lt_one)
    C (div_pos (half_pos he) hL)
  -- After sufficient time we must be in the thin tube.
  obtain ⟨D, rule⟩ := valid.brief.mono sub 0 self_mem_Iic _ (lt_min hδ (half_pos he))
  refine ⟨D + 1, ?_⟩
  intro q p z n b hb enters duration hp exits hz pre close
  have w : (Lor.ofSlice g).Causal (tube G (min δ (ε / 2))) p z := by
    apply exits.restrict
    intro y py yz
    refine ⟨yz.left_mem, neg_nonneg.mpr ?_, ?_⟩
    · exact valid.null.outflow.causal_nonpos
        (valid.basic.reg.of_le (by exact_mod_cast hk))
        (fun x _ _ => ⟨cd.contDiffAt, .of_forall sliced⟩)
        (fun _ h => sub h.1) yz pre
    · by_contra! h
      have short := rule y q (enters.trans py) yz.left_mem.1 (le_neg.mpr h.le)
      linarith only [py.temporal_le temp, short, duration]
  -- Compare with the target generator and use Lipschitz bounds.
  let x (i : ℕ) := G.flow (seam T i, b)
  have radx (i) : rad (x i) = 1 := valid.basic.rad_flow (mem _) hb
  have step (i) : F i (x (i + 1)) = x i := by
    simp only [x, along.flow]
    exact along.field.flow_φ (mem _) (mem _) hb
  have wx := track n x radx step p z hp hz
    (w.mono fun _ h => ⟨h.1, h.2.1, h.2.2.trans (min_le_left ..)⟩)
    (by simpa [x, seam, valid.basic.zero hb] using close)
  refine (spatial (G := G) exits.left_mem hp (valid.front (mem _)) (radx n)).trans ?_
  have hg : |G.gap p| ≤ ε / 2 := by
    rw [abs_of_nonpos (neg_nonneg.mp w.left_mem.2.1)]
    exact w.left_mem.2.2.trans (min_le_right ..)
  exact (add_le_add hg ((le_div_iff₀' hL).mp wx)).trans (add_halves ε).le

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
