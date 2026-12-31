module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.ShootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Diagnostics on lifted tracks and visits to the tip

Internal API for emitter assembly. Includes the proof of finite affine length
and the coordinate to geodesic-chart interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology Set
open scoped Matrix Matrix.Norms.Elementwise

namespace Slope

/-- Coordinate and ambient forms of the affine geodesic equation. -/
lemma geoOn_iff [ConnectAPI] {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
    {e : OpenPartialHomeomorph M (V 4)} {x v : ℝ → V 4} {k : V 4 → Mat 4 4}
    (he : IsChart M 3 e)
    (hs : ∀ t ∈ I, (γ t).base ∈ e.source)
    (hg : ∀ t ∈ I, M.IsMetricAt 2 g.mat (γ t).base)
    (hx : ∀ t ∈ I, e (γ t).base = x t)
    (hv : ∀ t ∈ I, jac M (flat 4) e (γ t).base *ᵥ (γ t).vec = v t)
    (hk : ∀ t ∈ I, M.inChart g.mat e =ᶠ[𝓝 (x t)] k) :
    g.GeoOn γ I ↔ Geo k x v I := by
  unfold Lor.GeoOn Geo
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have hm := (hg t ht).inChart he (hs t ht)
  rw [hx t ht] at hm
  rw [ConnectAPI.hasCov_chart_iff ((hg t ht).of_le (by decide)) (he.of_le (by decide)) (hs t ht),
    ConnectAPI.hasCov_flat_iff, Function.comp_apply, hx t ht, hv t ht,
    Coord.christApply_congr (hk t ht), Matrix.mulVec_zero, zero_sub]
  constructor
  · rintro ⟨_, dx, dv⟩
    exact ⟨hm.congr (hk t ht).symm, dx.congr_of_mem (fun _ h => (hx _ h).symm) ht,
      dv.congr_of_mem (fun _ h => (hv _ h).symm) ht⟩
  · rintro ⟨_, dx, dv⟩
    refine ⟨?_, dx.congr_of_mem hx ht, dv.congr_of_mem hv ht⟩
    have hx' : x t ∈ e.target := hx t ht ▸ e.map_source (hs t ht)
    refine ((e.symm.continuousAt hx').comp_continuousWithinAt dx.continuousWithinAt).congr_of_mem
      (fun u hu => ?_) ht
    rw [Function.comp_apply, ← hx u hu, e.left_inv (hs u hu)]

end Slope

/-! ## Diagnostics on lifted tracks -/

namespace Emitter

/-- A tracking orbit lifted to the manifold, using the track's parameter as affine
parameter. The phase-space curve's domain of interest is `[T.param T.t₀, 0)`. -/
structure Lift (p : Profile) (s : Station p) (g : MatField) (massive : Bool) (T : Track)
    {N : Mfd 4} (e : OpenPartialHomeomorph N (V 4))
    (G : Lor N) (U : Set N) (γ : ℝ → Tangent N) : Prop
    extends Tracks p s g massive T, Realizes p e G U g where
  source {t : ℝ} : t ∈ T.dom → (γ (T.param t)).base ∈ e.source
  inU {t : ℝ} : t ∈ T.dom → (γ (T.param t)).base ∈ U
  base {t : ℝ} : t ∈ T.dom → e (γ (T.param t)).base = T.pos t
  vel {t : ℝ} : t ∈ T.dom → (γ (T.param t)).coord N e = T.vel t
  metric {t : ℝ} : t ∈ T.dom → (G.inChart e).mat =ᶠ[𝓝 (T.pos t)] g
  bil {t : ℝ} : t ∈ T.dom → ∀ v w,
    bil (g (T.pos t)) (jac N (flat 4) e (γ (T.param t)).base *ᵥ v)
      (jac N (flat 4) e (γ (T.param t)).base *ᵥ w) =
    bil (G.mat (γ (T.param t)).base) v w
  cont_tail : ∀ᶠ t in atTop, ContinuousAt (fun a => (γ a).base) (T.param t)

class JacobiAPI : Prop where
  jacobiCollapse
    {p : Profile} {s : Station p} {g : MatField} {ρ : ℝ} {massive : Bool} {T : Track}
    {N : Mfd 4} {e : OpenPartialHomeomorph N (V 4)}
    {G : Lor N} {U : Set N} {γ : ℝ → Tangent N} :
    Lift p s g massive T e G U γ → GoodBasic p s g ρ →
    G.JacobiCollapse massive (T.param T.t₀) γ

class WindsAPI : Prop where
  curvature
    {p : Profile} {s : Station p} {g : MatField} {ρ : ℝ} {massive : Bool} {T : Track}
    {N : Mfd 4} {e : OpenPartialHomeomorph N (V 4)}
    {G : Lor N} {U : Set N} {γ : ℝ → Tangent N} {winding : Bool} :
    Lift p s g massive T e G U γ → GoodBasic p s g ρ → s.Curvature winding →
    (∀ B : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), B < t ^ 2 * |G.kretsch (γ t).base|) ∧
    (winding → G.Winds (T.param T.t₀) (fun t => (γ t).base))

end Emitter

/-!
## Visiting the tip

Ih1.2: the station frequency estimate bounds affine length on all null geodesics
to the tip; timelike length uses the chamber length scale directly. Work in
coordinates. We only need the very weak null frequency estimate in `GoodBasic`: the
affine rate drops by a definite factor per (long) period. Transfer by compactness
on fixed windows. No need to pre-select late regimes of individual trajectories.

Also gives the interface `AvoidAPI` on phase measure, and captures the
exceptional rays by integer-slice hits.
-/

namespace Emitter

open Slope

namespace GoodBasic

variable {p : Profile} {s : Station p} {g : MatField} {ρ : ℝ} (h : GoodBasic p s g ρ)
variable [Slope.API] [Slope.AffAPI] [Slope.CompactAPI]

include h

/-- Uniform bounds on a single late step, in rescaled units. -/
theorem window_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : Z, Stays (s.window g n) 0 z p.P p.D →
      0 ≤ b (s.window g n) 0 z →
      aff (s.window g n) 0 z p.P ≤ C ∧ b (s.window g n) 0 z ≤ C ∧
      (b (s.window g n) 0 z = 0 → theta (s.window g n) 0 z p.P ≤ 1 / 2) := by
  obtain ⟨R, -, hbd⟩ := CompactAPI.bound h.compact h.conv h.temporal
  apply bd_ultra
  intro u hC hn
  apply ev_all
  intro z
  refine Ultrafilter.eventually_imp.mpr fun hz =>
    Ultrafilter.eventually_imp.mpr fun hb => ?_
  have hball : ∀ᶠ i in u, z i ∈ Metric.closedBall 0 R := by
    filter_upwards [hn.eventually hbd, hz, hb] with i hi hs hb
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hi 0 left_mem_uIcc _ hs.start hb).1
  obtain ⟨z', -, hlim⟩ := compact_lim (isCompact_closedBall ..) hball
  have stay := stays_of_tendsto h.compact (fun t ht x hx => (h.conv t ht x hx).reindex hn)
    h.temporal hlim (hz.and hb)
  have along := (stay.along h.conv).reindex hn
  have hbLim : Tendsto (fun i => b (s.window g i.2) 0 (z i)) u (𝓝 (b s.g 0 z')) := by
    have hM := (h.conv _ left_mem_uIcc _ stay.start).reindex hn
    have this := (tendsCAt_b (z := z') hM).tendsto_apply (tendsto_const_nhds.prodMk_nhds hlim)
    exact this
  have ha := stay.lives.tendsto_aff along tendsto_const_nhds hlim tendsto_const_nhds
  have bound {f : ℝ × ℕ → ℝ} {x} (hf : Tendsto f u (𝓝 x)) :
      ∀ᶠ i in u, f i ≤ i.1 := by
    obtain ⟨B, hB⟩ := exists_gt x
    filter_upwards [hf.eventually (ge_mem_nhds hB), hC.eventually (eventually_ge_atTop B)]
      with i hi hi'
    exact le_trans hi hi'
  refine (bound ha).and ((bound hbLim).and ?_)
  refine Ultrafilter.eventually_imp.mpr fun hzero => ?_
  have hb0 : b s.g 0 z' = 0 := tendsto_nhds_unique (hbLim.congr' hzero) tendsto_const_nhds
  have ht := stay.lives.tendsto_theta along tendsto_const_nhds hlim tendsto_const_nhds
  exact ht.eventually (ge_mem_nhds (h.freq _ stay hb0))

variable {a : ℝ} {z : Z} (hb : 0 ≤ b g a z) (hz : ∀ t > a, Stays g a z t p.D)
include hb hz

/-- Estimates along a staying ray. `v` is the derivative of `r` at seam times. -/
private theorem seam_estimates :
    let v (n : ℕ) := theta g a z (p.a n)
    let r (n : ℕ) := aff g a z (p.a n)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖r (n + 1) - r n‖ ≤ v n * C ∧
      b g a z * (v n) ^ 2 ≤ s.L n ^ 2 * C ∧
      (b g a z = 0 → v (n + 1) ≤ 1 / 2 * v n) := by
  obtain ⟨C, hC, hbd⟩ := h.window_bounds
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.a_tendsto.eventually (eventually_gt_atTop a), hbd] with n hn hbd
  have hgt := h.a_strict (Nat.lt_succ_self n)
  have h₁ := (hz _ hn).lives
  have h₂ := hz _ (hn.trans hgt)
  let w := flow g a z (p.a n)
  have stay : Stays g (p.a n) w (p.a (n + 1)) p.D :=
    (hz _ hn).symm.trans (by simpa only [w, h₁.flow_back] using h₂)
  have hw : 0 ≤ b g (p.a n) w := by
    dsimp only [w]
    rw [h₁.b_flow]
    exact mul_nonneg hb (sq_nonneg _)
  obtain ⟨ha, hw', hθ⟩ := hbd w ((h.stays_window ..).mpr stay)
    ((h.nonneg_b_window ..).mpr hw)
  rw [Station.window, aff_window (h.scale n).ne', add_zero, ← p.a_succ] at ha
  have hv := (theta_pos g a z (p.a n)).le
  refine ⟨?_, ?_, fun hb0 => ?_⟩
  · rw [h₁.aff_comp h₂.lives, add_sub_cancel_left, Real.norm_of_nonneg
      (mul_nonneg hv (stay.lives.aff_pos hgt).le)]
    exact mul_le_mul_of_nonneg_left ha hv
  · rw [← h₁.b_flow, h.b_window]
    exact mul_le_mul_of_nonneg_left hw' (sq_nonneg _)
  · have hw0 : b (s.window g n) 0 w = 0 := by
      rw [Station.window, Slope.b_window, add_zero]
      dsimp only [w]
      rw [h₁.b_flow, hb0, zero_mul, mul_zero]
    specialize hθ hw0
    rw [Station.window, theta_window (h.scale n).ne', add_zero, ← p.a_succ] at hθ
    rw [h₁.theta_comp h₂.lives, mul_comm (1 / 2)]
    exact mul_le_mul_of_nonneg_left hθ hv

/-- Finite affine length on every staying causal geodesic. -/
theorem finite_aff : ∃ B, ∀ t > a, aff g a z t ≤ B := by
  let v (n : ℕ) := theta g a z (p.a n)
  let r (n : ℕ) := aff g a z (p.a n)
  have hv (n : ℕ) : 0 ≤ v n := (theta_pos ..).le
  obtain ⟨C, hC, hest⟩ := h.seam_estimates hb hz
  have vsum : Summable v := by
    rcases hb.eq_or_lt with h0 | hpos
    · -- Null: geometric ratio.
      apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
      filter_upwards [hest] with n hn
      rw [Real.norm_of_nonneg (hv _), Real.norm_of_nonneg (hv _)]
      exact hn.2.2 h0.symm
    · -- Timelike: bounded by chamber length scale times a constant.
      apply ((h.ratio_L.summable h.ρ_lt).mul_right
        (Real.sqrt (C / b g a z))).of_norm_bounded_eventually_nat
      filter_upwards [hest] with n hn
      rw [Real.norm_of_nonneg (hv _)]
      apply (sq_le_sq₀ (hv n) (mul_nonneg (h.scale n).le (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (div_pos hC hpos).le, ← mul_div_assoc,
        le_div_iff₀' hpos]
      exact hn.2.1
  have rsum : Summable (fun n => r (n + 1) - r n) :=
    (vsum.mul_right C).of_norm_bounded_eventually_nat (hest.mono fun _ hn => hn.1)
  have hr : BddAbove (range r) := by
    have ht := rsum.hasSum.tendsto_sum_nat.add_const (r 0)
    simp only [Finset.sum_range_sub, sub_add_cancel] at ht
    exact ht.bddAbove_range
  obtain ⟨B, hB⟩ := hr
  refine ⟨B, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := (h.a_tendsto.eventually (eventually_gt_atTop t)).exists
  refine le_trans ?_ (hB (mem_range_self n))
  have h₁ := (hz _ ht).lives
  have h₂ := (hz _ (ht.trans hn)).lives
  dsimp only [r]
  rw [h₁.aff_comp h₂]
  exact le_add_of_nonneg_right (mul_pos (theta_pos ..) ((h₁.move h₂).aff_pos hn)).le

end GoodBasic

/-- Coordinate affine geodesic ending at the tip. Use on a tail of the
original parameter interval. -/
structure TipGeo (p : Profile) (g : MatField) (I : Set ℝ) (x v : ℝ → V 4) : Prop where
  ord : I.OrdConnected
  geo : Geo g x v I
  forward : ∀ t ∈ I, 0 < v t 0
  mem : ∀ t ∈ I, sp (x t) ∈ p.D
  tends : Tendsto (fun t => x t 0) (upperEnd I) atTop

/-- Unit tangent corresponding to a timelike slope state on slice `a`. -/
def unitVelocity (g : MatField) (a : ℝ) (z : Z) : V 4 :=
  (Real.sqrt (b g a z))⁻¹ • vec z

namespace TipGeo

variable {p : Profile} {g : MatField} {I : Set ℝ} {x v : ℝ → V 4}
variable (h : TipGeo p g I x v)

include h

theorem hit {t a : ℝ} (ht : t ∈ I) (ha : x t 0 ≤ a) :
    ∃ t' ∈ I, t ≤ t' ∧ x t' 0 = a := by
  have := upperEnd_neBot ⟨t, ht⟩
  obtain ⟨u, hu, htu, hua⟩ := ((upperEnd_mem I).and
    ((upperEnd_ge ht).and (h.tends.eventually (eventually_ge_atTop a)))).exists
  have hc : ContinuousOn (fun s => x s 0) I :=
    fun s hs => continuousWithinAt_pi.mp (h.geo s hs).2.1.continuousWithinAt 0
  obtain ⟨t', ht', ht'a⟩ := intermediate_value_Icc htu
    (hc.mono (h.ord.out ht hu)) ⟨ha, hua⟩
  exact ⟨t', h.ord.out ht hu ht', ht'.1, ht'a⟩

variable [Slope.GeoAPI]

theorem stays {t : ℝ} (ht : t ∈ I) (a : ℝ) (ha : x t 0 < a) :
    Stays g (x t 0) (state (x t) (v t)) a p.D := by
  have H (u) (hu : x t 0 ≤ u) :
      Lives g (x t 0) (state (x t) (v t)) u ∧
      (flow g (x t 0) (state (x t) (v t)) u).1 ∈ p.D := by
    obtain ⟨t', ht', -, rfl⟩ := h.hit ht hu
    have hs := h.ord.uIcc_subset ht ht'
    obtain ⟨hl, he, -⟩ := h.geo.toSlope hs (fun u hu => h.forward u (hs hu))
    exact ⟨hl, he ▸ h.mem t' ht'⟩
  refine ⟨(H a ha.le).1, fun u hu => (H u ?_).2⟩
  rw [uIcc_of_le ha.le] at hu
  exact hu.1

theorem b_state {t : ℝ} (ht : t ∈ I) :
    b g (x t 0) (state (x t) (v t)) =
      -((v t 0)⁻¹ ^ 2 * bil (g (x t)) (v t) (v t)) := by
  rw [b, pos_state, vec_state _ (h.forward t ht).ne', bil_smul_smul]

theorem unit {t : ℝ} (ht : t ∈ I) (hv : bil (g (x t)) (v t) (v t) = -1) :
    0 < b g (x t 0) (state (x t) (v t)) ∧
    unitVelocity g (x t 0) (state (x t) (v t)) = v t := by
  have hpos := h.forward t ht
  rw [unitVelocity, h.b_state ht, hv, mul_neg_one, neg_neg]
  refine ⟨pow_pos (inv_pos.mpr hpos) _, ?_⟩
  rw [Real.sqrt_sq (inv_nonneg.mpr hpos.le), inv_inv, vec_state _ hpos.ne',
    smul_inv_smul₀ hpos.ne']

theorem finite [Slope.API] [Slope.AffAPI] [Slope.CompactAPI] {s : Station p}
    {ρ : ℝ} (hg : GoodBasic p s g ρ) {t : ℝ} (ht : t ∈ I) (hv : bil (g (x t)) (v t) (v t) ≤ 0) :
    BddAbove I := by
  have hb : 0 ≤ b g (x t 0) (state (x t) (v t)) := by
    rw [h.b_state ht]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv)
  obtain ⟨B, hB⟩ := hg.finite_aff hb (h.stays ht)
  have := upperEnd_neBot ⟨t, ht⟩
  refine ⟨B / v t 0 + t, fun u hu => ?_⟩
  obtain ⟨t', ht', hut', hgt⟩ := ((upperEnd_mem I).and
    ((upperEnd_ge hu).and (h.tends.eventually (eventually_gt_atTop (x t 0))))).exists
  apply le_trans hut'
  rw [← sub_le_iff_le_add, le_div_iff₀' (h.forward t ht)]
  have hs := h.ord.uIcc_subset ht ht'
  obtain ⟨-, -, -, he⟩ := h.geo.toSlope hs (fun u hu => h.forward u (hs hu))
  exact he ▸ hB _ hgt

end TipGeo

/-- Bad timelike slope seeds (on a single slice). -/
def badSet (p : Profile) (g : MatField) (a : ℝ) : Set Z :=
  {z | 0 < b g a z ∧ ∀ t > a, Stays g a z t p.D}

class AvoidAPI : Prop where
  measure_zero_bad {p : Profile} {s : Station p} {g : MatField} (h : Good p s g) (a : ℝ) :
    MeasureTheory.volume (badSet p g a) = 0

theorem TipGeo.bad [Slope.GeoAPI] {p : Profile} {g : MatField} {I : Set ℝ} {x v : ℝ → V 4}
    (h : TipGeo p g I x v) (hne : I.Nonempty)
    (hv : ∀ t ∈ I, bil (g (x t)) (v t) (v t) = -1) :
    ∃ᶠ t in upperEnd I, ∃ n : ℕ, ∃ z ∈ badSet p g n,
      pos n z = x t ∧ unitVelocity g n z = v t := by
  intro hevent
  obtain ⟨t, ht, hno⟩ := (eventually_upperEnd hne).mp hevent
  obtain ⟨n, hn⟩ := exists_nat_ge (x t 0)
  obtain ⟨t', ht', hle, he⟩ := h.hit ht hn
  obtain ⟨hp, hv⟩ := h.unit ht' (hv _ ht')
  apply hno t' ht' hle
  refine ⟨n, state (x t') (v t'), ?_⟩
  rw [← he]
  exact ⟨⟨hp, h.stays ht'⟩, pos_state .., hv⟩

theorem contDiffAt_unitVelocity [Slope.API] {p : Profile} {g : MatField} {a : ℝ} {z : Z}
    (hz : z ∈ badSet p g a) : ContDiffAt ℝ 1 (unitVelocity g a) z := by
  obtain ⟨t, ht⟩ := exists_gt a
  have hb2 := contDiffAt_b ((hz.2 t ht).lives.start)
  have hb : ContDiffAt ℝ 1 (b g a) z :=
    (hb2.of_le (by decide)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  exact ((hb.sqrt hz.1.ne').inv (Real.sqrt_pos_of_pos hz.1).ne').smul contDiff_vec.contDiffAt

end Emitter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
