module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GlobalW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREchoes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Interval

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyST
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature

-- end internal

/-!
# Diamond growth and the invariant

The chapter “Curvature in causal diamonds.”

* First two core benchmarks: max curvature in the diamond grows as
  `exp (4 * (c*τ))` for upper vertex in the core at time τ (upper bound
  with any fixed lower vertex; also lower bound for some fixed choice).
* Thus an upper bound for the invariant from the null emitter, and
  a lower bound from a redshift estimate that holds even for the
  other singular rays. The two bounds are in `W_bounds`.
* Finally invariance under homothety.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

section
namespace Global

open Set Filter Topology

variable {S : ST}
variable {base : Set S} {P : CollapsePatch S} {es : Emitters S} {c κ κ' : ℝ}

-- begin internal

/-- Upper bound. For a fixed lower vertex `p`, curvature above `p` and
up to the Cauchy surface is bounded. Every other point in the past of
a core event stays in the core at no later interior time. -/
theorem benchmarkUpper
    (reg : S.Regular 1) (ho : S.Open) (sc : S.SC) (cont : ContinuousOn S.kretsch S.pts)
    (hbase : S.Cauchy base) (hc : 0 ≤ c)
    (roots : P.Rooted base) (echoes : P.Echoes base es c κ κ') :
    ∀ p ∈ S.pts, ∃ D > 0, ∀ y τ, P.Located y τ →
      ∀ z ∈ S.pts, S.Le p z → S.Le z y →
        |S.kretsch z| ≤ D * Real.exp (4 * (c * τ)) := by
  obtain ⟨A, hA, upper⟩ := echoes.upper
  intro p hp
  have compact := hbase.compact_trunc_future reg ho sc (singleton_subset_iff.mpr hp)
    isCompact_singleton
  obtain ⟨B, bound⟩ := compact.bddAbove_image (cont.abs.mono fun _ h => ST.J_subset h.1)
  have hpos : 0 < max A B := hA.trans_le (le_max_left _ _)
  refine ⟨max A B, hpos, ?_⟩
  intro y τ hτ z hz hpz hzy
  rw [← hbase.union reg ho sc] at hz
  rcases hz with hz | hz
  · obtain ⟨σ, hστ, hσ⟩ := roots.down hz hzy hτ
    refine ((le_add_of_nonneg_left zero_le_one).trans (upper z σ hσ)).trans ?_
    refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le hpos.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hστ hc) (by norm_num))
  · have hb : |S.kretsch z| ≤ B :=
      bound (mem_image_of_mem _ (show z ∈ _ from ⟨⟨p, rfl, hpz⟩, hz⟩))
    refine hb.trans ((le_max_right A B).trans ?_)
    exact le_mul_of_one_le_right hpos.le
      (Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg hc hτ.1)))

/-- Lower bound. A curvature peak precedes a whole core slice;
choose one fixed peak as lower vertex. For all late core events there
is another sufficiently strong peak between this vertex and the event. -/
theorem benchmarkLower
    (roots : P.Rooted base) (echoes : P.Echoes base es c κ κ') :
    ∃ p ∈ S.pts, ∃ D > 0, ∀ᶠ τ in atTop, ∀ y, P.Located y τ →
      ∃ z ∈ S.pts, S.Le p z ∧ S.Le z y ∧ D * Real.exp (4 * (c * τ)) ≤ |S.kretsch z| := by
  obtain ⟨D, hD, peaks⟩ := echoes.peak
  replace peaks : ∀ T : ℝ, ∀ᶠ τ in atTop,
      ∃ σ ≥ T, ∃ p ∈ S.pts, P.Located p σ ∧
        D * Real.exp (4 * (c * τ)) ≤ |S.kretsch p| ∧
        ∀ y v, P.Located y v → τ ≤ v → S.Le p y := by
    intro T
    filter_upwards [peaks T] with τ hτ
    obtain ⟨σ, hσ, hσ0, x, hx, big, t, ht, cut⟩ := hτ
    have hp : P.Located (P.place (X.cons σ x)) σ := ⟨hσ0, x, hx, rfl⟩
    refine ⟨σ, hσ, _, ST.J_subset (roots.above hp), hp, big, fun y v hy hτv => ?_⟩
    obtain ⟨_, ⟨_, z, hz, rfl⟩, hzy⟩ :=
      roots.earlier hy ⟨hσ0.trans ht.1, ht.2.trans hτv⟩
    exact (cut z hz).1.trans hzy

  obtain ⟨τ₀, _, _, p, hp, _, _, send⟩ := (peaks 0).exists
  refine ⟨p, hp, D, hD, ?_⟩
  filter_upwards [peaks τ₀] with τ h
  intro y hy
  obtain ⟨σ, hσ, z, hz, loc, big, send'⟩ := h
  exact ⟨z, hz, send z σ loc hσ, send' y τ hy le_rfl, big⟩

theorem sub_tendsto (b : ℝ) :
    Tendsto (fun ρ => b - ρ) (𝓝[>] (0 : ℝ)) (𝓝[<] b) := by
  have ht : ContinuousAt (fun ρ => b - ρ) 0 :=
    continuousAt_const.sub continuousAt_id
  rw [ContinuousAt, sub_zero] at ht
  exact tendsto_nhdsWithin_iff.mpr
    ⟨ht.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => sub_lt_self b h⟩

-- end internal

/-- Upper bound along the null emitter; it is itself a singular ray. -/
public theorem emitter_bound
    (hs : S.Regular 2) (ho : S.Open) (sc : SecondCountableTopology S.pts)
    (hbase : S.Cauchy base)
    (hc : 0 ≤ c) (hk : κ' < 2)
    (roots : P.Rooted base) (echoes : P.Echoes base es c κ κ') :
    S.SingularRay 0 es.ray.life es.ray.x es.ray.v ∧
    S.DiamondBound es.ray.life es.ray.x (exponent κ') := /-impl-/ by
  have reg : S.Regular 1 := hs.of_le (by decide)
  have h := echoes.good.ray
  constructor
  · refine ⟨h.life, h.geodesic.mono Ioo_subset_Ico_self, ?_,
      fun R => (h.high R).mono fun _ hr => hr.trans_le (le_abs_self _)⟩
    intro t ht
    have ht' : t ∈ es.ray.interval := Ioo_subset_Ico_self ht
    have hx := h.geodesic.maps ht'
    exact ⟨(h.norm t ht').trans neg_zero,
      (reg.oriented _ hx).dot_pos (h.future t ht') (h.nonzero t ht')⟩
  intro p hp
  obtain ⟨C, hC, rayUpper⟩ := echoes.rayUpper
  obtain ⟨D, hD, bound⟩ :=
    benchmarkUpper reg ho sc hs.continuousOn_kretsch hbase hc roots echoes p hp
  refine ⟨D * C ^ exponent κ', ?_⟩
  filter_upwards [Ico_mem_nhdsLT h.life, rayUpper] with t ht time
  intro z hz hpz hzy
  apply (bound _ _ (h.located t ht) z hz hpz hzy).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (curvature_upper_of_clock hk hC.le (sub_pos.mpr ht.2) time) hD.le

/-- Lower bound along any ray, using a clock estimate. -/
public theorem clock_bound (roots : P.Rooted base) (echoes : P.Echoes base es c κ κ')
    {d b : ℝ} {x : ℝ → S} (hg : S.DiamondBound b x d)
    {r : ℝ} (hr : r < 2)
    (clock : ∃ C > 0, ∀ T : ℝ, ∀ᶠ t in 𝓝[<] b,
      ∃ τ ≥ T, P.Located (x t) τ ∧ C * Real.exp (-(2 - r) * (c * τ)) ≤ b - t) :
    exponent r ≤ d := /-impl-/ by
  obtain ⟨C, hC, time⟩ := clock
  obtain ⟨p, hp, D, hD, bound⟩ := benchmarkLower roots echoes
  obtain ⟨T, boundT⟩ := eventually_atTop.mp bound
  obtain ⟨A, hA⟩ := hg p hp
  refine exponent_le_of_growth (C := A) (c := D * C ^ exponent r)
    (mul_pos hD (Real.rpow_pos_of_pos hC _)) ?_
  filter_upwards [self_mem_nhdsWithin,
    (sub_tendsto b).eventually ((time T).and hA)] with ρ hρ ht
  obtain ⟨⟨τ, hτT, hcore, htime⟩, growth⟩ := ht
  obtain ⟨z, hz, hpz, hzy, hbig⟩ := boundT τ hτT _ hcore
  have hzsmall := growth z hz hpz hzy
  rw [sub_sub_cancel] at htime hzsmall
  refine le_trans ?_ (hbig.trans hzsmall)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (curvature_lower_of_clock hr hC.le hρ htime) hD.le

/-- The two bounds for the diamond invariant. -/
public theorem W_bounds
    (hs : S.Regular 2) (ho : S.Open) (sc : SecondCountableTopology S.pts)
    (hbase : S.Cauchy base)
    (hc : 0 ≤ c) (hk : κ < 2) (hk' : κ' < 2)
    (roots : P.Rooted base) (echoes : P.Echoes base es c κ κ')
    (escape : ∀ a b x v, S.SingularRay a b x v → P.ToTip x (Ioo a b)) :
    S.diamondPowers.Nonempty ∧ S.W ∈ Icc (exponent κ) (exponent κ') := /-impl-/ by
  obtain ⟨ray, power⟩ := emitter_bound hs ho sc hbase hc hk' roots echoes
  have upper : exponent κ' ∈ S.diamondPowers :=
    ⟨(exponent_pos hk').le, _, _, _, _, ray, power⟩
  have lower : ∀ d ∈ S.diamondPowers, exponent κ ≤ d := by
    rintro d ⟨_, a, b, x, v, h, hg⟩
    refine clock_bound roots echoes hg hk ?_
    exact echoes.lower h.order h.geodesic h.lightlike (escape a b x v h)
  exact ⟨⟨_, upper⟩, le_csInf ⟨_, upper⟩ lower,
    csInf_le ⟨_, fun _ hd => lower _ hd⟩ upper⟩

end Global
end

/-! ## Invariance -/

namespace ST.Homothety

open Set Filter Topology

variable {S T : ST} {c : ℝ} {f : S → T} {p q : S}

-- begin internal

theorem reflectLe (hf : S.Homothety T c f)
    (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) (hq : q ∈ S.pts) (h : T.Le (f p) (f q)) :
    S.Le p q := by
  have himage : f '' (S.scale c).pts = T.pts :=
    Subset.antisymm hf.emb.emb.maps.image_subset hf.onto
  have reg := hs.scale hf.pos
  have hl := (hf.emb.coneEmb reg ht).leIn reg ht Subset.rfl hp hq
  rw [himage] at hl
  obtain ⟨x, hx, hm, h₀, h₁⟩ := hl.mp h
  refine ⟨x, ⟨hx.maps, hx.cont, ?_⟩, hm, h₀, h₁⟩
  intro t ht g hg
  exact hx.test t ht g ⟨hg.reg, fun v hv => hg.pos v ((future_scale hf.pos).mp hv)⟩

-- end internal

/-- Carry both the singular ray and the diamond bound with it. -/
public theorem map_ray (hf : S.Homothety T c f)
    (hs : S.Regular 2) (ht : T.Regular 2)
    {a b : ℝ} {x : ℝ → S} {v : ℝ → X 4} (hr : S.SingularRay a b x v) :
    (∃ w, T.SingularRay a b (f ∘ x) w) ∧
    (∀ d, S.DiamondBound b x d → T.DiamondBound b (f ∘ x) d) := /-impl-/ by
  have hs' : S.Regular 1 := hs.of_le (by decide)
  have ht' : T.Regular 1 := ht.of_le (by decide)
  have hc := pow_pos (inv_pos.mpr hf.pos) 4
  have hK {z} (hz : z ∈ S.pts) :
      |T.kretsch (f z)| = c⁻¹ ^ 4 * |S.kretsch z| := by
    rw [hf.kretsch_eq hs ht hz, abs_mul, abs_of_pos hc]
  have hev := Ioo_mem_nhdsLT hr.order
  refine ⟨⟨_, hr.order, hr.geodesic.homothety hs' ht' hf, ?_, ?_⟩, ?_⟩
  · exact fun t h => hf.lightlike hs ht (hr.geodesic.maps h) (hr.lightlike t h)
  · intro R
    refine ((hr.curvature (R / c⁻¹ ^ 4)).and_eventually hev).mono ?_
    rintro t ⟨hk, h⟩
    rw [Function.comp_apply, hK (hr.geodesic.maps h)]
    exact (div_lt_iff₀' hc).mp hk
  intro d hb q hq
  obtain ⟨p, hp, rfl⟩ := hf.onto hq
  obtain ⟨C, bound⟩ := hb p hp
  refine ⟨c⁻¹ ^ 4 * C, ?_⟩
  filter_upwards [hev, bound] with t h hb
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hf.onto hz
  intro hpy hyx
  rw [hK hy, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb y hy (hf.reflectLe hs' ht' hp hy hpy)
      (hf.reflectLe hs' ht' hy (hr.geodesic.maps h) hyx)) hc.le

-- begin internal

theorem map_diamondPowers (hf : S.Homothety T c f)
    (hs : S.Regular 2) (ht : T.Regular 2) :
    S.diamondPowers ⊆ T.diamondPowers := by
  rintro d ⟨hd, a, b, x, v, hr, hb⟩
  obtain ⟨⟨w, h⟩, bound⟩ := hf.map_ray hs ht hr
  exact ⟨hd, a, b, _, w, h, bound d hb⟩

theorem diamondPowers_eq (hf : S.Homothety T c f)
    (hs : S.Regular 2) (ht : T.Regular 2) :
    S.diamondPowers = T.diamondPowers := by
  refine Subset.antisymm (hf.map_diamondPowers hs ht) fun d hd => ?_
  have : Nonempty (S.scale c) := by
    obtain ⟨_, a, b, x, v, hr, -⟩ := hd
    obtain ⟨_, h⟩ := nonempty_Ioo.mpr hr.order
    obtain ⟨p, _⟩ := hf.onto (hr.geodesic.maps h)
    exact ⟨p⟩
  have inv := hf.inverse (hs.of_le (by decide)) (ht.of_le (by decide))
    hf.emb.emb.inj.leftInvOn_invFunOn
  exact inv.map_diamondPowers ht hs hd

-- end internal

/-- Invariance. -/
public theorem W_eq (hf : S.Homothety T c f)
    (hs : S.Regular 2) (ht : T.Regular 2) :
    S.W = T.W := /-impl-/
  congrArg sInf (hf.diamondPowers_eq hs ht)

end ST.Homothety

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
