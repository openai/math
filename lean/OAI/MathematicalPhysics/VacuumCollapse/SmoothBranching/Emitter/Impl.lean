module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull

/-!
# Assembly in the singular chamber

Lift coordinate slope results to a spacetime in which the chamber appears.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false
noncomputable section

open Filter Topology Set
open scoped Matrix

variable {p : Profile} {N : Mfd 4} {s : Station p}
  {e : OpenPartialHomeomorph N (V 4)} {G : Lor N} {U : Set N} {g : MatField}

public section

structure Placed (e : OpenPartialHomeomorph N (V 4)) (G : Lor N) (U : Set N)
    (g : MatField) (x : V 4) : Prop where
  regular : G.Regular 2 U
  chart : IsChart N 3 e
  target : x ∈ e.target
  inU : e.symm x ∈ U
  cone : (G.inChart e).cone =ᶠ[𝓝 x] fun y => Cone.ofSlice (g y)
  sliced : Sliced (g x)

theorem Realizes.placed (r : Realizes p e G U g) :
    ∀ᶠ t in atTop, ∀ x ∈ p.D, Placed e G U g (tx t x) := by
  filter_upwards [r.cylinder, r.sliced] with t h hs x hx
  obtain ⟨ht, hU, hc⟩ := h x hx
  exact ⟨r.regular, r.chart, ht, hU, hc, hs x hx⟩

/-- Pair of corresponding states. -/
structure Rel (e : OpenPartialHomeomorph N (V 4)) (G : Lor N) (U : Set N)
    (g : MatField) (w : Tangent N) (x v : V 4) : Prop
    extends Placed e G U g x where
  source : w.base ∈ e.source
  base : e w.base = x
  vel : jac N (flat 4) e w.base *ᵥ w.vec = v

theorem Placed.rel {x : V 4} (h : Placed e G U g x) (v : V 4) :
    Rel e G U g (tangentMap (flat 4) N e.symm ⟨x, v⟩) x v := by
  have hs := e.map_target h.target
  have he := e.right_inv h.target
  refine ⟨h, hs, he, ?_⟩
  have hi := (h.chart.of_le (by decide)).jac_right_inv hs
  rw [he] at hi
  change jac N (flat 4) e (e.symm x) *ᵥ (jac (flat 4) N e.symm x *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

namespace Rel

variable {x v : V 4} {w : Tangent N} (h : Rel e G U g w x v)
include h

theorem mem : w.base ∈ U := by
  have he := e.left_inv h.source
  rw [h.base] at he
  exact he ▸ h.inU

theorem metric : (G.inChart e).mat =ᶠ[𝓝 x] g :=
  h.cone.mono fun _ h => congrArg Cone.g h

theorem chart_one : IsChart N 1 e :=
  h.chart.of_le (by decide)

theorem push_bil (a b : V 4) :
    bil (g x) (jac N (flat 4) e w.base *ᵥ a) (jac N (flat 4) e w.base *ᵥ b) =
    bil (G.mat w.base) a b := by
  rw [← h.metric.self_of_nhds, ← h.base]
  exact (G.isoEmb_chart₁ h.chart_one).bil h.source a b

theorem norm : bil (g x) v v = G.normSq w := by
  rw [← h.vel]
  exact h.push_bil _ _

theorem causal : (Cone.ofSlice (g x)).causal v ↔ G.IsCausal w := by
  have he : (G.inChart e).cone x = Cone.ofSlice (g x) := h.cone.self_of_nhds
  rw [← h.vel, ← he, ← h.base]
  exact (G.isoEmb_chart₁ h.chart_one).causal_iff h.source

theorem causal_ne :
    (bil (g x) v v ≤ 0 ∧ 0 < v 0) ↔ G.IsCausal w ∧ w.vec ≠ 0 := by
  rw [← h.causal]
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨h.sliced.causal_iff.mpr ⟨hn, hp.le⟩, fun hz => ?_⟩
    rw [← h.vel, hz, Matrix.mulVec_zero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · rintro ⟨hc, hw⟩
    refine ⟨hc.1, h.sliced.causal_pos hc (fun hz => hw ?_)⟩
    have hm : jac (flat 4) N e.symm (e w.base) *ᵥ v = 0 := by rw [hz, Matrix.mulVec_zero]
    rwa [← h.vel, Matrix.mulVec_mulVec, h.chart_one.jac_left_inv h.source,
      Matrix.one_mulVec] at hm

end Rel

theorem transfer_geo [ConnectAPI] {γ : ℝ → Tangent N} {x v : ℝ → V 4} {I : Set ℝ}
    (r : Realizes p e G U g)
    (h : ∀ t ∈ I, Rel e G U g (γ t) (x t) (v t)) :
    G.GeoOn γ I ↔ Slope.Geo g x v I :=
  Slope.geoOn_iff r.chart (fun t ht => (h t ht).source)
    (fun t ht => r.regular.isMetricAt (h t ht).mem)
    (fun t ht => (h t ht).base) (fun t ht => (h t ht).vel)
    (fun t ht => (h t ht).metric)

/-! ## Emitters -/

namespace Tracks

variable {massive : Bool} {T : Track} (h : Tracks p s g massive T)
include h

theorem vel_norm {t : ℝ} (ht : t ∈ T.dom) :
    bil (g (T.pos t)) (T.vel t) (T.vel t) = if massive then -1 else 0 := by
  have hne := (h.speed_pos t ht).ne'
  have he := congrArg Neg.neg (h.norm t ht)
  rw [Slope.b, neg_neg] at he
  rw [Track.vel, bil_smul_smul, Track.pos, he]
  split
  · rw [mul_neg, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hne)]
  · rw [neg_zero, mul_zero]

theorem vel_causal {t : ℝ} (ht : t ∈ T.dom) :
    bil (g (T.pos t)) (T.vel t) (T.vel t) ≤ 0 ∧ 0 < T.vel t 0 := by
  constructor
  · rw [h.vel_norm ht]
    split <;> norm_num
  · rw [Track.vel, Pi.smul_apply, smul_eq_mul, Slope.vec, tx_zero, mul_one]
    exact inv_pos.mpr (h.speed_pos t ht)

end Tracks

theorem Tracks.emits [ConnectAPI] [JacobiAPI] [WindsAPI] {ρ : ℝ}
    {massive : Bool} {T : Track} (hT : Tracks p s g massive T)
    (r : Realizes p e G U g) (h : GoodBasic p s g ρ)
    {winding : Bool} (hc : s.Curvature winding)
    (placed : ∀ t ∈ T.dom, ∀ x ∈ p.D, Placed e G U g (tx t x)) :
    ∃ γ, Lift p s g massive T e G U γ ∧
      G.IsEmitter U winding massive (T.param T.t₀) γ ∧
      Tip p e (fun t => (γ t).base) (𝓝[<] 0) ∧ Samples p e γ := by
  obtain ⟨x, v, hgeo, hxv⟩ := hT.geo
  let γ (t : ℝ) := tangentMap (flat 4) N e.symm ⟨x t, v t⟩
  have ht₀ : T.t₀ ∈ T.dom := self_mem_Ici
  have neg := hT.param_neg _ ht₀
  let J := Ioo (T.param T.t₀) 0
  have hsub : J ⊆ T.param '' T.dom := by rw [hT.image]; exact Ioo_subset_Ico_self
  have hr {t} (ht : t ∈ T.dom) : Rel e G U g (γ (T.param t)) (T.pos t) (T.vel t) := by
    dsimp only [γ]
    rw [(hxv t ht).1, (hxv t ht).2]
    exact (placed t ht _ (hT.mem t ht)).rel _
  have geo : G.GeoOn γ J := by
    refine ((transfer_geo r ?_).mpr hgeo).mono hsub
    rintro _ ⟨t, ht, rfl⟩
    rw [(hxv t ht).1, (hxv t ht).2]
    exact hr ht
  have hlift : Lift p s g massive T e G U γ := {
    toTracks := hT
    toRealizes := r
    source := fun ht => (hr ht).source
    inU := fun ht => (hr ht).mem
    base := fun ht => (hr ht).base
    vel := fun ht => (hr ht).vel
    metric := fun ht => (hr ht).metric
    bil := fun ht => (hr ht).push_bil
    cont_tail := by
      filter_upwards [hT.limit.eventually (Ioo_mem_nhdsLT neg)] with t ht
      exact (geo.hasVelWithinAt ht).1.continuousAt (isOpen_Ioo.mem_nhds ht)
  }
  obtain ⟨hk, hw⟩ := WindsAPI.curvature hlift h hc
  have hall (u) (hu : u ∈ J) : (γ u).base ∈ U ∧
      (G.IsCausal (γ u) ∧ (γ u).vec ≠ 0) ∧
      G.normSq (γ u) = if massive then -1 else 0 := by
    obtain ⟨t, ht, rfl⟩ := hsub hu
    exact ⟨(hr ht).mem, (hr ht).causal_ne.mp (hT.vel_causal ht),
      (hr ht).norm.symm.trans (hT.vel_norm ht)⟩
  refine ⟨γ, hlift, ⟨neg, geo, fun u hu => (hall u hu).1, fun u hu => (hall u hu).2.1.1,
    fun u hu => (hall u hu).2.1.2, fun u hu => (hall u hu).2.2,
    JacobiAPI.jacobiCollapse hlift h, hk, hw⟩, ?_, ?_⟩
  · rw [← hT.map]
    refine ⟨eventually_map.mpr ?_, tendsto_map'_iff.mpr ?_⟩
    · filter_upwards [eventually_ge_atTop T.t₀] with t ht
      refine ⟨(hr ht).source, ?_⟩
      rw [(hr ht).base, Track.pos, Slope.pos, sp_tx]
      exact hT.mem _ ht
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop T.t₀] with t ht
      change t = e (γ (T.param t)).base 0
      rw [(hr ht).base]
      rfl
  · refine ⟨T.param ∘ p.a, fun n => (T.η (p.a n)).1,
      hT.limit.comp h.a_tendsto, hT.log_div h, ?_, ?_⟩
    · rw [← h.pos]
      exact hT.track_seam.fst_nhds
    · filter_upwards [h.a_tendsto.eventually (eventually_ge_atTop T.t₀)] with n hn
      refine ⟨hT.mem _ hn, ?_⟩
      have he := e.left_inv (hr hn).source
      rw [(hr hn).base] at he
      exact he.symm

theorem emit_track [ConnectAPI] [ShootAPI] [JacobiAPI] [WindsAPI]
    (r : Realizes p e G U g) (h : Good p s g)
    {winding : Bool} (hc : s.Curvature winding) (massive : Bool) :
    ∃ T γ, Lift p s g massive T e G U γ ∧
      G.IsEmitter U winding massive (T.param T.t₀) γ ∧
      Tip p e (fun t => (γ t).base) (𝓝[<] 0) ∧ Samples p e γ := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp r.placed
  obtain ⟨T, hT, hlate⟩ := ShootAPI.exists_tracks h.toGoodBasic massive b
  exact ⟨T, hT.emits r h.toGoodBasic hc (fun t ht => hb t (hlate.trans ht))⟩

/-! ## All visitors -/

theorem to_tipGeo [ConnectAPI] (r : Realizes p e G U g) {I : Set ℝ} {γ : ℝ → Tangent N}
    (hne : I.Nonempty) (ho : I.OrdConnected) (hgeo : G.GeoOn γ I)
    (hc : ∀ t ∈ I, (G.cone (γ t).base).Good → G.IsCausal (γ t) ∧ (γ t).vec ≠ 0)
    (htip : Tip p e (fun t => (γ t).base) (upperEnd I)) :
    ∃ a ∈ I, ∃ x v, TipGeo p g (I ∩ Ici a) x v ∧
      ∀ t ∈ I ∩ Ici a, Rel e G U g (γ t) (x t) (v t) := by
  let x t := e (γ t).base
  let v t := (γ t).coord N e
  have hev : ∀ᶠ t in upperEnd I, sp (x t) ∈ p.D ∧ Rel e G U g (γ t) (x t) (v t) := by
    filter_upwards [htip.1, htip.2.eventually r.placed] with t ht h
    have hp := h _ ht.2
    rw [tx_sp] at hp
    exact ⟨ht.2, hp, ht.1, rfl, rfl⟩
  obtain ⟨a, ha, he⟩ := (eventually_upperEnd hne).mp hev
  have hr (t) (ht : t ∈ I ∩ Ici a) := (he t ht.1 ht.2).2
  refine ⟨a, ha, x, v, ?_, hr⟩
  refine ⟨ho.inter ordConnected_Ici,
    (transfer_geo r hr).mp (hgeo.mono inter_subset_left), ?_,
    fun t ht => (he t ht.1 ht.2).1, ?_⟩
  · intro t ht
    exact ((hr t ht).causal_ne.mpr
      (hc t ht.1 (r.regular.good _ (hr t ht).mem))).2
  · rw [upperEnd_inter_Ici ha]
    exact htip.2

theorem GoodBasic.finite [ConnectAPI] [Slope.API] [Slope.CompactAPI] [Slope.AffAPI]
    [Slope.GeoAPI] {ρ : ℝ}
    (h : GoodBasic p s g ρ) (r : Realizes p e G U g) {I : Set ℝ} {γ : ℝ → Tangent N}
    (ho : I.OrdConnected) (hgeo : G.GeoOn γ I)
    (hcau : ∀ t ∈ I, G.IsCausal (γ t)) (hn : ∀ t ∈ I, (γ t).vec ≠ 0)
    (htip : Tip p e (fun t => (γ t).base) (upperEnd I)) : BddAbove I := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact bddAbove_empty
  obtain ⟨a, ha, x, v, ht, hr⟩ := to_tipGeo r hne ho hgeo
    (fun t ht _ => ⟨hcau t ht, hn t ht⟩) htip
  have ha' : a ∈ I ∩ Ici a := ⟨ha, self_mem_Ici⟩
  have hn' : bil (g (x a)) (v a) (v a) ≤ 0 := by
    rw [(hr a ha').norm]
    exact (hcau a ha).1
  obtain ⟨B, hB⟩ := ht.finite h ha' hn'
  refine ⟨B, fun t ht => ?_⟩
  exact (le_total t a).elim (fun hle => hle.trans (hB ha')) (fun hle => hB ⟨ht, hle⟩)

end

/-- Image of the exceptional slope sets in tangent chart coordinates. -/
def wall (p : Profile) (g : MatField) : Set (V (4 + 4)) :=
  ⋃ n : ℕ,
    (fun z => vprod 4 4 (Slope.pos n z, unitVelocity g n z)) '' badSet p g n

theorem wall_null [Slope.API] [AvoidAPI] (h : Good p s g) :
    HNull 6 (wall p g) := by
  unfold wall
  refine HNull.iUnion fun n => ?_
  have hn : HNull 6 (badSet p g n) :=
    null_flat_prod_flat.mp
      (null_flat_prod_flat_volume.mpr (AvoidAPI.measure_zero_bad h n))
  apply hn.image
  intro z hz
  have hpos : ContDiff ℝ 1 (Slope.pos n) :=
    Slope.contDiff_pos.comp (contDiff_const.prodMk contDiff_id)
  have huv := contDiffAt_unitVelocity hz
  exact (((vprod 4 4).contDiff.contDiffAt.comp z
    (hpos.contDiffAt.prodMk huv)).differentiableAt (by decide)).differentiableWithinAt

public theorem makeAPI [ConnectAPI] [Slope.API] [Slope.CompactAPI] [Slope.AffAPI] [Slope.GeoAPI]
    [ShootAPI] [AvoidAPI] [JacobiAPI] [WindsAPI] : API := by
  constructor
  rintro p N e G U g winding ⟨s, h, hc⟩ r
  refine ⟨h.period, h.d_pos, ?_, ?_, ?_⟩
  · intro massive
    obtain ⟨_, γ, _, hγ⟩ := emit_track r h hc massive
    exact ⟨_, γ, hγ⟩
  · -- Finite length
    intro I γ _ ho hgeo hcau hn htip
    exact h.finite r ho hgeo hcau hn htip
  · -- Phase avoidance
    intro hreg
    have he : IsChart N 1 e := r.chart.of_le (by decide)
    let f := he.lift
    refine ⟨f.symm '' (wall p g ∩ f.target), ?_, ?_⟩
    · have hf : IsChart (N.TM hreg) 2 f := he.isChart_lift hreg r.chart
      exact ((null_flat.mpr (wall_null h)).mono inter_subset_left).image
        (hf.symm_cdOn.mono inter_subset_right) (by decide)
    · intro I γ hne _ ho hgeo hu htip
      obtain ⟨a, ha, x, v, ht, hr⟩ := to_tipGeo r hne ho hgeo
        (fun t ht hg =>
          ⟨hg.causal_of_time (hu t ht).1, hg.ne_zero (hu t ht).1⟩) htip
      rw [← upperEnd_inter_Ici ha]
      have hb := ht.bad ⟨a, ha, self_mem_Ici⟩ (fun t ht => (hr t ht).norm.trans (hu t ht.1).2)
      refine (hb.and_eventually (upperEnd_mem _)).mono ?_
      rintro t ⟨⟨n, z, hz, hx, hv⟩, ht⟩
      have hs : γ t ∈ f.source := (hr t ht).source
      refine ⟨_, ⟨?_, f.map_source hs⟩, f.left_inv hs⟩
      unfold wall
      refine mem_iUnion.mpr ⟨n, z, hz, ?_⟩
      dsimp only
      rw [hx, hv, ← (hr t ht).base, ← (hr t ht).vel]
      rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
