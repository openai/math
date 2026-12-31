module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingChanging
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingFill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Dressing

/-!
# Pre-stabilization nudges

Use the equipped desks and the tuning chart to supply calibration-preserving
nudges, including off-box marker freedom (Hj1). `BackAPI` handles closure of
rank and site properties through the tuning.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal _root_.Set _root_.Filter SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env}

/-! ## Return after tuning -/

variable {d : Desk e.θ} {x : Hy Feed} {y : Hy (Volts d.B)} {t : Hy (Shot e.θ d.n d.B)}
  {laser : Bool}

omit [SiteCore] [SiteData] [Tracks] in
public lemma cold (f : d.Flow x y t) (hx : Ev x.Cold) : Ev t.Cold :=
  (f.cast.and hx).mono fun h => h.1.cold h.2

variable [Gear.Climate] [BackAPI]

public lemma back (s : Fitted e laser d.base) (g : d.plant = d.base.graft)
    (f : d.Flow x y t) (hx : Ev x.Cold) :
    Return e laser d.base t.toConsole :=
  s.back f.close f.air (g ▸ f.site) (cold f hx)

public lemma fitted (s : Fitted e laser d.base) (g : d.plant = d.base.graft)
    (f : d.Flow x y t) (hx : Ev x.Cold) (hy : Ev (y = 0)) :
    Ev (Fitted e laser t.toConsole) := by
  apply (back s g f hx).fitted
  filter_upwards [f.cast, f.read, hy] with _ c r h
  rw [c.board]
  exact congrFun (r.trans h)

variable [DeskService]

/-! ## Pre-stabilization nudges -/

omit [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Gear.Climate] [BackAPI] [DeskService] in
lemma from_cube {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k n : ℕ} {u : ℝ → F} {v : Hy (ℝ → F)}
    (hn : n + 1 ≤ k) (hu : (Gauge.ofNorm.cube k univ).mem u)
    (h : v - u ≺₀g[Gauge.ofNorm.cube k univ] 1) (x : ℝ) :
    TendsCAt n uf @v u x := by
  obtain ⟨c, hc⟩ := hu
  have hcd := (Ground.cube_contDiffOn (Gauge.cube_of_le hc hn)
    isOpen_univ).contDiffAt (x := x) univ_mem
  have hb := (Gauge.ofNorm_valid.cube k univ).evValid.little_one.mp h
  suffices ht : TendsCAt n uf (fun _ => v - u) 0 x by
    simpa using ht.add hcd.tendsCAt
  apply TendsCAt.of_tendsto_jnorm
  · filter_upwards [tendsto_fst.eventually (hb 1 one_pos)] with _ hz
    exact (Ground.cube_contDiffOn (Gauge.cube_of_le hz hn) isOpen_univ).contDiffAt univ_mem
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [tendsto_fst.eventually (hb _ (half_pos he))] with _ hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    exact (Ground.cube_jnorm (Gauge.cube_of_le hz hn) isOpen_univ trivial).trans_lt (half_lt_self he)

variable [Stage] [StoryAPI] [LatchAPI]

open scoped Matrix.Norms.Elementwise in
omit [DeskService] in
lemma nudge (h : Fitted e false d.base) (g : d.plant = d.base.graft)
    (c : Hy Recipe)
    (f : d.Flow (d.base.center c) 0 t) (hc : d.base.Cold)
    (hb : Ev (Page.Built e.θ t.tape)) :
    Port.Nudge e d.base.toShow t.toShow := by
  have hx : Ev (d.base.center c).Cold := .of_forall hc
  have b := back h g f hx
  have fit := fitted h g f hx (.of_forall rfl)
  have play := h.latch.deck.duet.play
  refine ⟨(fit.and hb).mono (fun z => z.1.bare.rendered z.2), b.limit, b.strong,
    b.dirty.mono (fun z => z.subset), ?_, ?_, ?_, ?_⟩
  · filter_upwards [f.cast] with _ k
    rw [Take.setup, k.scene]
    exact subset_rfl
  · exact tendsto_const_nhds.congr' (f.cast.mono (fun k => k.rates.symm))
  · intro z _
    exact (Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) b.tends .i z trivial).of_le
      (Nat.cast_le.mpr (by unfold Turf.display Turf.xt; upar at play.valid.tower))
  · intro z _
    have hn : e.θ.a + 30 + 1 ≤ e.θ.pitch := by
      unfold Turf.pitch Turf.sound Turf.cash
      upar at play.valid.tower
    exact (from_cube (v := t.slots) hn play.pitch (by
      obtain ⟨w, hw, he⟩ := f.close.near.image
      exact ⟨w, hw.mono fun hz => hz.2.1, he⟩) z).fst

variable [DeskFill] [DeskAtelierAPI]

omit [Gear.Climate] [BackAPI] [DeskAtelierAPI] in
lemma prepare {s} (r : Rendered e false s) :
    ∃ d : Desk e.θ, d.base.toShow = s ∧ Fitted e false d.base ∧
      d.plant = d.base.graft ∧ d.Works ∧ d.recipe.Built d.base d.n := by
  obtain ⟨c, h⟩ := r.bare.exists_fitted
  obtain ⟨d, he, w, b, g, -⟩ := DeskFill.desk h.latch r.built
  refine ⟨d, ?_, ?_, ?_, w, b⟩
  · rw [he]
  · rwa [he]
  · rwa [he]

public theorem changing : Changing where
  changeable r := by
    obtain ⟨d, rfl, h, g, w, b⟩ := prepare r
    refine ⟨d.base.cmd, d.n, d.B, h.latch.keyed, fun R hr => ?_⟩
    obtain ⟨a, U, V, -, c, -, hf⟩ := DeskAtelierAPI.make w b R hr
    refine ⟨a, U, V, c, fun p hp => ?_⟩
    have hx : Near (𝓝 (0 : View d.B)) (p, 0) := hp.prodMk_nhds tendsto_const_nhds
    exact nudge h g _ (hf (p, 0) hx) c.cold <|
      (hx.eventually (c.open_u.mem_nhds c.zero)).mono fun _ z => c.play_built z

public theorem markerAPI : Port.MarkerAPI where
  insert _ r := by
    obtain ⟨d, rfl, h, g, w, b⟩ := prepare r
    obtain ⟨R, hr, footprint⟩ := b.compact
    refine ⟨R, hr, fun p hp => ?_⟩
    obtain ⟨τ, ht⟩ := Ultra.exists_near (𝓝[>] (0 : ℝ))
    obtain ⟨shot, f, hb, he⟩ := DeskAtelierAPI.nudge w b p hp τ
      (near_zero_iff.mp (ht.mono_right nhdsWithin_le_nhds))
    have hc : d.base.Cold := ⟨h.latch.deck.cues.k, h.latch.keyed.slip, h.latch.keyed.tilt⟩
    refine ⟨_, nudge h g _ f hc hb, ?_⟩
    filter_upwards [he, ht.eventually self_mem_nhdsWithin] with i e hi
    refine ⟨τ, (mem_Ioi.mp hi).ne', ?_⟩
    rw [e, add_sub_cancel_left]
    exact (subset_tsupport _).trans (footprint ..)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Dressing.changing Stabilization.Branching.Stab.Dressing.markerAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Dressing
