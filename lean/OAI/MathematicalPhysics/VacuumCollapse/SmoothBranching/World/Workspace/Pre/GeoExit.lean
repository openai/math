module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Emission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Predictable development and observer exits

Geodesic consequences of the common pre argument (see An1–2; Ii3).
We apply the tip-emitter estimates where the end of a geodesic goes
into chamber I, and the conformal endpoint result if it arrives at Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre

set_option autoImplicit false

public section

open Set Filter Lor Topology
open scoped ContDiff

attribute [local irreducible] CdWithinAt

variable {w : Workspace} {B : Set w.N} {k : ℕ∞ω} {d : Data}
  {gi : V 4 → Mat 4 4} {F : Sky w.N}

local notation "M" => B ∩ w.P

theorem observerCtx (hb : w.Pre B) (hr : w.Ready k d gi F) :
    w.g.ObserverCtx w.P M w.σ where
  regular := hr.regular
  slice := ⟨(cdOn_univ.mp hr.cd).of_le (by decide), hr.spacelike⟩
  isOpen := hb.open_M hr.toGood
  initial := hb.range_M hr.toGood
  subset := inter_subset_right

variable [PathTheory] [LimitAPI]

theorem dev (hb : w.Pre B) (hr : w.Ready k d gi F) (hs : ∀ x ∈ M, w.Smooth x) :
    w.g.Dev M w.σ := by
  have hc : w.g.Cauchy M (range w.σ) := hr.same.cauchy ▸ hb.cauchy hr.toGood
  have hg : w.g.Regular ∞ M :=
    regular_of_locally hr.regular.reg₂ (hb.open_M hr.toGood) hs
  exact {
    toRegular := hg
    ricci x hx := hr.vacuum.ricci x hx.2
    connected := hc.isConnected hg.toGoodOn hg.isOpen (isConnected_range hr.embedding.continuous)
    cd := hr.cd
    embedding := hr.embedding
    spacelike := hr.spacelike
    cauchy := hc
  }

variable [GeoAPI] {prof : Emitter.Profile} {wind : Bool}

/-- For any nonzero causal geodesic in pre: a regular (possibly conformal)
limit or tip approach with finite parameter end. -/
theorem exit_geo (hb : w.Pre B) (hw : w.Good) (hd : prof.D = disk)
    (hf : Emitter.Facts prof w.ic w.g M wind)
    {p : Tangent w.N} (hp : p.base ∈ M) (hc : w.g.IsCausal p) (hv : p.vec ≠ 0) :
    (∃ x ∈ w.D, Tendsto (w.g.pos M p) (upperEnd (w.g.life M p)) (𝓝 x)) ∨
    (BddAbove (w.g.life M p) ∧
      Emitter.Tip prof w.ic (w.g.pos M p) (upperEnd (w.g.life M p))) := by
  have hg : w.g.Regular 2 M := hw.regular.mono (hb.open_M hw) inter_subset_right
  have hc' := hg.causalOn_pos hc
  rw [hw.same.causalOn] at hc'
  refine (hb.exit hw (w.g.life_ordConnected M p) ⟨0, hg.lives_zero hp⟩ hc'
      (mapsTo_pos.mono_right inter_subset_left)).imp_right ?_
  intro ht
  have he : Emitter.Tip prof w.ic (w.g.pos M p) _ := (hw.tip_iff hd).mp ht
  exact ⟨hf.finite _ _ (hg.isOpen_life p) (w.g.life_ordConnected M p) (hg.geoOn_flow p)
    (fun _ h => Lives.isCausal h hg hc) (fun _ h => Lives.flow_vec_ne_zero h hg hv) he, he⟩

theorem exhausts (hb : w.Pre B) (hw : w.Good) (hd : prof.D = disk)
    (hf : Emitter.Facts prof w.ic w.g M wind) :
    w.g.Exhausts M w.P w.D := by
  intro p hp hc hv _ hl
  rcases hb.exit_geo hw hd hf hp hc hv with ⟨x, hx, ht⟩ | ⟨hb', _⟩
  · -- The endpoint cannot be physical since we have unbounded affine parameter.
    have endEq {s : Set ℝ} (h : Ici 0 ⊆ s) : upperEnd s = atTop := by
      have := upperEnd_inter_Ici (h (mem_Ici.mpr le_rfl))
      rwa [inter_eq_right.mpr h, upperEnd_Ici, eq_comm] at this
    rw [endEq hl] at ht
    refine ⟨x, ⟨hx, fun hxP => ?_⟩, ht⟩
    apply hw.regular.no_endpoint hp.2 hv (.inl rfl) hxP
    rw [endEq (hl.trans (life_mono inter_subset_right))]
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (Lives.pos_mono (hl ht) hw.regular inter_subset_right).symm
  · exact (not_bddAbove_Ici _ (hb'.mono hl)).elim

theorem observerExit [ObserverAPI] [Cau.EdgeGeoAPI]
    (hb : w.Pre B) (hr : w.Ready k d gi F) (hd : prof.D = disk)
    (hf : Emitter.Facts prof w.ic w.g M wind) :
    w.g.ObserverExit w.P M (w.P ∩ frontier M) w.σ := by
  have hg : w.g.Regular 2 M :=
    hr.regular.mono (hb.open_M hr.toGood) inter_subset_right
  obtain ⟨S, hS, avoid⟩ := hf.avoid hg.reg₂
  refine (hb.observerCtx hr).observerExit (hb.pastSet_physical hr.toGood) hS ?_
  intro p hp' hu
  have hp := hb.range_M hr.toGood hp'
  have hc := (hg.good _ hp).causal_of_time hu.1
  have hv := (hg.good _ hp).ne_zero hu.1
  rcases hb.exit_geo hr.toGood hd hf hp hc hv with ⟨x, hx, ht⟩ | ⟨hb', ht⟩
  · left
    refine ⟨x, ?_, ht⟩
    -- Arrival at Scri only for null trajectories.
    by_contra hxP
    obtain ⟨E, hm, he, hfit⟩ := hr.sky.edge x ⟨hx, hxP⟩
    have he' : E.Matches w.g M := fun q h hq => hfit.«matches» q h hq.2
    have hz := (Cau.EdgeGeoAPI.exclusion hg hr.same he' hm he hp hc ht).2
    rw [hu.2] at hz
    norm_num at hz
  · -- Timelike trajectory approaching the tip: exceptional.
    right
    refine ⟨hb', ?_⟩
    have h := avoid _ _ ⟨0, hg.lives_zero hp⟩ (hg.isOpen_life p)
      (w.g.life_ordConnected M p) (hg.geoOn_flow p) (fun _ h => Lives.unitTime h hg hu) ht
    obtain ⟨t, hS, hl⟩ := (h.and_eventually (upperEnd_mem _)).exists
    exact ⟨t, hl, hS⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre
