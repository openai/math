module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# Exhaustiveness of the horizon passage

Strengthening the principal conclusions: one contracting tip end, and every end
of a future causal path is accounted for. See An1.1 (resp. Ii3.1) for the path
argument exhaustively covering the horizon: besides regular endpoints (physical
or conformal), one only has approach to this end.

Together with the edge exclusion this says in particular: every future causal
geodesic ending at finite affine parameter either ends in the physical passage
or goes to the tip. This rules out trimming the passage to miss even a single
horizon generator entered by such geodesics. For example (unformalized
interpretation), suppose there is also another regular passage with the
development a past set; consider a timelike geodesic segment ending at a
horizon point there. It is in the development except at its endpoint (any
point before is also past to some nearby interior point). Since the path
cannot tend to the tip by `escapes`, it has to end in our passage as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace Lor

variable {N : Mfd 4}

/-- All paths accounted for. Also a geodesic ending at the conformal
boundary must be complete and null. -/
structure EndCoverage (g : Lor N) (M P D : Set N) (l : Filter N) : Prop where
  paths {s : Set ℝ} : s.OrdConnected → s.Nonempty →
    ∀ {p : ℝ → N}, g.CausalOn p s → MapsTo p s M →
      (∃ x ∈ D, Tendsto p (upperEnd s) (𝓝 x)) ∨ Tendsto p (upperEnd s) l
  edge {p : Tangent N} {x : N} : p.base ∈ M → g.IsCausal p → x ∈ D \ P →
    Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 x) →
    Ici 0 ⊆ g.life M p ∧ g.normSq p = 0

structure EndFacts (g : Lor N) (M P D : Set N) (e : OpenPartialHomeomorph N (V 4)) : Prop
    extends g.EndCoverage M P D (Tip.approach e) where
  chart : IsChart N ∞ e
  target : World.iCoords ⊆ e.target
  closed : IsClosed (e.symm '' World.iCoords)
  mapsTo : MapsTo e.symm World.iCoords M
  contracting : Tip.Contracting (g.inChart e).mat
  escapes : Tip.Escapes g M (Tip.approach e)
  emitter {winding massive a γ} : g.IsEmitter M winding massive a γ →
    Tendsto (fun t => (γ t).base) (𝓝[<] 0) (Tip.approach e)

/-- There is a closed tip cylinder (`[0,∞) × disk`, with spacelike slices,
contracting metric components) accounting for all future ends other than
endpoints in D. Its end escapes in *any* continuous physical extension.
All emitters go to this same end. -/
def Ends (g : Lor N) (M P D : Set N) : Prop :=
  ∃ e, g.EndFacts M P D e

end Lor

namespace World

/-- Interface at workspace level. -/
class EndsAPI : Prop where
  ends {w : Workspace} {B : Set w.N} {k : ℕ∞ω} {d : Data} {gi : V 4 → Mat 4 4} {F : Sky w.N} :
    w.Pre B → w.Ready k d gi F → Tip.Engine gi → w.g.Ends (B ∩ w.P) w.P w.D

end World

namespace Lor

/-- Emitters go to the singular end. In fact this is automatic from the other
properties. -/
theorem EndCoverage.emitter [GeoAPI] [PathCalc] [KAPI] {N : Mfd 4}
    {g : Lor N} {M P D : Set N} {l : Filter N} (h : g.EndCoverage M P D l)
    (hg : g.Regular 2 P) (hM : IsOpen M) (hm : M ⊆ P)
    {winding massive a γ} (he : g.IsEmitter M winding massive a γ) :
    Tendsto (fun t => (γ t).base) (𝓝[<] 0) l := by
  -- The emitter has no endpoint in P due to its curvature blowup.
  have miss {x} (hx : x ∈ P) (ht : Tendsto (fun t => (γ t).base) (𝓝[<] 0) (𝓝 x)) : False := by
    obtain ⟨b, hb⟩ := exists_gt |g.kretsch x|
    obtain ⟨_, hb', hb''⟩ := ((he.k b).and_eventually
      (((hg.kretsch_continuousAt hx).abs.tendsto.comp ht).eventually (gt_mem_nhds hb))).exists
    exact lt_asymm hb' hb''
  -- View the same path via the maximal geodesic from an interior parameter s.
  have reg := hg.mono hM hm
  obtain ⟨s, hs⟩ : (Ioo a 0).Nonempty := nonempty_Ioo.mpr he.neg
  have hmγ : MapsTo (fun t => (γ t).base) (Ioo a 0) M := fun t => he.mem t
  have tail : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo a 0 := Ioo_mem_nhdsLT he.neg
  have lives := reg.lives_zero (hmγ hs)
  have oc := g.life_ordConnected M (γ s)
  have ne : (g.life M (γ s)).Nonempty := ⟨0, lives⟩
  have shift : Tendsto (· - s) (𝓝[<] (0 : ℝ)) (𝓝 (0 - s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const s)
  have eq : g.pos M (γ s) ∘ (· - s) =ᶠ[𝓝[<] (0 : ℝ)] fun t => (γ t).base :=
    tail.mono fun _ ht => congrArg Tangent.base (he.geo.flow_sub reg hmγ
      (ordConnected_Ioo.uIcc_subset hs ht))
  have hb : 0 ≤ 0 - s := sub_nonneg.mpr hs.2.le
  have not_lives (h : g.Lives M (γ s) (0 - s)) : False :=
    miss (hm h.pos_mem) (((h.continuousAt_path reg).tendsto.comp shift).congr' eq)
  have shift' : Tendsto (· - s) (𝓝[<] (0 : ℝ)) (upperEnd (g.life M (γ s))) := by
    intro u hu
    obtain ⟨t, ht, hu⟩ := (eventually_upperEnd ne (P := fun t => t ∈ u)).mp hu
    have ht' : t < 0 - s := lt_of_not_ge fun h => not_lives (oc.out lives ht ⟨hb, h⟩)
    exact (tail.and (shift.eventually (lt_mem_nhds ht'))).mono fun _ h =>
      hu _ (he.geo.lives hmγ (ordConnected_Ioo.uIcc_subset hs h.1)) (le_of_lt h.2)
  rcases h.paths oc ne (reg.causalOn_pos (he.causal _ hs)) mapsTo_pos with ⟨x, hx, ht⟩ | ht
  · -- The endpoint alternative is impossible.
    have hx' : x ∉ P := fun hx' => miss hx' ((ht.comp shift').congr' eq)
    exact (not_lives ((h.edge (hmγ hs) (he.causal _ hs) ⟨hx, hx'⟩ ht).1 hb)).elim
  · exact (ht.comp shift').congr' eq

end Lor

namespace World

open Lor

theorem makeEndsAPI [PathTheory] [LimitAPI] [GeoAPI] [KAPI] [Cau.EdgeGeoAPI] : EndsAPI where
  ends {w B _ _ _ _} hb hr ht := by
    have ho := hb.open_M hr.toGood
    have hi := hb.i_M hr.toGood
    have ib := hr.ibox
    have coverage : w.g.EndCoverage (B ∩ w.P) w.P w.D (Tip.approach w.ic) := by
      constructor
      · intro s oc ne p hc hm
        rw [hr.same.causalOn] at hc
        exact (hb.exit hr.toGood oc ne hc (hm.mono_right inter_subset_left)).imp_right
          (Tip.approach_of_tip hr.toFrame)
      · intro p x hp hc hx hp'
        obtain ⟨E, hm, he, hfit⟩ := hr.sky.edge x hx
        have he' : E.Matches w.g (B ∩ w.P) := fun q h hq => hfit.«matches» q h hq.2
        exact Cau.EdgeGeoAPI.exclusion (hr.regular.mono ho inter_subset_right)
          hr.same he' hm he hp hc hp'
    exact ⟨w.ic, {
      toEndCoverage := coverage
      chart := ib.chart
      target := ib.target
      closed := ib.image.symm ▸ ib.closed
      mapsTo := ib.mapsTo_symm.mono_right hi
      contracting := ht.contracting_inChart hr.i_match
      escapes := ht.escapes hr.toFrame hr.i_match ho hi
      emitter := coverage.emitter hr.regular ho inter_subset_right
    }⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.makeEndsAPI

end World

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
