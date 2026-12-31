module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit.EOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryEdgeScan

/-!
# Static calibration record

The fixed surface ingredients of calibration, together with
the strict (automatic) edge through the station and the additional
objective for E. We keep these properties for the actual base station
(after making the E metric global).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Cal SmoothBranching.Geometry SmoothBranching.Merger _root_.Set _root_.Filter SmoothBranching.World SmoothBranching.Bichar
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## Extension of a strict edge -/

-- Comparing two presentations of the same metric near the shell.

lemma stationary {ι : Type} (l : Filter ι)
    {g g' : Met} {P a b : ℝ} {J : ℕ}
    (h : EdgeSetup g P a b J)
    (same : ∀ p ∈ shell a b, g' =ᶠ[𝓝 p] g)
    (hp : shift P g' = g') :
    EdgeLimit l (fun _ => g') g P a b J := by
  refine ⟨h, .of_forall (fun _ => ?_), ?_⟩
  · exact {
      pos := h.pos
      period := hp
      inner := h.inner
      large := h.large
      high := fun x hx => (h.high x hx).congr_of_eventuallyEq (same x hx)
      setup := {
        inner_nonneg := h.setup.inner_nonneg
        lt := h.setup.lt
        reg := fun x hx =>
          (h.setup.reg x hx).congr (same x hx.2)
        inflow := by
          intro ha x hx he
          rw [RadialAt, (same x hx.2).self_of_nhds]
          exact h.setup.inflow ha x hx he
        outflow := by
          intro x hx he
          rw [RadialAt, (same x hx.2).self_of_nhds]
          exact h.setup.outflow x hx he
      }
    }
  · let U := {x | Regular g x ∧ ContDiffAt ℝ (J+5 : ℕ) g x ∧ g' =ᶠ[𝓝 x] g}
    have ho : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hs,hr,he⟩
      exact hs.eventually.and ((hr.eventually (by simp [-Nat.cast_add])).and he.eventually_nhds)
    refine ⟨U, ho, fun x hx => ⟨h.setup.regular x hx,h.high x hx,same x hx⟩,
      fun x hx => ?_, fun x hx => hx.1.sliced, .of_forall (fun _ x hx => ?_)⟩
    · exact (hx.2.1.congr_of_eventuallyEq hx.2.2).tendsCAt.congr (.of_forall fun _ => rfl) hx.2.2
    · rw [hx.2.2.self_of_nhds]
      exact hx.1.sliced

open SmoothBranching.Ultra in
lemma extension [EdgeTransfer] {z : Zone} {g g' : Met} {P : ℝ}
    (h : EdgeSetup g P rim stop z.θ.G)
    (ha : z.Automatic g P) (hz : z.Stable)
    (same : ∀ p ∈ shell rim stop, g' =ᶠ[𝓝 p] g)
    (hp : shift P g' = g') :
    z.Automatic g' P ∧ edge g rim stop = edge g' rim stop := by
  -- Use weak repetition with both metrics constant.
  have lim := stationary uf h same hp
  let w := EdgeLimit.scan (g := g') lim
  have rep : EdgeRepeat g' P Corr.unit g P rim stop z.θ.G :=
    ⟨h, lim.setup, w.periods, w.corr_period, w.corr_reg, w.weak⟩
  have ⟨hs,ht⟩ := rep.repeating.strict ha.strict
  have ho := hz.transfer rep ht ha.strict hs ha.objective
  have he := ev_const.mp hs
  have eq : edge g rim stop = edge g' rim stop := by
    apply ha.strict.canonical.ext he.canonical
    intro t x hx
    have hm := ht.ordinary 0
    simp only [Int.cast_zero, zero_mul, Sheet.Tracks, Sheet.shift_zero] at hm
    exact tendsto_nhds_unique ((hm (t,x) hx).tendsto_apply tendsto_const_nhds) tendsto_const_nhds
  exact ⟨⟨he, eq ▸ ha.bounds, ev_const.mp ho⟩, eq⟩

/-! ## Static record -/

open SmoothBranching.Stab SmoothBranching.Cal.EOrbit
open SmoothBranching.Stab.Venue (site)

variable [Target] [Bench] [Scope] [Venue] [SiteCore] [SiteData]
  {env : Env} {s : Station}

/-- Setting the core level: base compatibility, strict horizon geometry
and a positive clearance. -/
public theorem level [EdgeTransfer] [EdgeFacts] [HeaderWorld]
    (h : Fixed env s) (hu : env.pinned = false) (hc : env.crease = false)
    (hj : reserve Target.r ≤ env.θ.G) :
    letI := base s
    letI := gauge s
    env.zone.objective BaseStation.e BaseStation.P ∧
    ∃ _ : ECore, EBase ∧ ClosedZone ∧ Level ∧
      ECore.Γ = (edge (site s).e rim stop).extGraph ∧
      (∀ x, rim ≤ rad (sp x) → ECore.Γ.gap x ≤ 3 * ECore.clearance →
        x ∉ (Scope.east s).senders) := by
  let := base s
  let := gauge s
  have : BaseOK := h.station_ok
  have header := h.center.header
  have raw := header.world.unpinned hu
  have per : shift (site s).P BaseStation.e = BaseStation.e :=
    funext BaseOK.period_e
  obtain ⟨ext, eq⟩ := extension header.edgeSetup raw (header.world.stable hu)
    (fun x hx => by
      have hx' : rad (sp x) ∈ Icc 0.114 0.202 :=
        Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) (show _ ∈ Icc rim stop from hx)
      exact (Cyl.extendE_germ hx').mono fun _ he => he _)
    per
  let Γ := (edge BaseStation.e rim stop).extGraph
  have bounds (t x) (hx : rad x = 1) : Γ.r (t,x) ∈ Ioo 0.14 0.18 := by
    rw [show Γ.r (t,x) = _ from Sheet.ext_radius hx]
    exact ext.bounds _ _
  have ee : Γ = (edge (site s).e rim stop).extGraph := congrArg Sheet.extGraph eq.symm
  obtain ⟨c,he,-,hs,hclosed,-,quiet⟩ :=
    h.clearance Γ 0 ext.strict.ext_reg
      (ext.strict.periodic header.edgeSetup.pos per).ext_period
      (fun t x hx => ⟨(bounds t x hx).1.le,(bounds t x hx).2.le.trans (by norm_num)⟩)
      (fun _ => ⟨ee, fun t x hx => (bounds t x hx).2.le⟩)
  let : ECore := ⟨Γ, 0, c⟩
  have r : 0.124 < rim := by norm_num [rim]
  refine ⟨ext.objective, inferInstance, he, hclosed hc, ?_, ee,
    fun x hx hg => (quiet x (r.trans_le hx) hg).1⟩
  refine {
    setup := h.setup
    radial := h.radial
    strict := {
      toEdge := ext.strict.toEdge
      high := ext.strict.high.of_le (Nat.cast_le.mpr hj)
      strict := ext.strict.strict.of_le (Nat.add_le_add_right hj 5)
    }
    edge := rfl
    bounds
    small := hs
    quiet := ⟨_, sub_pos.mpr r, fun x hx hg => (quiet x
      ((sub_sub_cancel ..).symm.trans_lt hx) hg.le).2.symm⟩
    overlap := ?_
    cd := header.cd_i.of_le (Nat.cast_le.mpr h.farm)
  }
  intro p hp
  rw [overlap, neg_mul, Coord.pullback]
  exact (Cyl.ge_eq (site s).g p).symm.trans (Cyl.extendE_eq _ <|
    Icc_subset_Icc (by norm_num) (by norm_num) hp).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
