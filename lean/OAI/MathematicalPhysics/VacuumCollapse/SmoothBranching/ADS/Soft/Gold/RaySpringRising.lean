module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainSpring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet.RaySpringPitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold.Value
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsTangent

/-!
# Angular forcing of the wave

This supplies the conormal and optical estimates needed for the soft
kick calculation. See Ysoft.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open RM Micro Years Ultra Action WGeo Null
open Matrix MeasureTheory
open scoped Real ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Packet Wave.WStable
open scoped Bay

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [PaneAPI]

theorem day_loc {j : Hy ℕ} (hj : Ev (j ∈ days)) :
    Ev (|foldTime (mark (paneAt (date j)))| ≤ M ^ (-1.0013 : ℝ)) := by
  have h : Ev (|foldTime (mark (paneAt (date j)))| ≤ 1 + |date j|) := by
    filter_upwards with _
    have a := arc_triangle (mark (paneAt (date j))) (date j) 0
    rw [arc_comm _ (date j)] at a
    have b := a.trans (add_le_add (arc_paneAt _) (arc_le ..))
    simp only [arc, sub_zero] at b
    exact b
  price [h, day_bounds hj]

variable [Rain] [Mosaic] [Stage] [Kit] [RawKit] [TieSym] [Vac] [Yard]
variable [BaseAPI] [RoughAPI] [MirrorOK] [Leak.ZAPI] [SeamAPI] [JointAPI]
variable [VacCost] [ExtractionCost] [BandsAPI] [CutAPI] [StationAPI]
variable [RawBasic] [RawStation] [VacStation] [VacBasic] [BeamAPI]
variable [RainOK] [Silver]

theorem parcel_rain [Span] [GoodSpan] (ht : ∀ i, Pass.TuneUp i)
    (h : Ev (tT = fullT)) :
    ∃ f : Hy (ℕ → Dens → Wave), ∀ {j : Hy ℕ} {ρ : Hy Dens},
      RainDay j ρ →
      Parcel (paneAt (date j)) (m * Real.sqrt M) (rain j ρ) (f j ρ) := by
  obtain ⟨f, h⟩ := Silver.packets h
  refine ⟨f, ?_⟩
  intro j ρ hj
  obtain ⟨-, hd, hb, ha, σ, hr, hc, hs⟩ := h hj
  have hi : Ev (50 ≤ date j ∧ date j ≤ Period.len - 40) := by
    rw [ev_and]
    refine ⟨(day_bounds hj.mem).mono fun g => g.1, ?_⟩
    have ht' : Ev (|date j| + 40 ≤ Period.len) := by price [length_bounds, day_bounds hj.mem]
    exact ht'.mono fun a => (le_abs_self _).trans (le_sub_iff_add_le.mpr a)
  have m0 [UIdx] : m * √M / √M = m := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr M_pos).ne'
  have d := RainOK.day hj
  refine ⟨day_loc hj.mem, by price [], d.score, d.near, hd.score, hd.near, hb, ?_,
    hc.silent, ?_, ha⟩
  · simp_rw [m0]; exact hd.price
  · intro i
    simp_rw [m0]
    exact packet_cost i (ht i) hi hr hs

variable [KitCost] [KitBasic] [Angel] [Dial] [Rack] [AngelOK] [GalaxyAPI]
variable [Lumen] [Paint] [ReadOK] [Lantern] [Primitive] [KitSym]
variable [StageOK] [EulerAPI] [ReflectionAPI] [GaugeBridge] [StageDuo] [TieSymOK]
variable [CovarianceAPI] [RayCurrentAPI] [FreightAPI] [KernelAPI]
variable [ExtractionBandsAPI] [Calibration] [YardOK] [PaceOK]
variable [YardOptics] [Leak.Rays.RayShape] [Geo.Match] [Ray.ShortTheory]
variable [Ray.FlowTheory] [Ray.GaugeTheory] [KitCook]
variable [PhysicalBeamAPI] [MosaicOK] [LocalGeoAPI]

theorem tangent_rain : TangentRain where
  fresh := parcel_rain (fun i => Pass.Active.tuneUp i)
  sprung := Packet.sprung

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Gold.tangent_rain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold
