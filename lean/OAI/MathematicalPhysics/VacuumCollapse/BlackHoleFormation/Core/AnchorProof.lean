module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.AnchorI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EOrbit.EFinal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.LaunchPoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Interior station for replay

Choose the replay anchor: the working station itself. Verify its
splice and regularity properties and that all late tickets approximate
it in the required interior region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra SmoothBranching.Param SmoothBranching.Stab SmoothBranching.Cal SmoothBranching.Cal.EOrbit SmoothBranching.Merger SmoothBranching.Stab.Venue
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section

variable [Bench] [Scope] [Venue] [Stock] [Program]

@[instance_reducible, expose] public def anchor : Anchor where
  base := base working
  gauge := gauge working

/-- Calibration through the surface stage at this station. -/
public class Snapshot [Target] [SiteCore] [SiteData] [CoreSeed] : Prop where
  fix : Ev (Fixed labEnv working)

public theorem snapshot [Target] [Display] [CoreSeed]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Channel] [SurfaceChannel] [TransmissionChannel]
    [LatchAPI] [PaletteAPI] [Ha.BarrierAPI] [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI] :
    Snapshot :=
  ⟨fixed⟩

end

variable [Target] [Bench] [Scope] [Venue] [SiteCore] [SiteData]

local notation "k" => reserve Target.r

lemma near_ticket {env : Env} {s : Station} {L : Stream}
    (h : SurfaceAt env s L) (fix : Fixed env s)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ x in L, PDE.CBall k {z | rad (sp z) ≤ 0.1325} (fieldI x.1 - (base s).i) δ := by
  let P := Scope.P s
  let K := txCLE 3 '' (Icc 0 P ×ˢ {x | rad x ≤ 0.1325})
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have ht : TendsCOn k L (fun x => fieldI x.1) (fieldI s) K := fun z _ =>
    ((h.u z trivial).of_le (Nat.cast_le.mpr fix.cdI)).andThen
      (EAlg.Reduced.decode_cd contDiffAt_id).tendsCAt
  filter_upwards [ht.shrinks_cBall_sub le_rfl hK δ pos, h.eventually, h.period] with x hx hu hp
  have periodic (t : Station) (hq : Surface env t) :
      Function.Periodic (fieldI t) (tx (Scope.P t) 0) := by
    intro z
    simp only [fieldI, Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero, hq.per_u (z 0)]
  have per : Function.Periodic (fieldI x.1 - fieldI s) (tx P 0) :=
    (hp ▸ periodic _ hu).sub (periodic _ fix.center)
  apply hx.of_translates
  intro z hz
  obtain ⟨m,hm,-⟩ := existsUnique_add_zsmul_mem_Ico h.center.P_pos (z 0) 0
  let y := z + m • tx P 0
  change rad (sp z) ≤ _ at hz
  have mem : y ∈ K := ⟨(y 0, sp y),
    ⟨by simpa [y] using Ico_subset_Icc_self hm,
      by
        change rad (sp y) ≤ _
        change rad (sp z + m • sp (tx P 0)) ≤ _
        rwa [sp_tx, smul_zero, add_zero]⟩, tx_sp y⟩
  refine ⟨_, mem, ?_⟩
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds (hz.trans_lt (by norm_num : (0.1325:ℝ) < 0.133)))] with q hq
  exact (congrArg (fieldI x.1 q - ·) (fix.center.i q hq)).trans (per.zsmul m q).symm

attribute [local instance] anchor

variable [Stock] [Device] [Program] [CoreSeed] [Channel] [Snapshot]
variable [StockOK] [ProgramOK] [ChannelOK] [SurfaceChannel]

public theorem consumes [HeaderWorld] [Constraint.KID_API] [CurvatureAPI] [SecondAPI]
    [EAlg.GeometryAPI] [Launch.GaugeLaw] [SiteBridge] : AnchorI where
  base := std_working.map base
  gauge := std_working.map gauge
  ok := Snapshot.fix.mono fun h => h.station_ok
  cd := Snapshot.fix.mono fun h _ _ =>
    (h.center.header.cd_i.of_le (Nat.cast_le.mpr h.farm)).contDiffAt
  sliced := by
    filter_upwards [Snapshot.fix] with _ h
    rintro _ ⟨x, hx, rfl⟩
    change rad x ≤ _ at hx
    apply Sliced.smul _ (Real.exp_pos _)
    exact h.center.header.base.sliced_i (by rw [sp_tx]; exact hx.trans (by norm_num))
  smooth := Snapshot.fix.mono fun h _ _ =>
    h.center.cipher.west.smooth.localS.cd.contDiffAt
  period := Snapshot.fix.mono fun h => h.center.period
  setup := .of_forall rfl
  close lat _ std pos := by
    apply (ChannelOK.future_near lat).ev
      (std_working.map₂ std (fun s d x => PDE.CBall k {z | rad (sp z) ≤ 0.1325}
        (fieldI x.1 - (base s).i) d))
    filter_upwards [SurfaceChannel.later, Snapshot.fix, pos] with i hs hf h using near_ticket hs hf h
  rule := LaunchPoint.seam_rule (.of_forall (Cyl.station_gi ..))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance]
  BlackHoleFormation.Core.anchor BlackHoleFormation.Core.snapshot BlackHoleFormation.Core.consumes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
