module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE

/-!
# From calibration to attachment

Seam data in ordinary terms. A choice of cylinder metric at a pin
tangency, also given in the placement used for merging the chambers,
with access (Xa1, Xf2, Ae) relative to a specified anchor.
Open station-path splicing will start here; see `Lyric`. In particular
both upper and lower caps will attach by *returning* to the same
anchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false
@[expose] public section
noncomputable section

open Setup Cyl Bichar World

/-!
## Basic input (no tangency required)
-/

/-- Geometric station and anchor input to rolling and vessel selection. -/
class SetupBasic [Target] [Setup] : Prop where
  proper : z.Proper
  large : 100 * Target.r + 1000000 ≤ θ.W
  floor : Cal.Floor z p g
  anchorFloor : Cal.Floor z p anchor.g
  hasEdge : z.crease = false → Geometry.HasEdge (ge g) rim stop θ.G
  anchored : Anchored z anchor
  release : Signal.HasRelease (gi g)
  wards : Wards g

/-- Same station as for the chamber merger. -/
class PlacementBasic [Setup] [base : BaseStation] [ECore] : Prop where
  station : base = Cyl.station p g
  edge : z.crease = false →
    ∀ t x, rad x = 1 → ECore.Γ.r (t, x) = (Geometry.edge (ge g) rim stop).r t x

/-! ## Tangent case -/

open Cal Filter Topology in
/-- Rank condition with continuity through a neighborhood. -/
def Ripe (z : Zone) (p : ℕ) (g : Fabric) : Prop :=
  ∃ e d line slope, Rank z p g e d line slope ∧
    ∀ᶠ t in 𝓝 0, TendsCOn z.θ.M (𝓝 t) line (line t) X

/-- Access at the tangent station. -/
class SetupOK [Target] [Setup] : Prop where
  proper : z.Proper
  large : 100 * Target.r + 1000000 ≤ θ.W
  stage : Cal.Stage z p g
  access : Cal.Access z anchor p g
  ripe : Ripe z p g
  anchored : Anchored z anchor
  release : Signal.HasRelease (gi g)
  wards : Wards g

/-- Same station as for the chamber merger. -/
class Placement [Setup] [base : BaseStation] [ECore] : Prop where
  station : base = Cyl.station p g
  edge : z.crease = false →
    ∀ t x, rad x = 1 → ECore.Γ.r (t, x) = (Geometry.edge (ge g) rim stop).r t x
  src {e} : Cal.Tangency z p g e →
    ∀ t, ECore.src t = (pRay (ge g) 0 e t).1
  small : ECore.clearance ≤ 0.0001
  extended : ∃ e, Pin.Tangency BaseStation.e BaseStation.P z.K e ∧
    ∀ t, ECore.src t = (pRay BaseStation.e 0 e t).1

namespace SetupOK

variable [Target] [Setup] [SetupOK]

lemma valid : θ.Valid := proper.valid

lemma tangency : ∃ e, Cal.Tangency z p g e := by
  obtain ⟨e, _, _, _, h, -⟩ := ripe
  exact ⟨e, h.tangent⟩

lemma echo : Echo p g := stage.floor.reg.echo

lemma P_pos : 0 < P := shift_pos (by exact_mod_cast stage.floor.reg.hp)

lemma north (b : z.crease = false) : Geometry.HasEdge (ge g) rim stop θ.G := by
  obtain ⟨e, h⟩ := tangency
  exact (stage.healthy.north e h.toUp b).toHasEdge

theorem basic : SetupBasic :=
  ⟨proper, large, stage.floor, access.handle.floor, north, anchored, release, wards⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.SetupOK.basic

end SetupOK

theorem Placement.basic [Setup] [BaseStation] [ECore] [Placement] : PlacementBasic :=
  ⟨Placement.station, Placement.edge⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Placement.basic

/-! ## Consequences -/

namespace SetupBasic

variable [Target] [Setup] [SetupBasic]

lemma valid : θ.Valid := proper.valid

lemma echo : Echo p g := floor.reg.echo

lemma P_pos : 0 < P := floor.period_pos

@[instance_reducible]
def front : Front := anchored.choose

theorem goodFront : @FrontOK _ front := @FrontOK.mk _ front anchored.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Attach.SetupBasic.front SmoothBranching.Attach.SetupBasic.goodFront

end SetupBasic

namespace PlacementBasic

variable [Setup] [BaseStation] [ECore] [PlacementBasic]

theorem seat : Seated := by
  rw [station]
  refine @Seated.mk _ (Cyl.station p g) rfl (station_gi p g) (fun u hu => ?_)
  exact (station_ge_germ p g ⟨le_trans (by norm_num) hu.1,
    hu.2.trans (by norm_num)⟩).self_of_nhds

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.PlacementBasic.seat

lemma e_on (u) (hu : rad (sp u) ∈ Set.Icc 0.12 0.20) :
    BaseStation.e u = ge g u := by
  rw [station]
  exact (extendE_germ ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩).self_of_nhds _

end PlacementBasic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
