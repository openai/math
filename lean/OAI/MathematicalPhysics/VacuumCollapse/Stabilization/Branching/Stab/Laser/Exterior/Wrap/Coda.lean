module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Overture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Medium
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

/-!
# Finishing the exterior metadata

For the remaining principal-symbol estimate we read the actual aligned
wave operator on the red band, so the critical weight is available from
the zoom expansion.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] makeOuter makeData
variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]
variable {e : Cal.Env}

local notation "B" => board e

variable [Wedge.ZoomAPI]

lemma Knot.indicial (h : Knot e) : Canvas.Indicial e := by
  intro p hp z hz _ d i j
  have zoom := (h.pleat.medium.actual_zoom h.axle).slice p hp
  have band : WBand .base (B).S 1 ((B).S.r.weight4 i + (B).S.r.weight4 j - 1)
      (fun x => aligned e B p x i j) := by
    refine (zoom.rules.principal i j).congr zoom.valid ?_
    filter_upwards [h.frame_eq hp] with _ eq
    intro x hx
    dsimp only
    rw [Function.comp_apply, actualLC, off_rayLC hx]
    simp only [aligned, X, eq, Cusp.Input.alc, Cusp.Input.al, Cusp.Input.lc, gInput_u]
    rfl
  refine (band z hz).mono ?_
  apply Budget.bound_base.mpr
  apply Bound.of_ev_eq
  filter_upwards [hz] with _ hx
  have hd : 0 < d := h.axle.sector_valid.ρ_pos hx
  rw [Frame.Rates.scale4_apply, Frame.Rates.scale4_apply, Real.rpow_sub hd, Real.rpow_add hd,
    Real.rpow_one, Pi.one_apply, one_mul]

theorem makeAPI [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Aperture.API] [Outer.Link]
    [StateAPI] [Cal.SiteCore] [Cal.SiteData] [Stage] [Gear.Climate]
    [Wedge.StageAPI] [Wedge.RegularityAPI] [RenderBaseAPI] [StoryAPI] [LatchAPI] [PaletteAPI]
    [Layout.Wedges] : API where
  metadata he := metadata he Knot.indicial

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
