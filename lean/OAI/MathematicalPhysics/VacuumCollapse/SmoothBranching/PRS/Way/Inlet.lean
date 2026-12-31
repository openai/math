module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.PolarReefInlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local.Shoot

/-!
# Zoom geometry

Setup for the local through-focus operations. We place a reef inlet
in the zoomed variables. Using a tiled metric and flux data restricted to
the lanes here allows literal equality of inlets based on local data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Stab.Port Stab.Laser.Ray EAlg WJ
open Stab.Laser.Polar.Reef
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable (W : Way) (i : UnitID)

/-- Node in zoom variables (scale of the momentum is immaterial). -/
def zoomNode : Node :=
  (0, (Node.base (W.met i.origin (W.event i)))ᵀ *ᵥ (W.node i).p, (W.node i).2.2)

def zoomModel : Local.Model :=
  ⟨W.zoomG i, W.zoomNode i, 1⟩

open scoped Classical in
/-- Flux scaled for the zoom aperture. Used only on the zoom lanes. -/
def zoomFlux (X : V 4) : ℝ :=
  let x := W.blow i X
  if x ∈ W.diamond i maxT ∧ ∃ l, W.On i.origin i l x then
    W.ζ i ^ 2 * W.flux i.origin x
  else 0

/-- Place a polar patch in the zoom variables. Its Eulerian points are `X` here.
Its cone chart corresponds via `blow` to our chart within the patch.
-/
def inlet (p : V 4 → Reduced.Param) : Inlet where
  c :=
    { L := L
      base := W.zoomBase i
      param := p
      g := W.zoomG i
      chart := (W.zoomModel i).chart
      toChart := (W.zoomModel i).locate
      center := (W.zoomModel i).center
      clock := (W.zoomModel i).clock
      cone := (W.zoomModel i).fan }
  tw := tw
  spread := W.w i
  flux := W.zoomFlux i

/-- Zoom settings on which we run the reef construction; the geometry
does not depend on them. -/
structure Wet (p : V 4 → Reduced.Param) : Prop where
  cd {X} : ‖X‖ < 1 → ContDiffAt ℝ ∞ p X
  wave {X} : ‖X‖ < 1 → Reduced.form.resid (p X, j2 (W.zoomBase i) X) = 0
  scale {X} : ‖X‖ < 1 → (p X).2.1.1 = grad (fun y => 2 * W.blow i y 0) X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
