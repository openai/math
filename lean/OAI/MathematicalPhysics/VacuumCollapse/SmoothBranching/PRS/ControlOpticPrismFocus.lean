module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlStageFrame

/-!
# Through a chamber; through a zoom

Chamber independence of exterior transport operators.
Linear compatibility with the zoom equations on a focus diamond
(or its overlap with the exterior; for phase, on the aperture).

Compare with nonlinear equation transfers (`Bank.API`, `Bank.ZoomAPI`),
used also for the higher layer extractions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Ultra Cyl Control Control.Optic

namespace Site
open scoped VacuumCollapse.Extensions.Matrix

open WJ EAlg Stab.Laser Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "Cd" => ContDiffAt ℝ ∞

/-- Exterior geometry with raw operator transfers. -/
structure Focused (s : Site) : Prop extends s.Sighted where
  D_eqn {b y} (hy : rad (sp y) ≤ 0.139) (hx : putAt b y ∈ s.exterior)
      {p : PhaseFn} (hp : Cd p (putAt b y)) :
    s.D p (putAt b y) = -((s.mint.localOp b y).vec (grad (s.carrier ∘ putAt b) y)
      ⬝ᵥ grad (p ∘ putAt b) y)
  drift_eqn {b y} (hy : rad (sp y) ≤ 0.139) (hx : putAt b y ∈ s.exterior)
      (g : Fabric) :
    s.drift g (putAt b y) =
      symb (fderiv ℝ Bank.qform.a (s.mint.par b y, 0) (0, g (putAt b y)))
        (grad (s.carrier ∘ putAt b) y)
  transport_eqn {b y} (hy : rad (sp y) ≤ 0.139) (hx : putAt b y ∈ s.exterior)
      {u : Fabric} (hu : Cd u (putAt b y)) :
    s.transport u (putAt b y) = (s.mint.localOp b y).transport
      (jCov (s.carrier ∘ putAt b) y) (j1 (u ∘ putAt b) y)
  W_eqn {b y} (hy : rad (sp y) ≤ 0.139) (hx : putAt b y ∈ s.exterior)
      {v : WaveFn} {θ} (hv : Cd v (putAt b y, θ)) :
    s.W v (putAt b y, θ) = (s.mint.localOp b y).transport
      (jCov (s.carrier ∘ putAt b) y)
      (jFast (fun z => v (putAt b z.1, z.2)) (y, θ)).2.1

  Lin_congr {x} (hx : x ≠ 0) {g g' j j' : Fabric} {β β' : Cmd}
      (hg : Cd g x) (hβ : Cd β x)
      (eg : g =ᶠ[𝓝 x] g') (eβ : β =ᶠ[𝓝 x] β') (ej : j x = j' x) :
    s.Lin g β j x = s.Lin g' β' j' x

  zoom_small {i} (hi : s.has i)
      {z} (hz : z ∈ (s.inlet i).c.diamond Way.maxT) :
    ‖z‖ < 1
  zoom_diamond {i} (hi : s.has i)
      {T} (hT : T ≤ Way.maxT) {z} (hz : z ∈ (s.inlet i).c.diamond T) :
    s.way.here i z ∈ s.diamond i T
  zoom_overlap {i} (hi : s.has i)
      {T} (hT : T ≤ Way.maxT) {z} (hz : z ∈ (s.inlet i).c.diamond T) :
    z ∈ (s.inlet i).overlap T ↔ s.way.here i z ∈ s.exterior
  zoom_image {i} (hi : s.has i) {T} (hT : T ≤ Way.maxT) :
    s.way.here i '' (s.inlet i).c.diamond T = s.diamond i T
  zoom_aperture {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT) :
    s.way.here i z ∈ s.aperture ↔ ∃ h, z ∈ (s.inlet i).lane h 10
  zoom_young {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT)
      (ha : s.way.here i z ∈ s.aperture) :
    s.way.here i z ∈ s.young
  zoom_carrier {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT)
      {h} (hl : z ∈ (s.inlet i).lane h 12) :
    (s.inlet i).c.φ h =ᶠ[𝓝 z] s.way.liftPhi i s.carrier

  zoom_Lin {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).c.diamond Way.maxT)
      {g : Fabric} {β : Cmd} {j : Fabric} (hg : Cd g (s.way.here i z))
      (hβ : β =ᶠ[𝓝 (s.way.here i z)] 0) (hj : j (s.way.here i z) = 0) :
    (s.inlet i).c.mean (s.way.liftU i g) z =
      s.way.liftR i (s.Lin g β j) z
  zoom_D {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT)
      {h} (hl : z ∈ (s.inlet i).lane h 12)
      {p : PhaseFn} (hp : Cd p (s.way.here i z)) :
    (s.inlet i).c.D ((s.inlet i).c.φ h) (s.way.liftPhi i p) z =
      s.way.liftSe i (s.D p) z
  zoom_drift {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT)
      {h} (hl : z ∈ (s.inlet i).lane h 12) (g : Fabric) :
    (s.inlet i).c.h ((s.inlet i).c.φ h) (s.way.liftU i g) z =
      s.way.liftSe i (s.drift g) z
  zoom_W {i} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).overlap Way.maxT)
      {h} (hl : z ∈ (s.inlet i).lane h 12)
      {v : WaveFn} {θ} (hv : Cd v (s.way.here i z, θ)) :
    (s.inlet i).c.W ((s.inlet i).c.φ h) (s.way.liftV i v) (z, θ) =
      s.way.liftR i (fun x => s.W v (x, θ)) z

theorem Focused.zoom_exterior {s : Site} (h : s.Focused) {i} (hi : s.has i)
    {z} (hz : z ∈ (s.inlet i).overlap Way.maxT) :
    s.way.here i z ∈ s.exterior :=
  (h.zoom_overlap hi le_rfl hz.1).mp hz

end Site

namespace Control.Optic

/-- Raw operator transfers and a field cost consequence for the
metric contribution to phase. -/
class FocusAPI : Prop where
  focused {w : Theater} (hw : w.Online) : Ev w.site.Focused
  drift_slow {w : Theater} {r : Ask} (hw : w.Online)
      {g : Hy (Duo Fabric)} (hg : Slow w r g) :
    Slow w r (fun b => w.site.drift (g b))

end Control.Optic

namespace Theater.Online
export Control.Optic.FocusAPI (focused drift_slow)
end Theater.Online

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
