module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Car

/-!
# Tangent detection by radiation

For the independent limits statement. Compare the role of unique
continuation/determination from infinity in judging the independence of
waveforms. Here we need an infinitesimal version: we use limits of secants,
coming with smooth spacetime limits through the boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

public section

open scoped Matrix.Norms.Elementwise

class ReciprocalAPI : Prop where
  compactifies {X : Type} [TopologicalSpace X] {r} {a : Car X} :
    a.Ready r → ∀ b, Compactifies (fun x => (a.full b x).news)

class CompareAPI : Prop where
  /-- Given a secant limit on the core (off the singularity), we have one
  for the news on this side. If the limit field is detected on arbitrarily
  small chambers on this side, the news limit is detected by some finite
  reading on Scri. -/
  detect {X : Type} [TopologicalSpace X] {r : Raw X} {a : Car X} {T} :
    r.Ready T → r.Spec T → a.Adjust r T →
    ∀ (b : Bool) {ι} (s : Ripple ι) [s.l.NeBot] {h}, s.Start r T h →
    ∃ dN, (∀ z, sp z ≠ 0 → s.Varies (fun i => (a.full b (r.label i)).news) dN z) ∧
      ((∀ t, Probe.LinProbe t (r.face s.root b) (Coord.pullback (putAt b) h)) →
        ∃ d : Dial, readout dN d ≠ 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
