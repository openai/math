module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Pose

/-!
# Private poses

Cd2–3. The window condition on a course gives a cap at one event and
choices of beam vertices a little past that event. Using narrow enough
widths we miss all the fibers and all of the slab trajectory outside a
chosen short interaction region. This last width can depend on the
vertices chosen and on any further shrinking of the region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Cal Waves Set Topology

def shade (s : Site) (l : Pose) (ε : ℝ) : Set (V 4) :=
  {y | s.shell.sheet.gap y ≤ 0} \ l.tube s.shell ε

structure Husk (e : Env) (s : Site) (G : Gallery) (c : Course) (t : ℝ) (q : V 3) (l : Pose) :
    Prop where
  valid : Pose.Valid e.farm (cap true) s.shell l
  event : l.e = c.point s.i t
  gallery : (l.z, l.p) ∈ G
  later : t < l.z 0
  sky : l.source.atTime s.i t = (c.point s.i t, q)
  width (I : Set ℝ) (hI : I ∈ 𝓝 t) :
    ∃ ε : ℝ, 0 < ε ∧ c.Rest e s (shade s l ε) ∧
      ∀ u ∈ uIcc c.A c.B, u ∉ I → c.point s.i u ∈ interior (shade s l ε)

class PrivacyAPI [SiteCore] [SiteData] : Prop where
  fire {e : Env} {s : Site} {G : Gallery} {c : Course} :
    SiteGood e true s → Grand e true s G → c.Good e s G →
    ∃ t U, c.Cap s G t U ∧ ∃ l : V 3 → Pose,
      (∀ q ∈ U, Husk e s G c t q (l q)) ∧
      (∀ q ∈ U, ∀ q' ∈ U, dir q ≠ dir q' →
        Pose.Pair s.shell (l q) (l q') ∧
        Pose.SingleHit (cap true) s.shell (l q) (l q'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
