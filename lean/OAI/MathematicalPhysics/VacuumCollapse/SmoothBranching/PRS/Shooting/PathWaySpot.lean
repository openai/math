module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Shooting from a spot

Along a node axis, the launch directions in an angular cap
and the proper-time label give local coordinates on a sheet
in the sky bundle. Away from launch this gives spacetime
coordinates on rays in the absence of conjugate points.

We use this both at contacts and
along through-ray lanes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Stab.Port Stab.Laser.Ray Bichar Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Infinitesimal geometry at launch.

Label-time follows the axis with unit proper speed; this normalizes the launch
wave covector. The angular coordinates give coordinates on a projective cap. -/
structure Live (g : Met) (a : Node) (l : Label) : Prop where
  diff : DifferentiableAt ℝ (a.spot g) l
  ne : (a.spot g l).2 ≠ 0
  center (v) :
    (fderiv ℝ (a.spot g) l v).1 = v.1 • sliceNormal (g (a.spot g l).1)
  contact (v) :
    Sky.cov g (a.spot g l) ⬝ᵥ (fderiv ℝ (a.spot g) l v).1 = v.1
  vertical (v : Label) : v.1 = 0 → ∀ r : ℝ, (fderiv ℝ (a.spot g) l v).2 = r • (a.spot g l).2 → v = 0

/-- `(time, label)` to chamber point. -/
def map (g : Met) (a : Node) (y : V 4) : V 4 :=
  (Sky.atTime g (a.spot g (Label.unpack y)) (y 0)).1

class API : Prop where
  live {g : Met} {a : Node} : Regular g a.event → a.Valid g → Live g a 0

  spot {g : Met} {a : Node} (hv : a.Valid g)
      {g' : Hy Met} {a' : Hy Node} (ha : Near (𝓝 a) a')
      {m : ℕ} (hm : 2 ≤ m)
      (hg : TendsCAt m uf (@g') g a.event)
      (hs : Sliced (g a.event))
      (hs' : ∀ x : Hy (V 4), Near (𝓝 a.event) x → Ev (Sliced (g' x))) :
      TendsCAt m uf (fun _ => a'.spot g') (a.spot g) 0 ∧
      (∀ l : Hy Label, Near (𝓝 0) l → Ev (Live g' a' l)) ∧
      ((∀ x : Hy (V 4), Near (𝓝 a.event) x → Ev (ContDiffAt ℝ ∞ g' x)) →
        ∀ l : Hy Label, Near (𝓝 0) l → Ev (ContDiffAt ℝ ∞ (a'.spot g') l))

  map_contact {g : Met} {a : Node} {l : Label} {t : ℝ}
      (h : Live g a l)
      (ht : Lives g ((a.spot g l).1 0) (Sky.phase (a.spot g l)) t) (v : V 4) :
      (Sky.atTime g (a.spot g l) t).cov g ⬝ᵥ fderiv ℝ (map g a) (l.pack t) v =
        (Label.unpack v).1

  lens {g : Met} {a : Node} {l : Label} {t : ℝ}
      (h : Live g a l)
      (ht : Lives g ((a.spot g l).1 0) (Sky.phase (a.spot g l)) t)
      (hl : Geometry.Lens g ((a.spot g l).1 0) (Sky.phase (a.spot g l)) t) :
      (jacmat (map g a) (l.pack t)).det ≠ 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting
