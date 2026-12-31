module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Filling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News

/-!
# Perturbing the past of a quiet solution

In the fixed marking, chop its early shear to obtain pulse news.
These news plus an arbitrary small Schwartz perturbation are realized
with continuous dependence in the two topologies on fillings:
on the open physical side, and also after ramification up to the face.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

structure Fills where
  z : V 4 → V 4
  U : Set News
  center : Filling
  solve : ℕ → News → Filling

def Fills.chop (b : Fills) (n : ℕ) : News := (b.solve n 0).f

structure Fills.Good (b : Fills) (r : Rig) : Prop where
  centered : b.center.Center r
  center : b.center.Good r b.z
  pulse (n) : (b.chop n).Schwartz ∧ (b.chop n).CompactTime
  match_chop (T : ℝ) : ∀ᶠ n in atTop, ∀ p ∈ cyl, p 0 ≤ T →
    (b.solve n 0).shear p = b.center.shear p
  origin : 0 ∈ b.U
  open_news : NewsOpen b.U
  solve (n) {s} : s ∈ b.U → (b.solve n s).Good r b.z
  add (n) {s} : s ∈ b.U → (b.solve n s).f = b.chop n + s
  ideal : Filling.Conv r (atTop ×ˢ newsSmall) (Function.uncurry b.solve) b.center
  varies (n) {s} : s ∈ b.U →
    Filling.Conv r newsSmall (fun s' => b.solve n (s + s')) (b.solve n s)

class FillsAPI : Prop where
  make {r : Rig} : r.Good → ∃ b : Fills, b.Good r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
