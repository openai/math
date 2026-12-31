module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular

/-!
# Fixed prescription and locality of the divider
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Render

namespace Divider

def vicinity (x : V 4) : Set (V 4) :=
  {y | rad x < 1000000 * rad y ∧ rad y < 1000000 * rad x}

/-- Exact properties on arbitrary data. -/
structure Operational (op : Divider) : Prop extends Exact op where
  b_congr {d d' : Core} (p q r : ℝ) {f f' g g' : Tensor} {x : V 4}
      (hd : Set.EqOn d.row d'.row (vicinity x))
      (hf : Set.EqOn f f' (vicinity x)) (hg : Set.EqOn g g' (vicinity x)) :
      op.b d p q r f g x = op.b d' p q r f' g' x
  face_congr {d d' : Core} {x : V 4} (hd : Set.EqOn d.row d'.row (vicinity x)) :
      op.face d x = op.face d' x
  face_zero (d : Core) : op.face d 0 = 0

end Divider

class AngularStandardAPI : Prop where
  divide : ∃ op : ℝ → Divider, (∀ N, (op N).Operational) ∧
    (∀ [Freq] [Later], Divider.Good (op Freq.N))

theorem angular_provider [AngularStandardAPI] : AngularAPI where
  divide := by
    obtain ⟨_,_,h⟩ := AngularStandardAPI.divide
    exact ⟨_,h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.angular_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
