module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensPlumbing

-- internal

/-!
# The ray duct on each track of the tuned layout

Downstream of g0, sill and transmission solutions. Installed here;
for main estimates see DuctGood (spec) and DuctAPI (proof).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Duct at epoch zero. -/
def ductBase [Epoch] : ℋ (Port → Duct) := /-impl-/
  fun p => (Lens.Plant.frame p).duct

/-- Duct on a track (output port, birth epoch). -/
@[expose] def duct [Epoch] : ℋ (Port → ℤ → Duct) :=
  fun p i => (ductBase p).shift (mark i)

lemma duct_add_mark [Epoch] [Cur] (p : Port) (i j : ℤ) :
    duct p (i+j) = (duct p i).shift (mark j) := /-impl-/ by
  simp [duct, Duct.shift_shift]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
