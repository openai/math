module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthInteriorPrefix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

/-!
# Views on wedge vs full working cylinder

At the same level (e.g. 20), two domains in Eulerian coordinates. The wedge
is the smaller; see Third.Fill.Wedge and Third.Wedge.Work. Either view can
also be restricted to a closed past prefix with `through`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- Test on the wedge. -/
def Ep.wedgeV (a : ℋ ℝ) : View Ep.K (X 4) :=
  View.of Ep.K (Ep.wedge a)

namespace Fourth.I

/-- Spacetime view: wedge with growth weight. -/
def wed (a γ : ℋ ℝ) := (Ep.wedgeV a).growth γ

/-- Spacetime view: full cylinder with growth weight. -/
def full (a γ : ℋ ℝ) := (Ep.workV a).growth γ

lemma wed.zero (a : ℋ ℝ) : wed a 0 = Ep.wedgeV a := by
  simp only [wed, View.growth, zero_mul, Real.exp_zero]
  rfl

lemma full.zero (a : ℋ ℝ) : full a 0 = Ep.workV a := by
  simp only [full, View.growth, zero_mul, Real.exp_zero]
  rfl

end Fourth.I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
