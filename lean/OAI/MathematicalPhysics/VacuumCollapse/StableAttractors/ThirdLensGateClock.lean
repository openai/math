module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-! Clock and radius for ray ducts. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

/-- Gate clock, affine in the gate chart, for synchronizing duct times. -/
@[expose] def Sill.clock (s : Sill) (x : X 4) : ℝ :=
  s.time + (s.coframe.inv.mv (s.coords x)) 0

lemma Sill.clock_shift (s : Sill) (t : ℝ) (x : X 4) :
    (s.shift t).clock (x + X.cons t 0) = s.clock x + t := /-impl-/ by
  unfold Sill.clock
  rw [Sill.time_shift, Sill.coframe_shift]
  simp only [Sill.shift, add_sub_cancel_right]
  abel

namespace Ep

@[expose] section

variable [Epoch]

/-- Gate in given epoch. -/
def sillAt : ℋ (Addr → ℤ → Sill) :=
  fun g i => (sill g).shift (mark i)

/-- Clear aperture radius of a track (`p` a birth port). -/
def ductRadius [Cur] (p : Port) : ℝ := by
  classical
  exact if board.IsWire p then
    if board.thick p then H.val ^ (-0.805 : ℝ)
    else H.val ^ (-0.985 : ℝ)
  else H.val ^ (-0.75 : ℝ)

end

lemma sillAt_add [Epoch] [Cur] (g : Addr) (i j : ℤ) :
    sillAt g (i+j) = (sillAt g i).shift (mark j) := /-impl-/ by
  have b : X.cons (mark i + mark j) (0 : X 3) = X.cons (mark i) 0 + X.cons (mark j) 0 := by
    simp [← X.cons_add]
  unfold sillAt Sill.shift
  simp only [mark_add, b, add_assoc, sub_add_eq_sub_sub_swap]

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
