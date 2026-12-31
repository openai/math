module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow

/-!
# Print singleton refinement

For the fundamental harmonic from a singleton load: preserve cap;
locality in labels through every precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Fifth
variable [Epoch]

structure PrintRespLaw (c : ℋ Cell) (e : ℝ) (f : ℋ LF) (i : ℋ Addr)
    (v : ℋ Profile) : Prop where
  cap : (Cell.view c).Cap e (c.response f i 1 v)
  locality {x : ℋ (X 4)} (hx : (Cell.view c).has x)
      (hv : ¬ K.Negl (c.response f i 1 v x)) :
    Cell.Near c (c.port i) x ∧
    ∀ r : ℝ, ∃ y : ℋ (X 3),
      K.Bd (-r) (y - (c.inCut (c.port i)).label x) ∧ ¬ K.Negl (v y)

class PrintTwist : Prop where
  resp {j : ℋ Bool} {t : ℋ ℤ} {i : ℋ Addr}
      (hi : Ev (i ∈ (Cell.print j t).inputs))
      {e : ℝ} (he : z ≤ e ∧ e ≤ 0.051)
      {f : ℋ LF} (hf : LFGood e 1.001 f)
      {v : ℋ Profile} {d : ℝ} (hv : K.Rapid (e - a) d v) :
    PrintRespLaw (Cell.print j t) e f i v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
