module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import Mathlib.Data.EReal.Inv

/-! Degrees scale on all cuts under a scaling equivalence. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

private theorem mul_iSup {ι : Sort*} {r : ℝ} (h : 0 < r) (f : ι → EReal) :
    (r : EReal) * ⨆ i, f i = ⨆ i, (r : EReal) * f i := by
  have gc : GaloisConnection (fun x : EReal => r * x) (fun y => y / r) := by
    intro x y
    dsimp only
    rw [mul_comm, EReal.le_div_iff_mul_le (EReal.coe_pos.mpr h) (EReal.coe_ne_top _)]
  exact gc.l_iSup

public theorem equiv_d {R S : Arith} (m : AddMap R S)
    (hc : m.c.IsEquiv) (hg : m.g.IsEquiv)
    {r : ℝ} (hr : 0 < r) (h : m.Affine r 0)
    (A : R.Bundle) (p : A.Cut) :
    (m.bundle A).d (m.g.sub p) = r * A.d p := by
  have d (U : Sb A.obj) : S.deg (m.c.sub U).obj = r * R.deg U.obj := by
    refine (S.deg_range_of_monic (m.exactC.map_monic U.incl_monic)).trans ?_
    rw [h, zero_mul, add_zero]
  unfold Bundle.d
  refine (hc.sub_surjective.iSup_comp _).symm.trans ?_
  simp only [m.fiber_sub, hg.faithful.sub_inj, d, EReal.coe_mul, mul_iSup hr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap
