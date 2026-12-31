module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormLip
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-! Metric behavior of re-framing and tensor. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q : R.G}

@[simp] theorem pole_aid_reframe (L M : Form P) (e : IsoA P Q) :
    (L.reframe e).pole (M.reframe e) (aid Q) = L.pole M (aid P) := by
  apply le_antisymm
  · simpa using pole_comp_le (L.integral_reframe_inv e) (aid P) (M.integral_reframe_hom e)
  · simpa using pole_comp_le (L.integral_reframe_hom e) (aid Q) (M.integral_reframe_inv e)

@[simp] theorem edist_reframe (L M : Form P) (e : IsoA P Q) :
    edist (L.reframe e) (M.reframe e) = edist L M := by
  simp only [edist_eq, pole_aid_reframe]

theorem isometry_reframe (e : IsoA P Q) : Isometry (fun L : Form P => L.reframe e) :=
  fun _ _ => edist_reframe ..

theorem uniformContinuous_tensor :
    UniformContinuous (fun t : Form P × Form Q => t.1.tensor t.2) := by
  refine (LipschitzWith.uncurry (f := tensor)
    (fun M => lipschitz_of_mono _ (R.rank Q) (fun _ _ h => tensor_mono h le_rfl) ?_)
    (fun L => lipschitz_of_mono _ (R.rank P) (fun _ _ h => tensor_mono le_rfl h) ?_)
    ).uniformContinuous
  · intro L L' _
    rw [mul_comm, sub_mul, deg_tensor, deg_tensor, add_sub_add_left_eq_sub]

  · intro M M' _
    simp [mul_sub]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
