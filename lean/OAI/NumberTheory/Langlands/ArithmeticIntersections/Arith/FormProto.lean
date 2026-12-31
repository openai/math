module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Graph test for integrality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Form.integral_iff_le_d_graph {X Y : R.G} (L : Form X) (M : Form Y) (f : Mor X Y) :
    L.Integral M f ↔ (L.deg : EReal) ≤ (L.bip M).d f.graph :=
  d_graph_eq.symm.trans ⟨Eq.ge, le_antisymm d_graph_le⟩

namespace Bundle

variable (A B : R.Bundle)

theorem d_graph_le (f : Mor A.gen B.gen) :
    (A.bip B).d f.graph ≤ A.deg := by
  rw [← d_form, ← bip_form, ← deg_form]
  exact Form.d_graph_le

theorem integral_iff_le_d_graph (f : Mor A.gen B.gen) :
    A.Integral B f ↔ (A.deg : EReal) ≤ (A.bip B).d f.graph := by
  simpa only [integral_form, bip_form, deg_form, d_form]
    using! A.form.integral_iff_le_d_graph B.form f

theorem Integral.d_graph_eq {A B : R.Bundle} {f} (hf : A.Integral B f) :
    (A.bip B).d f.graph = A.deg :=
  le_antisymm (d_graph_le ..) ((integral_iff_le_d_graph ..).mp hf)

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
