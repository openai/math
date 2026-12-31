module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Ambient scaling of poles
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac ENNReal

variable {R : Arith}

private theorem arithmetic {s : ℝ} (hs : 0 ≤ s) (x z : ℝ) (d : EReal) :
    ((s:EReal)*x + z - (s*d + z)).toENNReal =
      ENNReal.ofReal s * ((x:EReal) - d).toENNReal := by
  have h : (0 : EReal) ≤ s := by exact_mod_cast hs
  rw [EReal.add_sub_add_comm (.inr (EReal.coe_ne_top z))
        (.inr (EReal.coe_ne_bot z)),
      ← EReal.mul_sub_of_nonneg_of_ne_top h (EReal.coe_ne_top s),
      ← EReal.coe_sub z z, sub_self, EReal.coe_zero, add_zero, EReal.toENNReal_mul h,
      EReal.real_coe_toENNReal]

variable [Ambient R] {X Y H : R.G}

private theorem tensor (M : Form X) (N : Form Y) (p : Sb X) (q : Sb Y) :
    (M.tensor N).d (p.tensor q) =
      M.d p * ↑(Ranked.rk q) + N.d q * ↑(Ranked.rk p) := by
  let := ChargeTensorAPI.proved
  exact ((M.rep.tensor N.rep).d_form _).trans (M.rep.d_tensor_all N.rep p q)

private theorem right (M : Form X) (N : Form Y) (f : Mor X Y) (L : Form H) :
    (M.tensor L).pole (N.tensor L) (f ⊗ₐ aid H) =
      ENNReal.ofReal (R.rank H) * M.pole N f := by
  have e : ((M.tensor L).bip (N.tensor L)).d ((tRight H).map f).graph =
      ((M.bip N).tensor L).d (f.graph.tensor ⊤) := by
    rw [← AF.sub_graph, ← Form.reframe_bipTensor, Sb.tensor_top]
    exact Form.d_reframe_push ..
  unfold Form.pole
  erw [e, tensor]
  rw [Form.deg_tensor, Form.d_top,
    show Ranked.rk (⊤ : Sb H) = R.rank H from Sb.rk_top _,
    show Ranked.rk f.graph = R.rank X from f.rk_graph]
  rw [add_comm, mul_comm ((M.bip N).d _), ← EReal.coe_mul,
    mul_comm M.deg, mul_comm (R.rank X), EReal.coe_add, EReal.coe_mul]
  exact arithmetic (R.rank_nonneg H) _ _ _

private theorem left (M : Form X) (N : Form Y) (f : Mor X Y) (L : Form H) :
    (L.tensor M).pole (L.tensor N) (aid H ⊗ₐ f) =
      ENNReal.ofReal (R.rank H) * M.pole N f := by
  have e : ((L.tensor M).bip (L.tensor N)).d ((tLeft H).map f).graph =
      (L.tensor (M.bip N)).d (Sb.tensor ⊤ f.graph) := by
    rw [← AF.sub_graph, ← Form.reframe_tensorBip, Sb.top_tensor]
    exact Form.d_reframe_push ..
  unfold Form.pole
  erw [e, tensor]
  rw [Form.deg_tensor, Form.d_top,
    show Ranked.rk (⊤ : Sb H) = R.rank H from Sb.rk_top _,
    show Ranked.rk f.graph = R.rank X from f.rk_graph]
  rw [mul_comm ((M.bip N).d _), add_comm (_ : EReal), ← EReal.coe_mul,
    EReal.coe_add, EReal.coe_mul]
  exact arithmetic (R.rank_nonneg H) _ _ _

public theorem formScales : FormScales R := ⟨right, left⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
