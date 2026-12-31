module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet
public import OAI.NumberTheory.Langlands.Spigot.Supply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral

/-!
# Primitive supply on neutral wires, in both orientations

Same diagonalization as `NeutralDiagonal.lean`:
on bounded sequences we can work with exact tail equality in
a limit and then use `DiagNRet` to transfer countable diagrams
back. In particular we can build spigots on bounded sequences
and transport their heat back. This is how we get them on neutral
wires of a prescribed arithmetic (when valid).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

theorem spigot_supply [LimitsAPI] [DiagonalAPI] (R : Arith)
    [Full R] [Trimmed R] [DiagNRet R]
    (sizes : ∀ t : ℝ, 0 ≤ t → ∃ X, len R.N X = t) :
    Spigot.Supply (len R.N) ∧ Spigot.Supply (fun X : R.N.op => len R.N X.unop) := by
  obtain ⟨S, L, s, l, _, _, _⟩ := LimitsAPI.trim UFrame.omega (fun _ => R)
  obtain ⟨m, ⟨d⟩⟩ := DiagonalAPI.diag l.pass
  refine Spigot.supply_of_return (fun t h => sizes t h.le) l.pass.neutralT _ d.neutralIso
    (DiagNRet.ret d) ?_ ?_
  · intro X hX
    exact tendsto_nhds_unique (l.pass.tendsto_len_neutral X)
      (tendsto_const_nhds.congr fun n => (hX n).symm)
  · intro X Y f g h
    apply S.faithful_nObj
    change S.nObj.map (l.pass.neutralAF.map _) = S.nObj.map (l.pass.neutralAF.map _)
    rw [← Passage.mor_neutral, ← Passage.mor_neutral]
    apply Bridge.mor_congr
    filter_upwards [h.filter_mono UFrame.omega_le_atTop] with i hi
    exact congrArg _ hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
