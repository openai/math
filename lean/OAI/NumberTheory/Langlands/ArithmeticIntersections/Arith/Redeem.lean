module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic

/-! # Capacity convergence in passage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

namespace Bridge

theorem tendsto_capacity (b : Bridge p A X) (w : ℝ) :
    Tendsto (fun i => (R i).capacity w (A i).obj) U.f (𝓝 (S.capacity w X.obj)) := by
  let := p.coherent_src
  let := p.coherent
  simp_rw [Bundle.capacity_eq_dPlus]
  exact b.tendsto_dPlus tendsto_const_nhds

theorem Recover.tendsto_capacity {b : Bridge p A X} {x y} (h : b.Recover x y) (w : ℝ) :
    Tendsto (fun i => (R i).capacity w ((A i).sat (x i)).obj) U.f
      (𝓝 (S.capacity w (X.sat y).obj)) := by
  have hy := (h.rat.ker_dropGen).symm
  have h' : b.Recover x (X.map (X.drop y) (X.dropProj y)).ker := by rw [← hy]; exact h
  obtain ⟨c,-⟩ := h'.sat (K := Bundle.of (X.sat y).obj) (X.sat y).short
  exact c.tendsto_capacity w

end Bridge

section

private lemma x_graph {D : Ac} [Abel D] {A B : D} (f : Mor A B) :
    (bip.desc (-f) (aid _)).ker = f.graph := by
  ext x
  simp [Mor.mem_graph, neg_add_eq_zero]

lemma capacity_graph [S.Coherent] (X Y : S.Bundle) (f : Mor X.obj Y.obj) (w) :
    S.capacity w ((X.bip Y).sat (X.map Y f).graph).obj = S.capacity w X.obj := by
  have k : (X.map Y f).graph = ((X.bip Y).map Y (bip.desc (-f) (aid _))).ker := by
    rw [Bundle.map_desc,Bundle.map_neg,Bundle.map_aid,x_graph]
  rw [k, (Bundle.isSat_ker ..).sat_eq, x_graph, ← bip.range_graph]
  exact S.capacity_range_of_monic w (bip.monic_graph f)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
