module

public import OAI.NumberTheory.Langlands.ED.Mix.Pipe
public import OAI.NumberTheory.Langlands.ED.Mix.Panel
import OAI.NumberTheory.Langlands.AF

/-! # On genuine graphs our cut equals the circuit output -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
section

variable {X Y : R.B} {I J : Type} [Fintype I] [Fintype J]

theorem matrix_sum (a : J → I → Mor X Y) :
    bipro.matrix a = ∑ j, ∑ i,
      bipro.proj (fun _ => X) i ≫ₐ a j i ≫ₐ bipro.incl (fun _ => Y) j := by
  simp [bipro.matrix, bipro.lift_eq_sum, bipro.desc_eq_sum, Mor.sum_seq]

theorem diag_sum (a : Mor X X) :
    diag I a = ∑ i,
      bipro.proj (fun _ => X) i ≫ₐ a ≫ₐ bipro.incl (fun _ => X) i := by
  simp [diag, bipro.map, bipro.lift_eq_sum]

theorem diag_compl (a : Mor X X) : diag I (aid _ - a) = aid _ - diag I a := by
  apply bipro.ext_out
  intro i
  simp [diag, Mor.seq_sub, Mor.sub_seq]

def gr (a : Mor X Y) := (R.gen.map a).asRel

theorem relMatrix_gr {a : J → I → Mor X Y}
    {r : J → I → RelA (R.gen X) (R.gen Y)} (h : ∀ j i, r j i = gr (a j i)) :
    relMatrix X Y r = gr (bipro.matrix a) := by
  simp only [relMatrix, h, gr, matrix_sum, AF.map_sum, AF.map_seq,
    RelA.sum_asRel, RelA.seq_asRel]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem relDiag_gr (a : Mor X X) : relDiag I X (gr a) = gr (diag I a) := by
  simp only [relDiag, gr, diag_sum, AF.map_sum, AF.map_seq, RelA.sum_asRel, RelA.seq_asRel]
  rfl

theorem relDiag_aid (V : R.Bundle) :
    relDiag I V (aid _).asRel = (aid _).asRel := by
  have h := relDiag_gr (I := I) (aid V.inB)
  simp only [gr, diag, bipro.map_aid, AF.map_aid] at h
  exact h

theorem relDiag_zero (V : R.Bundle) :
    relDiag I V 0 = (0 : Mor _ _).asRel := by
  have h := relDiag_gr (I := I) (0 : Mor V.inB V.inB)
  simp only [gr, diag, bipro.map_zero, AF.map_zero] at h
  exact h

end

variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {L : Shape d e}

theorem Pipe.cut_plain (X : RelDiagram d R) (Y : RelDiagram e R) (T : Pattern L) :
    (plain L X Y).cut T = ((plain L X Y).first T).range ⊓ ((plain L X Y).second T).ker := by
  simp only [cut, plain]
  rw [relDiag_aid, relDiag_zero]
  simp

theorem Test.cut_plain {neg} (t : Test neg) (X Y : RelDiagram Unit R) :
    (Pipe.plain (unary neg) X Y).cut t.pattern = t.kernel X Y :=
  Pipe.cut_plain X Y t.pattern

namespace Panel

omit [Division] in
private theorem tensor {X Y Z W : R.B} (f : Mor X Z) (g : Mor Y W) :
    R.gen.map (f ⊗ₐ g) = R.gen.map f ⊗ₐ R.gen.map g := Bundle.map_tensor _ _ _ _ f g

variable {A : Diagram d R.B} {B : Diagram e R.B} (F : Panel A B) (T : Pattern L)

local notation "D" => Pipe.plain L A.graph B.graph

theorem first_graph : (D).first T = gr (F.grid T).first := by
  refine relMatrix_gr fun k j => ?_
  change (tRight _).relMap (R.gen.map (A.map _)).asRel = gr (A.map _ ▷ₐ _)
  erw [AF.relMap_asRel, gr, tensor, AF.map_aid]
  rfl

theorem second_graph : (D).second T = gr (F.grid T).second := by
  refine relMatrix_gr fun i k => ?_
  change (tLeft _).relMap (R.gen.map (B.map _)).asRel = gr (_ ◁ₐ B.map _)
  erw [AF.relMap_asRel, gr, tensor, AF.map_aid]
  rfl

omit [Division] in
private theorem circuit_base {O S M T : R.Bundle} (C : Circuit O S M T)
    (hp : C.p = aid _) (hc : C.c = 0) :
    C.cut = (S.map M C.f).range ⊓ (M.map T C.g).ker := by
  simp [Circuit.cut, Circuit.second, Circuit.first, Circuit.a, hp, hc]

theorem plain_graph (hp : F.p = aid _) (hq : ∀ W, F.q W = aid _) :
    (D).cut T = (F.grid T).circuit.cut := by
  erw [circuit_base, Pipe.cut_plain, F.first_graph T, F.second_graph T]
  · exact congrArg₂ (· ⊓ ·)
      (RelA.range_asRel (R.gen.map (F.grid T).first))
      (RelA.ker_asRel (R.gen.map (F.grid T).second))
  · simp [grid, Grid.circuit, hp, diag]
    rfl
  · simp [grid, Grid.circuit, hq, diag]

end Panel

end OAI.NumberTheory.Langlands.ED.Mix
