module

public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.RealCoeff
public import OAI.NumberTheory.Langlands.AG.ZerosTensor

/-!
# Divisor data
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup
open Space GD
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {f : Y ⟶ X}

/-- Divisor data: line with invariant section. -/
structure Stroke (G : GD X) where
  L : ELine G
  s : L.sheaf.val.Sec
  invariant : L.sheaf.InvariantSec s

namespace Stroke

variable (D E : Stroke G)

def cl : G.lineR := RealCoeff.of D.L.cls

def zeros : Set X.Pt := D.s.zeroSet

lemma closed : IsClosed D.zeros := D.s.isClosed_zeroSet D.L.isLine.isBundle

lemma stable : G.Stable D.zeros := by
  intro a
  induction a using Pt.inductionField with
  | point K a =>
    rw [ptMap_point, ptMap_point, zeros, QC.Sec.zeroSet_field, QC.Sec.zeroSet_field]
    have h : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl,rfl⟩
    rw [← D.invariant h]
    exact (map_eq_zero_iff _ (D.L.sheaf.act_bij h).injective).symm

lemma notMem_zeros {x} : x ∉ D.zeros ↔ x ∈ D.s.nonvanishing := by
  rw [zeros, D.s.zeroSet_eq, Set.mem_compl_iff, not_not]

def pull (F : Map H G f) : Stroke H where
  L := D.L.pull F
  s := D.s.pull f
  invariant := D.invariant.pull F

lemma zeros_pull (F : Map H G f) : (D.pull F).zeros = ptMap f ⁻¹' D.zeros := D.s.zeroSet_pull _

lemma cl_pull (F : Map H G f) : (D.pull F).cl = linePull F D.cl :=
  (linePull_tmul F 1 D.L.cls).symm

def mul : Stroke G where
  L := D.L.mul E.L
  s := D.s.tensor E.s
  invariant := by
    intro A x y a h
    change (D.L.sheaf.tensor E.L.sheaf).act h
      (D.s.eval x ⊗ₜ E.s.eval x) = _
    rw [EQC.tensor_act_tmul, D.invariant h, E.invariant h]
    rfl

lemma zeros_mul : (D.mul E).zeros = D.zeros ∪ E.zeros :=
  D.s.zeroSet_tensor E.s

lemma cl_mul : (D.mul E).cl = D.cl + E.cl :=
  map_add RealCoeff.of D.L.cls E.L.cls

/-- Isomorphic, identifying sections. -/
def Same : Prop :=
  ∃ e : D.L.sheaf ≅ E.L.sheaf, D.s.map e.hom.hom = E.s

variable {D E}

lemma Same.cls_eq (h : D.Same E) : D.L.cls = E.L.cls := by
  obtain ⟨e,_⟩ := h
  exact ELine.cls_eq e

lemma Same.cl_eq (h : D.Same E) : D.cl = E.cl :=
  congrArg RealCoeff.of h.cls_eq

lemma Same.zeros_eq (h : D.Same E) : D.zeros = E.zeros := by
  obtain ⟨e,he⟩ := h
  rw [zeros,zeros,← he]
  exact (D.s.zeroSet_iso ((EQC.forget G).mapIso e)).symm

end Stroke
end Cup
end OAI.NumberTheory.Langlands.AG
