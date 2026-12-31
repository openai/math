module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Replica
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Tokens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
# Well-formed replicas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

variable {x y : Snapshot c B τ L}

lemma WF.valid (hx : x.WF) (b : B) : x.osc.Valid :=
  (hx.good b).toValid

lemma WF.pull (hx : x.WF) (f : L' → L) : (x.pull f).WF :=
  ⟨fun b => (hx.good b).pull f, fun b => (hx.legal b).pull f,
    fun b => (hx.drawing b).pull f⟩

lemma WF.rename (hx : x.WF) (e : Equiv.Perm Var) : (x.rename e).WF :=
  ⟨fun b => (hx.good b).rename e, fun b => (hx.legal b).rename (hx.valid b) e,
    fun b => (x.draw_rename b e).legal_le ((hx.drawing b).rename (hx.valid b) e)⟩

omit [Fintype J] in
lemma compat (hd : Disjoint x.osc.dom y.osc.dom) (b : B) :
    (x.kit b).Compat (y.kit b) :=
  Kit.Apart.compat (Kit.empty_apart.mpr hd) Kit.empty_sub Kit.empty_sub

lemma WF.blend (hx : x.WF) (hy : y.WF) (hd : Disjoint x.osc.dom y.osc.dom) :
    (x.blend y).WF := by
  have good b := (hx.good b).union (hy.good b) (compat hd b)
  refine ⟨good, fun b =>
    (Kit.sub_union_left.legal_stamp (hx.good b) (good b) (hx.legal b)).pair
      ((compat hd b).sub_union_right.legal_stamp (hy.good b) (good b) (hy.legal b)),
    fun b => (x.draw_blend y b).legal_le ?_⟩
  exact (Kit.sub_union_left.legal_stamp (hx.good b) (good b) (hx.drawing b)).pair
    ((compat hd b).sub_union_right.legal_stamp (hy.good b) (good b) (hy.drawing b))

lemma Replica.wf {n : ℕ} {z : Snapshot c B τ L'} (h : Replica x n z) (hx : x.WF) : z.WF := by
  induction h with
  | single => exact hx
  | pull f _ ih => exact ih.pull f
  | rename e _ ih => exact ih.rename e
  | blend _ _ hd ih ik => exact ih.blend ik hd

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
