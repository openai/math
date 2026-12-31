module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Timber
public import OAI.NumberTheory.Langlands.Drawing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
import OAI.NumberTheory.Langlands.Budget

/-! # Uniform reserve even on placeholders -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Selection Arith Meters PhysSG Carry ProbabilityTheory

variable [HaveSun] {I : Type} {A : I → Base} {T : I → PlaceTower} [∀ i, Full (A i).R]

structure Reserve (P : ∀ i, Portable (A i) (T i)) : Prop where
  ok (i) : Timber (P i)
  rough (w j) : ∃ H, ∀ i, LevelBudget (((P i).run w).shot j) H

variable {P : ∀ i, Portable (A i) (T i)}

lemma reserve [EvalRank] (hp : ∀ i, (P i).Correct) : Reserve P where
  ok i := (hp i).timber
  rough w j := by
    obtain ⟨n,hn⟩ := Physical.shots.nonempty j
    exact ⟨_,fun i => (hp i).level w j n hn⟩

namespace Reserve
variable {U : UFrame I} {S : Arith} [Full S] {p : Passage U (fun i => (A i).R) S}
    {G : Regs PhysSG S} (h : Reserve P)
    (j : Junction p (fun i => (P i).regs) G)

include h

lemma shot (w) (k : Reading) :
    ∃ y, (j.row (slot w k.lab)).Drawing (fun i => ((P i).run w).shot k) y := by
  obtain ⟨H,hH⟩ := h.rough w k
  exact (j.row _).draw (fun i => (P i).regs.dim _) (G.dim _)
    (m := gaussianReal 0 (w.val * k.width).toNNReal)
    (fun i => ((h.ok i).shotGaussian w k).trans (by rw [(h.ok i).shot_sq]; rfl))
    (fun i => (h.ok i).shot_sq w k) (.inl hH)

lemma line_budget i w L t : LevelBudget (((P i).run w).line L t) 0 :=
  level_zero ((P i).regs.dim _) ((P i).regs.neutral _) (((h.ok i).lines w).clear ..)

lemma line_sq i w L t : dist (((P i).run w).line L t) 0 ^ 2 =
    t ^ 2 * (w.val * Physical.rate L) := by
  have r := (h.ok i).lines w
  have e := r.rail.line L t 0
  rw [r.rail.zero, sub_zero] at e
  rw [e,mul_pow,sq_abs,r.speed]

lemma line (w L t) :
    ∃ y, (j.row (slot w L)).Drawing (fun i => ((P i).run w).line L t) y := by
  apply (j.row _).draw (fun i => (P i).regs.dim _) (G.dim _)
    (m := gaussianReal 0 (t ^ 2 * (w.val * Physical.rate L)).toNNReal)
    _ (fun i => h.line_sq i w L t) (.inl fun i => h.line_budget i w L t)
  intro i
  rw [((h.ok i).lines w).gaussian,h.line_sq]

end Reserve
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
