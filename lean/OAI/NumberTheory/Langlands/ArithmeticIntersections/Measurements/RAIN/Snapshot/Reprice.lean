module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Soundness
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Tokens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Probe laws of replication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

omit [Fintype J] in
lemma pull_cap_rename (x : Snapshot c B τ L) (e : Equiv.Perm Var) :
    (x.rename e).cap.pull e = x.cap := by
  ext <;> simp [Caps.pull]

variable [Process] {x y : Snapshot c B τ L}

lemma fund_pull (hx : x.WF) (f : L' → L) (b : B) :
    (x.pull f).fund b = (x.fund b).pull f :=
  total_pull (hx.good b) (hx.legal b) f

lemma target_pull (hx : x.WF) (f : L' → L) (b : B) :
    (x.pull f).target b = (x.target b).pull f := by
  rw [target, target, Probe.pull_mul]
  exact congrArg (_ * ·)
    (Frame.cap_pull c.readerLaw _ _ f (hx.valid b) (hx.drawing b))

variable [Helpers]

lemma fund_rename (hx : x.WF) (e : Equiv.Perm Var) (b : B) :
    (x.rename e).fund b = x.fund b :=
  total_rename (hx.good b) (hx.legal b) e

lemma target_rename (hx : x.WF) (e : Equiv.Perm Var) (b : B) :
    (x.rename e).target b = x.target b := by
  have wf := hx.rename e
  rw [target, target, Frame.cap_same c.readerLaw _ _ (wf.valid b) (wf.drawing b)
    (x.draw_rename b e)]
  have h := Frame.cap_rename c.readerLaw noPenalty (x.rename e).cap e
    (hx.valid b) (hx.drawing b)
  rw [pull_cap_rename] at h
  exact congrArg (_ * ·) h

lemma fund_blend (hx : x.WF) (hy : y.WF) (hd : Disjoint x.osc.dom y.osc.dom) (b : B) :
    (x.blend y).fund b = x.fund b * y.fund b := by
  symm
  unfold fund total
  rw [mul_mul_mul_comm, ← bill_union (hx.good b) (hy.good b) hd (hx.legal b) (hy.legal b)]
  rfl

lemma target_blend (hx : x.WF) (hy : y.WF) (hd : Disjoint x.osc.dom y.osc.dom) (b : B) :
    (x.blend y).target b = x.target b * y.target b := by
  have wf := hx.blend hy hd
  unfold target
  rw [Frame.cap_same c.readerLaw _ _ (wf.valid b) (wf.drawing b) (x.draw_blend y b),
    mul_mul_mul_comm x.cash]
  exact congrArg (_ * ·) (Frame.cap_union_agree c.readerLaw _ _
    (hx.valid b) (hy.valid b) hd (hx.drawing b) (hy.drawing b)
    Caps.merge_left (Caps.merge_right hd))

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
