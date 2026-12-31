module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedEval

/-!
# Evaluating in a coarser fiber

Use a sector's own evaluation space, probability measure and local
geo, but with the fiber labels coming from the coarser place.
Convenient to avoid transporting equations through isometries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
open EN Lab

variable {K : LabelKit} {R : Arith}
    (N : Sky K R) {v w : R.Place} {A : Lab K}

def periscope (v : R.Place) (ω : w.Eval) {A : Lab K} (x : State (N.loc w) A) :
    State (N.fiber (ω.expand v)) A :=
  N.eval (ω.expand v) (Classical.epsilon fun y => N.reg y ∧ N.res w y = x)

variable [N.Good] [N.Grouped] (hw : w.SectorOf v)
include hw

omit [N.Good] in
lemma periscope_res (ω : w.Eval) {x : State (N.loc v) A} (hx : N.reg x) :
    N.periscope v ω (N.res w x) = N.eval (ω.expand v) x := by
  let y := Classical.epsilon fun y : State (N.loc v) A => N.reg y ∧ N.res w y = N.res w x
  have ⟨hy,e⟩ : N.reg y ∧ N.res w y = N.res w x := Classical.epsilon_spec
    (show ∃ y : State (N.loc v) A, N.reg y ∧ N.res w y = N.res w x from ⟨x,hx,rfl⟩)
  unfold periscope
  rw [← dist_eq_zero, ← (N.restricts hw).eval ω hy hx, e, dist_self]

lemma periscope_dist (ω : w.Eval) {x y : State (N.loc w) A}
    (hx : N.reg x) (hy : N.reg y) :
    dist (N.periscope v ω x) (N.periscope v ω y) = dist (N.eval ω x) (N.eval ω y) := by
  obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
  obtain ⟨y,b,rfl⟩ := N.exists_reg_res hw hy
  rw [N.periscope_res hw _ a, N.periscope_res hw _ b, (N.restricts hw).eval _ a b]

lemma periscope_sun (ω : w.Eval) (x : State N.gen A) :
    N.periscope v ω (N.sun w x) = N.fiberSun (ω.expand v) x := by
  rw [← (N.restricts hw).sun, N.periscope_res hw _ (Good.reg_sun ..), Good.eval_sun]

lemma periscope_zero (ω : w.Eval) (A) :
    N.periscope v ω (0 : State (N.loc w) A) = 0 := by
  rw [← (N.restricts hw).zero, N.periscope_res hw _ ((N.evalGood v).reg_zero _),
      (N.evalGood v).eval_zero]

lemma periscopeGood :
    EvalGood (N.loc w) w.law (fun ω => N.fiber (ω.expand v)) N.reg (N.periscope v) := by
  have p := N.evalGood v
  have q := N.evalGood w
  have r := N.restricts hw
  refine
    { split_base := q.split_base
      split_fiber := fun _ => p.split_fiber _
      control_base := q.control_base
      control_fiber := fun _ => p.control_fiber _
      reg_zero := q.reg_zero
      reg_push := q.reg_push
      reg_tens := q.reg_tens
      reg_interp := q.reg_interp
      reg_warm := q.reg_warm
      reg_split := q.reg_split
      dense_reg := q.dense_reg
      eval_zero := N.periscope_zero hw
      eval_push := ?_
      eval_tens := ?_
      eval_interp := ?_
      eval_warm := ?_
      eval_split := ?_
      dist_continuous := ?_
      integral_dist_sq := ?_
      closed_box := ?_
      dense_eval := ?_ }
  · intro ω _ _ e x hx
    obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
    rw [← r.push, N.periscope_res hw _ (p.reg_push _ a), N.periscope_res hw _ a, p.eval_push _ _ a]
  · intro ω _ _ x y hx hy
    obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
    obtain ⟨y,b,rfl⟩ := N.exists_reg_res hw hy
    rw [← r.tens, N.periscope_res hw _ (p.reg_tens a b), N.periscope_res hw _ a,
      N.periscope_res hw _ b, p.eval_tens _ a b]
  · intro ω _ x y t hx hy
    obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
    obtain ⟨y,b,rfl⟩ := N.exists_reg_res hw hy
    rw [← N.res_interp hw, N.periscope_res hw _ (p.reg_interp t a b), N.periscope_res hw _ a,
      N.periscope_res hw _ b, p.eval_interp _ t a b]
  · intro ω _ x t hx
    obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
    rw [← r.warm, N.periscope_res hw _ (p.reg_warm _ a), N.periscope_res hw _ a, p.eval_warm _ _ a]
  · intro ω _ _ x hx
    obtain ⟨x,a,rfl⟩ := N.exists_reg_res hw hx
    rw [N.periscope_res hw _ a, p.eval_split _ a, N.split_res hw,
      N.periscope_res hw _ (p.reg_split a).1, N.periscope_res hw _ (p.reg_split a).2]
  · intro _ x y hx hy
    simpa only [N.periscope_dist hw _ hx hy] using q.dist_continuous hx hy
  · intro _ x y hx hy
    simpa only [N.periscope_dist hw _ hx hy] using q.integral_dist_sq hx hy
  · intro A M
    convert q.closed_box A M using 1
    ext x
    apply and_congr_right
    intro hx
    refine forall_congr' fun ω => ?_
    have d := N.periscope_dist hw ω hx (q.reg_zero _)
    rw [N.periscope_zero hw, q.eval_zero] at d
    rw [d]
  · intro ω A
    apply (p.dense_eval _ _).mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,r.reg hx,N.periscope_res hw _ hx⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
