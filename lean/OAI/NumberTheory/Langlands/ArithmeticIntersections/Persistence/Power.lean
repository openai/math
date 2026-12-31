module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System
public import OAI.NumberTheory.Langlands.PhysSG.PhysRefinement
import OAI.NumberTheory.Langlands.RegMul
import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Act
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.HorizonRange

/-! # Iterating physical refinement -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open PhysSG Arith
open scoped SG
variable {R : Arith} (S : LMS R.B)

def copies (F : Regs finiteKit.groupoid R) {A : Lab finiteKit} (x : S (F.row A)) :
    ∀ k : ℕ, S (F.row (slotCopies k A))
  | 0 => 0
  | 1 => S.act (F.iso (slotCopies.one A)) x
  | k+2 =>
    S.act (F.iso (slotCopies.cons (k+1) A))
      (S.act (F.mulIso ..) (S.mul x (copies F x (k+1))))

variable (F : Regs PhysSG R) {A : Lab finiteKit}

/-- Simultaneous versions of a point/payload, agreeing across positive
rates via the specified monoidal unpack isomorphism: on presenting a
register as a refined label of `k` copies, one gets `k` equal tensor
factors of the payload at the smaller rate. -/
def Powers (x : ∀ v, S (F.row (slot v A))) : Prop :=
  ∀ {a w k} (h : RateCopies k a w),
    S.act (F.iso (unpack h A)) (x w) = copies S (F.pull (slot a)) (x a) k

theorem Powers.of_pairs {x : ∀ v, S (F.row (slot v A))}
    (hx : ∀ {a b w : PosReal} (h : a+b=w), Pairs F h A S x) : Powers S F x := by
  intro a w k h
  induction k generalizing w with
  | zero =>
    exact False.elim ((w.2.ne) (by simpa [RateCopies] using h))
  | succ k ih =>
    cases k with
    | zero =>
      have : a = w := Subtype.ext (by simpa [RateCopies] using h)
      subst w
      rw [unpack_one, copies]; rfl
    | succ k =>
      let b : PosReal := ⟨((k : ℝ)+1) * a,mul_pos (by positivity) a.2⟩
      have hb : RateCopies (k+1) a b := by simp [RateCopies,b]
      have g : a+b=w := by
        refine Subtype.ext ?_
        change (a : ℝ) + ((k : ℝ)+1) * a = w
        rw [← h]
        push_cast
        ring
      have hw : x w =
          S.act (F.iso (join g A)) (S.regMul F.toSGFun (x a) (x b)) := by
        have := hx g
        rw [Pairs, pair, S.act_trans] at this
        exact this.symm
      rw [unpack_step hb g, copies]
      simp only [SGFun.iso_seq, SGFun.iso_inv, S.act_trans]
      rw [hw, S.act_symm_act,
        S.act_regMul, SGFun.iso_id, S.act_refl, ih hb, Regs.mulIso_pull, S.act_trans]
      rfl

section pairs
variable [HaveSun] [Full R] {F}
variable {v : R.Place} {a b w : PosReal} {h : a+b=w}

variable {x : ∀ c, R.generic (F.row (slot c A))}

lemma Pairs.spec (hx : Pairs F h A R.generic x) (v : R.Place) :
    Pairs F h A v.system (fun c => v.canSun (x c)) := by
  unfold Pairs at *
  rw [← v.canSun.map_mul, ← v.canSun.map_act, hx]

omit [HaveSun] in
lemma Pairs.dila (hx : Pairs F h A R.generic x) (t : ℝ) :
    Pairs F h A R.generic (fun c => dilate t (x c)) := by
  unfold Pairs at *
  rw [LMS.mul_dilate, LMS.act_dilate, hx]

omit [Full R] in
lemma Pairs.eval {x : ∀ c, v.system (F.row (slot c A))}
    (hx : Pairs F h A v.system x) (hg : ∀ c, v.sections.Good (x c)) (ω : v.Eval) :
    Pairs F h A ω.system (fun c => v.sections.rep (x c) ω) := by
  unfold Pairs at *
  rw [← (hg _).rep_mul (hg _), ← ((hg _).mul (hg _)).rep_act, hx]
end pairs

namespace System.Valid

variable {B : Base} [HaveSun] [Full B.R] {T : Meters.Script finiteKit}
    {D : System B T} {r} (h : D.Valid r)
include h

lemma power_line (A t) : Powers B.R.generic D.regs (A := A) (fun w => (D.run w).line A t) :=
  Powers.of_pairs _ _ fun g => (h.coherent.joined g).line A t

lemma power_shot (i) :
    Powers B.R.generic D.regs (A := T.shots.lab i) (fun w => (D.run w).shot i) :=
  Powers.of_pairs _ _ fun g => (h.coherent.joined g).shot i

lemma power_anchor (p A t) :
    Powers (B.prime p).system D.regs (A := A) (fun w => ((D.run w).casting p).anchor A t) :=
  Powers.of_pairs _ _ fun g => ((h.coherent.joined g).line A t).spec _

lemma power_cast (p i t) :
    Powers (B.prime p).system D.regs (A := T.shots.lab i)
      (fun w => ((D.run w).casting p).shot i t) :=
  Powers.of_pairs _ _ fun g => (((h.coherent.joined g).shot i).dila t).spec _

lemma power_sample (p) (i : T.samples.Name p) :
    Powers (B.prime p).system D.regs (A := T.samples.lab i)
      (fun w => (D.run w).sample i) :=
  Powers.of_pairs _ _ fun g => (h.coherent.joined g).sample i

variable {p : Nat.Primes} (ω : (B.prime p).Eval)

lemma power_eval_line (A t) :
    Powers ω.system D.regs (A := A) (fun w => ((D.states w p).image ω).line A t) := by
  simp only [← h.eval_line]
  apply Powers.of_pairs

  intro _ _ _ g
  refine Pairs.eval (((h.coherent.joined g).line A t).spec _) (fun w => ?_) _
  change (B.prime p).sections.Good (((D.run w).casting p).anchor A t)
  rw [h.line]
  have a := h.states w p
  exact a.sections _ (a.good.reg_warm _ (a.good.reg_zero _))

lemma power_eval_shot (i t) :
    Powers ω.system D.regs (A := T.shots.lab i)
      (fun w => (D.states w p).image ω ((D.atEval w ω).shot i t)) := by
  simp only [← h.eval_shot]
  apply Powers.of_pairs
  intro _ _ _ g
  refine Pairs.eval ((((h.coherent.joined g).shot i).dila t).spec _) (fun w => ?_) _
  exact (h.states w p).good_regular (h.shot w p i t)

lemma power_eval_sample (i : T.samples.Name p) :
    Powers ω.system D.regs (A := T.samples.lab i)
      (fun w => (D.states w p).image ω ((D.atEval w ω).sample i)) := by
  simp only [← h.eval_sample]
  apply Powers.of_pairs
  intro _ _ _ g
  refine Pairs.eval ((h.coherent.joined g).sample i) (fun w => ?_) _
  exact (h.states w p).good_regular (h.sample w p i)

end System.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
