module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.InSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ClosedCuts
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.SbScoreCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Threshold

/-! Closure properties. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith
open scoped Ac

variable {R : Arith} {K : LabelKit} [HaveSys] [Coherent R] [R.NeutralTensor] {N : Sky K R}
    (G : GLift N) {A B : Lab K} {x : State N.gen A} {y : State N.gen B}
    {U : R.wires.Sub}

private def keep (U : R.wires.Sub) (X : R.N) : (R.ofN X).Cut → Prop :=
  fun p => U.mem (X := X) p

omit [HaveSys] in
private lemma keep_closed (h : U.AttainClosed) (X : R.N) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.ClosedCuts (keep U X) where
  closed := h.metricClosed X
  bot := U.bot
  top := U.top
  sup := U.sup
  inf := U.inf

private abbrev r (t : PosReal) (A : Lab K) : R.N := (G.regs t).onNeutral A

private def joiner (t) (A B) : IsoA (r G t A ⊗ₒ r G t B) (r G t (A.prod B)) :=
  (G.regs t).onNeutral.mul A B

private lemma tensor_ge (t) (s : ℝ) :
    (G.flag t (x ⊗ₑ y)).ge s = (R.wires.map (joiner G t A B).hom
      (((G.flag t x).toScore.tensor (G.flag t y).toScore).ge s)) := by
  unfold flag
  rw [(G.gen t).map_tens, Row.toScore_act, Row.toScore_mul]
  rfl

variable {G}

public theorem inSub_push (g : Lab.Gate A B) (h : G.InSub U A x) :
    G.InSub U B (push g x) := by
  intro t s
  let e : IsoA (r G t A) (r G t B) := (G.regs t).onNeutral.map g
  rw [flag, (G.gen t).map_push, Row.toScore_act]
  exact U.map e.hom (h t s)

public theorem inSub_tens (hc : U.AttainClosed) (h : G.InSub U A x) (k : G.InSub U B y) :
    G.InSub U _ (x ⊗ₑ y) := by
  intro t s
  rw [tensor_ge]
  apply U.map
  have c := keep_closed hc (r G t A ⊗ₒ r G t B)
  change keep U _ _
  refine c.ge ?_ s
  intro v
  rw [Score.gt_tensor]
  refine c.join fun a => c.join fun b => c.join fun _ => ?_
  have z := U.rect (h t a) (k t b)
  rw [R.wires_rect] at z
  exact z

public theorem inSub_interp (hc : U.AttainClosed) {w : State N.gen A}
    (h : G.InSub U A x) (k : G.InSub U A w)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : G.InSub U A (interp x w a) := by
  intro t s
  rw [flag_interp]
  exact (keep_closed hc (r G t A)).interp (h t) (k t) ha s

public theorem inSub_dilate [IsCone N.gen] (hc : U.AttainClosed)
    (h : G.InSub U A x) (a : ℝ) : G.InSub U A (dilate a x) := by
  intro t s
  rw [flag_dilate, Score2.dilate_eq]
  exact (keep_closed hc (r G t A)).scale (h t) a s

omit [R.NeutralTensor] in
private lemma dist_flag (t) (x w : State N.gen A) :
    dist (G.flag t x) (G.flag t w) = √t.val * dist x w := by
  rw [← Real.sqrt_sq dist_nonneg, dist_flag_sq, Real.sqrt_mul t.prop.le,
    Real.sqrt_sq dist_nonneg]

public theorem closed_inSub (G : GLift N) (hc : U.AttainClosed) (A) :
    IsClosed {x | G.InSub U A x} := by
  unfold InSub
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun t =>
    (Score2.isClosed_forall_ge_mem (keep_closed hc (r G t A)).closed).preimage
      (f := G.flag t) ?_
  apply LipschitzWith.continuous (K := ⟨√t.val, Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  exact fun x w => (dist_flag t x w).le

public theorem inSub_of_ne (hc : U.AttainClosed)
    (h : ∀ t s, s ≠ 0 → U.mem (X := (G.regs t).onNeutral A) ((G.flag t x).ge s)) :
    G.InSub U A x := by
  intro t s
  by_cases hs : s = 0
  · subst s
    apply (keep_closed hc (r G t A)).closed.mem_of_tendsto ((G.flag t x).tendsto_ge_left 0)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h t u (ne_of_lt hu)
  exact h t s hs

private lemma tensor_zero_ge (G : GLift N) (B : Lab K) (t) (s : ℝ) :
    (G.flag t (x ⊗ₑ (0 : State N.gen B))).ge s =
      R.wires.map (joiner G t A B).hom
        (R.wires.ten.cyl (X := r G t A) (r G t B) ((G.flag t x).ge s)) := by
  rw [tensor_ge, G.flag_zero, R.wires_cyl]
  rw [Score2.toScore_zero, Score.tensor, IndepPair.tensor_zero]
  rfl

private lemma mass (G : GLift N) (t) (A : Lab K) :
    R.wires.mass (r G t A) = 1 := by
  rw [← (G.regs t).onNeutral_rank A]
  exact (len R.G).sb_top _

open ArithmeticShtukas.Horizontal

public theorem inSub_erase [G.Sound] (hc : U.AttainClosed)
    (h : ∀ ε > (0 : ℝ), ∃ C, ∃ y, G.InSub U (A.prod C) y ∧ dist y (x ⊗ₑ 0) ≤ ε) :
    G.InSub U A x := by
  apply inSub_of_ne hc
  intro t s hs
  apply hc
  intro ε he
  have ht := Real.sqrt_pos.mpr t.prop
  obtain ⟨C, y, hy, dy⟩ := h _ (div_pos (stepBound_pos hs (half_pos he)) ht)
  let z := (G.flag t y).ge s
  let e := joiner G t A C
  refine ⟨r G t C, R.wires.map e.inv z, ?_, U.map e.inv (hy t s), ?_⟩
  · rw [mass]; exact one_pos
  · rw [← R.wires.dist_map_hom e, R.wires.map_hom_inv, mass, mul_one]
    have eq := tensor_zero_ge (x := x) G C t s
    rw [← eq, dist_eq_rdist]
    refine (threshold (G.law_flag t _) (G.law_flag t y) hs (half_pos he) ?_).trans_lt
      (half_lt_self he)
    rw [dist_comm, dist_flag]
    exact (le_div_iff₀' ht).mp dy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
