module

public import OAI.NumberTheory.BSD.C08.Induce.API
public import OAI.NumberTheory.BSD.C08.Replace.MObj
public import OAI.NumberTheory.BSD.C08.Replace.Descend
public import OAI.NumberTheory.BSD.C08.Replace.Call
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C08.Pose.Price

/-!
# Applying induction to build term model

Diagram structure and estimates for replacement by a code interval.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function Filter Topology OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}

theorem MObj.inductionLaw [A.Ambient] [R.Rich] [InduceAPI] (x : MObj R) :
    x.masks.InductionLaw R := x.good.induce x.full

namespace C08.Replace

variable (x : MObj R) (c : ℝ) {C X : A.Bundle} (P : C.Pose X)

/-- Model at a single index. -/
structure Model where
  code_lo : R.Code C P.lo
  code_hi : R.Code C P.hi
  obj : RDiag A pr
  frame : Frame (x.x.rten C) obj c
  lo (v : RV) : (frame.pose v).lo = x.masks.liftRF R C P.lo (move c v)
  hi (v : RV) : (frame.pose v).hi = x.masks.liftRF R C P.hi (move c v)

namespace Model

variable [A.Ambient] [R.Rich] [InduceAPI]

theorem nonempty (hl : R.Code C P.lo) (hh : R.Code C P.hi) :
    Nonempty (Model x c P) := by
  have h := x.inductionLaw
  obtain ⟨_, F, lo, hi⟩ := Frame.build c _ _ (h.mono hl hh P.le)
    (h.good hl) (h.good hh) (h.natural hl) (h.natural hh)
  exact ⟨⟨hl,hh,_,F,lo,hi⟩⟩

variable {x c P} (M : Model x c P)

theorem arrow {y : MObj R} (N : Model y c P)
    (f : x.x ⟶ᴰ y.x) (hf : x.masks.Respects y.masks f) :
    ∃ g : M.obj ⟶ᴰ N.obj, ∀ v,
      (M.frame.pose v).Desc (N.frame.pose v) ((f.rten C.id).app (move c v)) (g.app v) := by
  refine M.frame.arrow N.frame _ (fun v => ⟨?_,?_⟩)
  · rw [M.lo, N.lo]
    exact x.inductionLaw.morphism y.good y.full hf M.code_lo _
  · rw [M.hi, N.hi]
    exact x.inductionLaw.morphism y.good y.full hf M.code_hi _

section
omit [A.Ambient] [R.Rich] [InduceAPI]

theorem tape_lo (w : ℝ) :
    (M.frame.tape w).lo = x.masks.tapeLift R (w+c) C P.lo := M.lo _

theorem tape_hi (w : ℝ) :
    (M.frame.tape w).hi = x.masks.tapeLift R (w+c) C P.hi := M.hi _

theorem slot_lo (B : Box) (w : ℝ) :
    (M.frame.slot B w).lo = x.masks.liftBag R B .full (w+c) C P.lo := M.lo _

theorem slot_hi (B : Box) (w : ℝ) :
    (M.frame.slot B w).hi = x.masks.liftBag R B .full (w+c) C P.hi := M.hi _

end

theorem neutral (w : ℝ) : (M.obj.tape w).Neutral := by
  apply Bundle.Pose.IsClear.neutral (P := M.frame.tape w)
  constructor
  · rw [M.tape_lo]
    exact x.inductionLaw.tape_clear M.code_lo _
  · rw [M.tape_hi]
    exact x.inductionLaw.tape_clear M.code_hi _

theorem top : M.frame.Top x.x.rho C.rank (C.D.lawOn P.hi) where
  nonneg := x.x.rho_nonneg
  rho := x.x.rho_rten C
  clear w := by rw [M.tape_hi]; exact x.inductionLaw.tape_clear M.code_hi _
  comap p _ _ h := by
    rw [M.tape_hi, M.tape_hi]
    exact x.inductionLaw.tape_rad M.code_hi p _
  tape_len w := by
    rw [M.tape_hi, C.closed_D.call_lawOn P.good_hi]
    exact x.inductionLaw.tape_length M.code_hi _
  slot_len B w := by
    rw [M.slot_hi, C.closed_D.mass_lawOn P.good_hi, ← x.pre.slot_rank B (w+c)]
    exact (x.inductionLaw.full B).length M.code_hi _
  eval_len B w := by
    rw [M.tape_hi, C.closed_D.call_lawOn P.good_hi]
    exact x.inductionLaw.eval_length M.code_hi _ _

theorem tape_rank (w : ℝ) :
    (M.obj.tape w).rank = x.x.rho * ((C.D.lawOn P.hi).call (-(w+c)) -
      (C.D.lawOn P.lo).call (-(w+c))) := by
  rw [mul_sub, ← M.top.tape_len, C.closed_D.call_lawOn P.good_lo,
    ← x.inductionLaw.tape_length M.code_lo, ← M.tape_lo,
    Bundle.Pose.len_hi, add_sub_cancel_right]

omit [R.Rich] [InduceAPI] in
include M in
theorem pre : (x.x.rten C).Pre V := x.pre.rten M.code_hi.neutral

omit [R.Rich] [InduceAPI] in
theorem law : M.obj.RLaw :=
  M.frame.law M.pre.toRLaw

variable [SlotAPI]

theorem deep [SharpAPI] : Deep V M.obj := by
  intro B p a b h
  have hd := M.pre.depth B p (add_le_add_left h c)
  rw [add_sub_add_right_eq_sub] at hd
  refine (M.frame.srad B p h).depth hd ?_ ?_
  · rw [M.slot_lo, M.slot_lo]; exact (x.inductionLaw.full B).rad M.code_lo p _
  · rw [M.slot_hi, M.slot_hi]; exact (x.inductionLaw.full B).rad M.code_hi p _

theorem cross (p : pr) {t B D} (h : CrossSpec p t B D) :
    M.frame.CrossDesc (V.place p) t B D := by
  have hc := M.pre.hasCross p h
  refine M.frame.crossDesc hc (fun w => ⟨?_,?_⟩)
  · rw [← Bundle.Pose.spec_lo, ← Bundle.Pose.spec_lo, M.slot_lo, M.slot_lo]
    exact (x.inductionLaw.cross M.code_lo p hc _).le
  · rw [← Bundle.Pose.spec_hi, ← Bundle.Pose.spec_hi, M.slot_hi, M.slot_hi]
    exact (x.inductionLaw.cross M.code_hi p hc _).le

end Model
end C08.Replace

/-! ## Model estimates over a run -/

namespace Rot.Run

open C08.Replace

variable [A.Ambient] [R.Rich] [InduceAPI]
variable {I : Type} {u : Ultrafilter I} {c : I → ℝ} {C X X' : I → A.Bundle}
variable {P : ∀ i, (C i).Pose (X i)} {P' : ∀ i, (C i).Pose (X' i)}
variable (h : R.Run u c 0 P P')
variable {x : MObj R} (M : ∀ i, Model x (c i) (P i))
include h

theorem tape_rank (w : ℝ) :
    Tendsto (fun i => ((M i).obj.tape w).rank) u (𝓝 (x.x.tape w).rank) := by
  rw [x.pre.tape_rank]
  exact ((h.call w).const_mul _).congr fun i => ((M i).tape_rank w).symm

omit [A.Ambient] [R.Rich] [InduceAPI] in
private theorem small :
    Tendsto (fun i => x.x.rho * ((C i).D.lawOn (P i).hi).put (-c i)) u (𝓝 0) := by
  simpa using h.put_hi.const_mul x.x.rho

theorem split {p q : pr} (hne : p ≠ q) {a b w : ℝ}
    (ha : a ≤ w) (hb : b ≤ w) (e : a+b = w) :
    Tendsto (fun i => ((M i).obj.tape w).rank -
      len (((M i).obj.trad p ha).fiber.desc ((M i).obj.trad q hb).fiber).range)
      u (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => sub_nonneg.mpr (Obj.Cut.len_le_vol _)) ?_
    (h.small (x := x))
  exact h.eventually_nonneg.mono fun i hi => (M i).top.split_miss (M i).pre hne hi ha hb e

variable [SlotAPI]

theorem period (p : pr)
    {s : Finset Band} {a : ℝ} (hs : Band.Parts s a (a + logp p))
    {g : ℝ} (hg : 0 < g) (t : ℝ) :
    Tendsto (fun i => defect (M i).obj (V.place p) t
      (fun i : s => ⟨i,g,hg⟩) (g * logp p)) u (𝓝 0) := by
  have l := (h.small (x := x)).const_mul (max t 0)
  rw [mul_zero] at l
  exact squeeze_zero' (.of_forall fun _ => defect_nonneg ..)
    ((h.esc.eventually (eventually_gt_atTop 0)).mono fun i hi =>
      (M i).top.period_parts (M i).pre hi ((M i).top.reduced _) hs hg t) l

theorem put_slot [SharpAPI] (B : Box) (w : ℝ) :
    ∃ t, Tendsto (fun i => ((M i).obj.slot B w).put t) u (𝓝 0) := by
  obtain ⟨p⟩ := V.exists_prime
  have l := (h.small (x := x)).const_mul (B.depthHi p B.m)
  rw [mul_zero] at l
  refine ⟨_, squeeze_zero ?_ (fun i =>
    (M i).top.slot_negative (M i).deep (M i).neutral B p w) l⟩
  exact fun i => ((M i).obj.slot B w).put_nonneg _

end Rot.Run
end OAI.NumberTheory.BSD
