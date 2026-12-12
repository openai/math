module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
import OAI.NumberTheory.Transcendence.IteratedPeriods.CoordinateWeights
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding

/-!
# Tensor flags

Compatibility of wt with the Hodge and weight filtrations.
Uses IteratedPeriods.CoordinateWeights for weights; FlagGeneration.Common.Frames
for Hodge.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds Matrix

open FlagInterpolation
variable {n r : Type} [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]
variable {M : MHS n} {N : MHS r}
variable {a : n → ℤ} {b : r → ℤ} {P : GL n ℂ} {Q : GL r ℂ}

lemma step_W_std (k j : ℤ) :
    (MHS.step n k).W j = std (fun _ => -(k+k)) (-j) := by
  change (if k+k ≤ j then _ else _) = _
  split
  · exact (std_top.mpr (fun _ => by omega)).symm
  · exact (std_bot.mpr (fun _ => by omega)).symm

lemma step_F_push (k : ℤ) (g : GL n ℂ) :
    (MHS.step n k).F = push g.val (std (fun _ => k)) := by
  funext p
  change (if p ≤ k then ⊤ else ⊥) = ((std (fun _ => k)) p).map _
  rw [← glSub_eq_map]
  split
  · rw [std_top.mpr (fun _ => ‹_›), OrderIso.map_top]
  · rw [std_bot.mpr (fun _ => by omega), OrderIso.map_bot]

lemma sum_W_std {j : ℤ}
    (h : M.W j = std (-a) (-j))
    (t : N.W j = std (-b) (-j)) :
    (M.sum N).W j = std (-Sum.elim a b) (-j) := by
  ext v
  rw [MHS.sum_W, h, t, mem_sumSub, mem_std, mem_std, mem_std, Sum.forall]
  rfl

lemma eval_W_std (h : ∀ j, M.W j = std (-a) (-j)) (e : TensorExpr) (j) :
    (M.eval e).W j = std (-(wt e a)) (-j) := by
  have hm := M.sys_hasMHS
  ext v
  rw [← (hm.eval e).W_eq, mem_std]
  simp only [Pi.neg_apply, neg_lt_neg_iff]
  refine OAI.NumberTheory.Transcendence.IteratedPeriods.mem_eval_weightFiltration_iff (a := a) ?_ hm.isMHS e j v
  intro k x
  rw [hm.W_eq, h, mem_std]
  simp only [Pi.neg_apply, neg_lt_neg_iff]

lemma sum_F_push (h : M.F = push P.val (std a))
    (t : N.F = push Q.val (std b)) :
    (M.sum N).F = push (glSum (P,Q)).val (std (Sum.elim a b)) := by
  change (fun i => sumSub (M.F i) (N.F i)) = _
  rw [h, t]
  exact FlagGeneration.plus_framed ..

lemma tens_F_push (h : M.F = push P.val (std a))
    (t : N.F = push Q.val (std b)) :
    (M.tens N).F = push (glTens (P,Q)).val (std (fun i => a i.1 + b i.2)) := by
  change convSub vecTensor M.F N.F = _
  rw [h, t]
  exact FlagGeneration.tensor_framed ..

lemma dual_F_push (h : M.F = push P.val (std a)) :
    M.dual.F = push (glDual P).val (std (-a)) := by
  change FlagGeneration.dualF M.F = _
  rw [h]
  exact FlagGeneration.dual_framed ..

lemma eval_F_push (h : M.F = push P.val (std a)) (e : TensorExpr) :
    (M.eval e).F = push (e.eval P).val (std (wt e a)) := by
  induction e with
  | x => exact h
  | one => exact step_F_push ..
  | plus _ _ ih jh => exact sum_F_push ih jh
  | tens _ _ ih jh => exact tens_F_push ih jh
  | dual _ ih => exact dual_F_push ih

end OAI.AlgebraicGeometry.ZilberPink.Period
