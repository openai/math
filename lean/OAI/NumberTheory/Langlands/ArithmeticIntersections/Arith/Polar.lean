module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixProof

/-!
# Emitter pair to receiver mark

Inclusion or disjointness at the specialized emitting pair gives respectively
a full or a zero evaluated loss at the receiving mark, at this duration.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place
open scoped Ac

variable {R S : Arith}

private theorem len_top {w : Place S} (e : w.Eval) {X} (h : w.IsLocal X) :
    e.len (⊤ : Sb X).obj = e.len X :=
  e.subrank_top h

theorem Place.SectorOf.trace_part {v w : Place S} [S.Grouping] [S.GroupingEval]
    (s : w.SectorOf v) {e : v.Eval} (p : e.Picks w)
    (X : S.C) (t : ℝ) :
    (e.part w).trace X t = e.trace X t := by
  unfold Eval.trace
  have h := s.len_partOut p (⊤ : Sb (v.reduce (-t) 0 X))
  rwa [s.partOut_push_top,len_top _ (w.isLocal_reduce ..),
    len_top _ (v.isLocal_reduce ..)] at h

variable {v w : Place S} [S.Grouping] [S.GroupingEval]

private theorem markTrace (s : w.SectorOf v) {e : v.Eval} (p : e.Picks w)
    {A Z} {f : Mor A Z} (epi : f.Epic) (Y : Sb A) (t : ℝ) :
    let F := w.reduce (-t) 0
    (F.sub Y ≤ F.sub f.ker → e.Lower (f.push Y) t) ∧
    (F.sub f.ker ⊔ F.sub Y = ⊤ → e.trace (f.push Y).quot t = 0) := by
  intro F
  let := PrefixKit.proved S
  have ex : F.RightExact := w.reduce_rightExact _ _
  have hz : w.IsLocal (F Z) := w.isLocal_reduce ..
  have loss := (e.part w).len_reduce_sub (-t) 0 (f.push Y)
  change (e.part w).len (F.sub _).obj = _ at loss
  rw [ex.sub_push, zero_sub, neg_neg] at loss
  have zero : (F.map f).push (F.sub f.ker) = ⊥ := by
    rw [← ex.sub_push, Mor.push_ker, AF.sub_bot]
  constructor
  · intro h
    have z := bot_unique (((F.map f).push_mono h).trans_eq zero)
    rw [z,s.trace_part p,s.trace_part p] at loss
    exact (sub_eq_zero.mp (loss.symm.trans ((e.part w).subrank_bot hz))).symm
  intro h
  have u : (F.map f).push (F.sub Y) = ⊤ := by
    rw [← bot_sup_eq (a := (F.map f).push (F.sub Y)), ← zero, ← Mor.push_sup, h,
      Mor.push_top, (ex f.exact_ker epi).2.range]
  rw [u,len_top _ hz] at loss
  rw [← s.trace_part p]
  exact (sub_eq_self.mp loss.symm)

theorem polar_mark (s : w.SectorOf v) {e : v.Eval} (p : e.Picks w)
    {u : Place R} {r : Reversal R S} (h : r.Reflects u w)
    (g : Specialization u) [g.Good] (t : ℝ)
    {A : R.Bundle} (X Y : A.Cut)
    (rx : (r.bundle A).Rational (r.cut X)) (ry : (r.bundle A).Rational (r.cut Y))
    {Z} {f : Mor (r.bundle A).obj Z} (epi : f.Epic)
    (ker : f.ker = (r.bundle A).sat (r.cut X)) :
    let m := f.push ((r.bundle A).sat (r.cut Y))
    (g.sp 0 t A X ≤ g.sp 0 t A Y → e.Lower m t) ∧
    (g.sp 0 t A X ⊓ g.sp 0 t A Y = ⊥ → e.trace m.quot t = 0) := by
  have q := markTrace s p epi ((r.bundle A).sat (r.cut Y)) t
  dsimp only at q
  rw [ker, ← (h.spec g).sp_of_sat _ _ rx, ← (h.spec g).sp_of_sat _ _ ry,
    ← h.windowCut_sp g (zero_add _) (add_neg_cancel _),
    ← h.windowCut_sp g (zero_add _) (add_neg_cancel _), ← h.windowCut_inf,
    h.windowCut_le_windowCut] at q
  exact ⟨q.1,fun a => q.2 (by rw [a, h.windowCut_bot])⟩

theorem polar_cross (s : w.SectorOf v) {e : v.Eval} (p : e.Picks w)
    {u : Place R} {r : Reversal R S} (h : r.Reflects u w)
    (g : Specialization u) [g.Good] {t : ℝ} (ht : 0 ≤ t)
    {A : R.Bundle} (X Y : A.Cut)
    {U V : (r.bundle A).Cut} (a : U = r.cut X) (b : V = r.cut Y)
    (rx : (r.bundle A).Rational U) (ry : (r.bundle A).Rational V)
    {Z} {f : Mor (r.bundle A).obj Z} (epi : f.Epic)
    (ker : f.ker = (r.bundle A).sat U) {x} (rank : R.rank X.obj = x) :
    let m := f.push ((r.bundle A).sat V)
    let d := u.len (g.sp 0 t A X ⊓ g.sp 0 t A Y).obj
    (t * x ≤ d → e.Lower m t) ∧
    (d ≤ 0 → e.trace m.quot t = 0) := by
  subst U V x
  have q := polar_mark s p h g t X Y rx ry epi ker
  dsimp only
  constructor
  · intro j
    apply q.1
    refine inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left ?_)
    change R.deg _ ≤ R.deg _
    rw [← u.weight_mul_len, ← u.weight_mul_len, g.len_sp, width, sub_zero, max_eq_left ht]
    exact mul_le_mul_of_nonneg_left j u.weight_pos.le
  · intro j
    apply q.2
    symm
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [rk_sb_bot]
    change R.deg _ ≤ _
    rw [← u.weight_mul_len]
    exact mul_nonpos_of_nonneg_of_nonpos u.weight_pos.le j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
