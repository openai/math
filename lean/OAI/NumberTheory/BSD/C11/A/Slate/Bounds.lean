module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Split
public import OAI.NumberTheory.BSD.C11.A.Slate.Diamond
public import OAI.NumberTheory.BSD.Prob.Law.Square
public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeAPI
public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeLaw
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.C05.Flags.Grading
import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-!
# Variance bounds
-/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

lemma Law.eVar_le_of_call {m n : Law} (hmass : m.mass = n.mass) (hmean : m.mean = n.mean)
    (hc : m.call ≤ n.call) : m.eVar ≤ n.eVar := by
  have h := Law.eSecond_le hc (Law.put_le_of_call_le hmass hmean hc)
  have e : m.avg = n.avg := by rw [Law.avg, Law.avg, hmean, hmass]
  rw [m.eSecond_eq, n.eSecond_eq, hmass, e] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

namespace C11.Slate.LawSpec

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι : Type}
variable {S : Slate X ι} {β : Set.Ioc (0:ℝ) 1}
variable (hs : S.LawSpec β)
include hs

lemma eVar_le (w : Word X ι) (x : QCol w.axis)
    (hc : ((S.col w).base.probe x).RegularUSC)
    {a b : w.obj.Cut} (ha : (S.col w).base.reg a) (hb : (S.col w).base.reg b) (hab : a ≤ b) :
    (((S.col w).base.probe x).lawBetween a b).eVar ≤ (S.bLaw w x a b).eVar := by
  apply Law.eVar_le_of_call
  · rw [hc.mass_lawBetween ha hab hb, hs.mass w x ha hb hab]
  · rw [hc.mean_lawBetween ha hab hb, hs.mean w x ha hb hab]
  · rw [hc.call_lawBetween ha hab hb]
    exact hs.call_le w x ha hb hab

lemma bound [BridgeGrade] (w : Word X ι) (x : QCol w.axis) {g : Grading w.obj.Cut}
    (hg : ((S.col w).base.probe x).GradingRegular g)
    (hf : (((S.col w).base.probe x).graded hg).Finite) :
    (∀ j, (S.bLaw w x (g.lo j) (g.hi j)).Sq) ∧
    S.c w x + (β : ℝ) * ∑ j, (S.bLaw w x (g.lo j) (g.hi j)).second ≤
     2 * (((S.col w).base.probe x).graded hg).energy := by
  obtain ⟨M, _, i, H, hi, hc, ha, hb, h⟩ := hs.model w x
  have ⟨hfin, he⟩ := (BridgeGrade.grade_unshifted hb hi ha β.2.1 hg).energy
    (g.pieces_embed hi) β.2.1 hf
  have heq : (H.graded (ha.imageRegular hi hg)).law = ∑ j, S.bLaw w x (g.lo j) (g.hi j) := by
    rw [hc.law_graded]
    exact Finset.sum_congr rfl fun j _ => (h _ _ (hg j).1 (hg j).2 (g.le j)).symm
  have hsq := hfin.sq_law
  rw [heq, Law.sq_sum] at hsq
  rw [← hfin.second_law, heq, Law.second_sum hsq] at he
  exact ⟨fun j => hsq j (Finset.mem_univ _), he⟩

lemma whole_sq (w : Word X ι) (x : QCol w.axis)
    (hf : ((S.col w).base.probe x).Finite) :
    (S.bLaw w x ⊥ ⊤).Sq := by
  obtain ⟨M, _, i, H, hi, -, -, hb, h⟩ := hs.model w x
  rw [h _ _ (S.col w).base.reg_bot (S.col w).base.reg_top bot_le,
    hi.bot, hi.top]
  exact (hb.energy hi β.2.1 hf).1.sq_law

lemma bLaw_zero (w : Word X ι) {a b : w.obj.Cut}
    (ha : (S.col w).base.reg a) (hb : (S.col w).base.reg b) (hab : a ≤ b) :
    S.bLaw w 0 a b = (1 : Law).amp (len b - len a) := by
  let D := (S.col w).base.probe 0
  have hd (t) : D.d t = 0 := by simp [D]
  have hg : D.Bound 0 := by
    intro P _
    have h : D.spread P = 0 := by simp [Degree.spread, spread, layer, hd]
    rw [Degree.obj, h]
    exact sub_nonpos.mpr (by positivity)
  have hc : S.c w 0 = 0 := by simp [Slate.c]
  obtain ⟨M, _, i, H, hi, -, hm, hbridge, h⟩ := hs.model w 0
  obtain ⟨hf, he⟩ := hbridge.energy hi β.2.1 hg.finite
  have hH : H.Bound 0 := by
    rw [hc, zero_add] at he
    have hh : 2 * H.energy ≤ 0 :=
      nonpos_of_mul_nonpos_right (he.trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hg.energy_le)) β.2.1
    intro P hP
    exact (hf.bound P hP).trans (by linarith only [hh])
  have opt (t) (ht : D.reg t) (h₁ : i a ≤ i t) (h₂ : i t ≤ i b) :
      H.OptBetween (i a) (i b) 0 (i t) := by
    refine .of_max (hm _ ht).1 h₁ h₂ (fun y hy _ _ => ?_)
    have hy' := hH.growth _ (H.simple_ind hy)
    rw [H.spread_ind] at hy'
    rw [(hm _ ht).2.trans (hd _)]
    simpa using hy'
  rw [h a b ha hb hab, H.lawBetween_of_opts (opt _ hb (hi.mono hab) le_rfl)
    (opt _ ha le_rfl (hi.mono hab)), Law.dirac_zero, hi.len_eq, hi.len_eq, one_mul, one_mul]

end C11.Slate.LawSpec

namespace Degree

variable {L : Type*} [RankLat L] {D : Degree L}
variable {g : Grading L} (hg : D.GradingRegular g)
variable (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i)
include hs

lemma put_graded_of_splits : (D.graded hg).put = D.put := by
  funext t
  rw [put_eq, put_eq, D.call_graded_of_splits hg hs, d_graded_top, g.total_gr]

lemma finite_graded_iff_of_splits : (D.graded hg).Finite ↔ D.Finite :=
  finite_iff_of_call_eq (D.call_graded_of_splits hg hs) (D.put_graded_of_splits hg hs)

lemma Finite.energy_graded_of_splits (hf : D.Finite) : (D.graded hg).energy = D.energy :=
  hf.energy_eq (D.call_graded_of_splits hg hs) (D.put_graded_of_splits hg hs)

end Degree
end OAI.NumberTheory.BSD
