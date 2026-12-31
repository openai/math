module

public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.EN.World.SplitCost
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.EShift
import Mathlib.Tactic.LinearCombination

/-!
# Cost and grading

`Wv:pressure:grading`. Also the joint case for references which split
**after** heating (as used for `Wv:pressure:sorting`).
-/

public section

namespace OAI.NumberTheory.Langlands.EN.World

open Langlands

open WorldLaw Langlands.Lab _root_.Filter

variable {K : LabelKit} {A B : Lab K} {V : Type}
  (W : World K V) [WorldLaw W] {S : RefSpec V} (hs : S.Valid W.wt) {t : ℝ}

lemma height_readLine (p : Piece A B) (t : ℝ) :
    W.height (readLine W.gen p t) = 0 := by
  rw [readLine, height_push, height_tens, anchor, height_warm, height_zero, height_zero, add_zero]

lemma height_tag (p : Piece A B) : W.height (tag W.gen p) = 0 := W.height_readLine p 1

lemma height_heat (p : Piece A B) (x : State W.gen A) (t : ℝ) :
    W.height (heat p x t) ≤ W.height x := by
  rcases le_total t 0 with ht | ht
  · rw [heat_nonpos _ _ ht]
  rw [heat_eq_coneAdd_readLine _ _ ht]
  refine ((W.goodHeight A).goodCost.coneAdd_le ..).trans_eq ?_
  rw [W.height_readLine, add_zero]

lemma cost_readLine (p : Piece A B) (z : W.Refs S A) (ht : 0 ≤ t) :
    W.cost S z (readLine W.gen p t) = ↑(t * ∑ i, S.w i * entropy p (z i)) := by
  simp only [cost_def, height_readLine, Solar.J_readLine _ _ _ ht, mul_neg, mul_left_comm _ t,
    Finset.sum_neg_distrib, ← Finset.mul_sum, zero_sub, EReal.coe_neg, neg_neg]

include hs

lemma cost_heat (p : Piece A B) (z : W.Refs S A) (x : State W.gen A) (ht : 0 ≤ t) :
    W.cost S z (heat p x t) ≤ W.cost S z x + ↑(t * ∑ i, S.w i * entropy p (z i)) := by
  rw [heat_eq_coneAdd_readLine _ _ ht, ← W.cost_readLine _ _ ht]
  exact (W.good_cost hs z).coneAdd_le ..

lemma cost_heat_refs (p : Piece A B) (z : W.Refs S A) (t : S.ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (x : State W.gen A) :
    W.cost S (fun i => heat p (z i) (t i)) x ≤
      W.cost S z x + ↑((∑ i, S.w i * t i) * entropy p x) := by
  rw [cost_def, cost_def, entropy_eq_neg_pairing, mul_neg, ← sub_coe_eq_add, sub_coe_sub,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ => ?_))
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Solar.J_heat _ _ _ _ (ht i)) (hs.nonneg i)

omit hs [WorldLaw W] in
private lemma cancel_shift {a b c : EReal} {r : ℝ} (h : a - ↑r + b ≤ c - ↑r) :
    a + b ≤ c := by
  rw [sub_coe_eq_add, add_right_comm, ← sub_coe_eq_add, sub_coe_le_sub_coe, sub_self,
    EReal.coe_zero, add_zero] at h
  exact h

variable [SplitCost W]

lemma cost_gradeAt (u : W.Refs S A) (v : W.Refs S B)
    (x : State W.gen (A.prod B)) (ht : 0 ≤ t) :
    W.cost S u (gradeAt x t).1 + W.cost S v (gradeAt x t).2 ≤
      W.cost S (fun i => u i ⊗ₑ v i) x := by
  have h := (W.cost_splitProj hs (fun i => u i ⊗ₑ v i) (fun _ => isSplit_tens ..) _).trans
    (W.cost_heat hs (.fst ..) _ x ht)
  rw [splitProj_heat, W.cost_tens, W.cost_warm] at h
  simp only [entropy_fst, mul_neg, Finset.sum_neg_distrib, ← sub_coe_eq_add] at h
  exact cancel_shift h

lemma cost_grade (u : W.Refs S A) (v : W.Refs S B)
    (x : State W.gen (A.prod B)) :
    W.cost S u (grade x).1 + W.cost S v (grade x).2 ≤ W.cost S (fun i => u i ⊗ₑ v i) x := by
  rw [← W.cost_tens]
  exact ((W.good_cost hs _).lsc.isClosed_preimage _).mem_of_tendsto
    ((tendsto_gradeAt x).fst_nhds.tens (tendsto_gradeAt x).snd_nhds)
    ((eventually_ge_atTop 0).mono fun t ht => by
      change W.cost S _ _ ≤ _
      rw [W.cost_tens]
      exact W.cost_gradeAt hs u v x ht)

omit hs in
lemma height_grade (x : State W.gen (A.prod B)) :
    W.height (grade x).1 + W.height (grade x).2 ≤ W.height x := by
  have h : (RefSpec.base W.wt ∅).Valid W.wt := RefSpec.valid_base wt_nonneg ∅
  simpa only [zero_tens_zero, W.cost_zero] using W.cost_grade h (fun _ => 0) (fun _ => 0) x

lemma cost_grade_of_heat (z : W.Refs S (A.prod B)) (u : W.Refs S A) (v : W.Refs S B)
    (h : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ heat (.fst ..) (z i) t = warm (u i) t ⊗ₑ v i)
    (x : State W.gen (A.prod B)) :
    W.cost S u (grade x).1 + W.cost S v (grade x).2 ≤ W.cost S z x := by
  choose t ht he using h
  have h₁ := W.cost_heat_refs hs (.fst ..) z t ht x
  rw [funext he, ← neg_neg (entropy ..), ← lon_grade_fst, mul_neg, ← sub_coe_eq_add] at h₁
  have h₂ := (W.cost_grade hs _ _ x).trans h₁
  rw [W.cost_warm_refs] at h₂
  exact cancel_shift h₂

variable {L Q T : ALab K}

lemma cost_flag (f : ALab.Flag T L Q) (z : W.Refs S L.lab) (u : W.Refs S Q.lab)
    (v : W.Refs S T.lab) (h : ∀ i, push f.coord (z i) = u i ⊗ₑ v i)
    (x : State W.gen L.lab) :
    W.cost S u (f.quot x) + W.cost S v (f.ker x) ≤ W.cost S z x := by
  rw [← W.cost_push S f.coord z x, funext h]
  exact W.cost_grade hs u v (push f.coord x)

omit hs in
lemma height_flag (f : ALab.Flag T L Q) (x : State W.gen L.lab) :
    W.height (f.quot x) + W.height (f.ker x) ≤ W.height x :=
  (W.height_grade (push f.coord x)).trans_eq (height_push ..)

lemma cost_flag_of_heat (f : ALab.Flag T L Q) (z : W.Refs S L.lab)
    (u : W.Refs S Q.lab) (v : W.Refs S T.lab)
    (h : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ push f.coord (heat f.piece (z i) t) = warm (u i) t ⊗ₑ v i)
    (x : State W.gen L.lab) :
    W.cost S u (f.quot x) + W.cost S v (f.ker x) ≤ W.cost S z x := by
  rw [← W.cost_push S f.coord z x]
  simp only [f.push_coord_heat] at h
  exact W.cost_grade_of_heat hs _ u v h _

lemma cost_flag_section [Control W.gen] (f : ALab.Flag T L Q) (z : W.Refs S L.lab)
    (u : W.Refs S Q.lab) (v : W.Refs S T.lab)
    (h : ∀ i, ∃ g : ALab.Flag T L Q,
      g.i = f.i ∧ g.p = f.p ∧ push g.coord (z i) = u i ⊗ₑ v i)
    {x : State W.gen L.lab} (hx : Capped L x) :
    W.cost S u (f.quot x) + W.cost S v (f.ker x) ≤ W.cost S z x := by
  obtain ⟨l,r,hx⟩ := hx
  let t := r-l
  have ht : 0 ≤ t := sub_nonneg.mpr hx.le
  let y := heat f.piece x t

  choose g gi gp ge using h
  have ent (i) : entropy f.piece (z i) = -lon (u i) := by
    have ep (a) : f.piece a = (g i).piece a := by simp [gp]
    rw [entropy_eq _ ((g i).piece) (fun _ _ => by rw [ep, ep]), ← entropy_coord]
    change entropy (.fst ..) (push (g i).coord _) = _
    rw [ge, entropy_fst]
  have ey (i) : push (g i).coord y = push f.coord y := by
    have eq := f.coord_push (g i) (.refl _) (.refl _) (.refl _)
      (fun _ => by rw [gp]; rfl) (fun _ _ => by rw [gi]; rfl)
      (show f.Ready y r from f.ready_heat hx le_rfl)
    have e : (Gate.refl Q.lab).prod (.refl T.lab) = .refl _ := rfl
    rwa [push_refl, e, push_refl] at eq
  have ec : W.cost S (fun i => u i ⊗ₑ v i) (push f.coord y) = W.cost S z y := by
    rw [cost_def, cost_def, height_push]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => by rw [← ey i, ← ge, Solar.J_push])
  have k := W.cost_grade hs u v (push f.coord y)
  rw [ec, f.grade_coord, f.quot_heat _ ht, f.ker_heat _ ht] at k
  have hb := k.trans (W.cost_heat hs f.piece z x ht)
  simp only [ent, mul_neg, Finset.sum_neg_distrib, ← sub_coe_eq_add, cost_warm] at hb
  exact cancel_shift hb

end OAI.NumberTheory.Langlands.EN.World
