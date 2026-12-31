module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SectorRay.Hem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Scores.ScoreTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Yield
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SharpBudget

/-! Recording the floor used to estimate the effect of sector shifts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} {G : Type} [Finite G]

structure Tuck (S : SectorRay B G) (A T : B.R.Bundle) (f : Mor A.gen T.gen) where
  floor : G → ℝ
  bound : A.Budget T f (-S.hem floor)

namespace Tuck

variable {S : SectorRay B G}
  {A T : B.R.Bundle} {f : Mor A.gen T.gen}
  {A' T' : B.R.Bundle} {f' : Mor A'.gen T'.gen}
  (u : Tuck S A T f) (u' : Tuck S A' T' f')

abbrev high := T.twist (-S.hem u.floor)

def Pays (i : G) (X : A.Cut) (t : ℝ) : Prop :=
  (S.v i).canSpec.Scores A u.high u.bound.lift X (t - u.floor i)

lemma base (i X) : u.Pays i X (u.floor i) :=
  Specialization.scores_of_nonpos (by simp)

def tensor : Tuck S (A.tensor A') (T.tensor T') (f ⊗ₐ f') where
  floor := u.floor + u'.floor
  bound := by rw [map_add, neg_add]; exact u.bound.tensor u'.bound

variable {u u'} {i : G} {X Y : A.Cut} {t r : ℝ}

lemma Pays.less (h : u.Pays i X t) (l : r ≤ t) : u.Pays i X r :=
  Specialization.Scores.smaller h (sub_le_sub_right l _)

lemma of_input {p : Mor A'.obj A.obj} {z : G → ℝ} (l : u.floor ≤ z)
    (h : A'.Budget T (A'.map A p ≫ₐ f) (-S.hem z))
    (gen : ∀ a b, (S.v i).canSpec.sp a b A X ≤
      (((S.v i).reduce a b).map p).range) :
    u.Pays i X (z i) := by
  have pos : 0 ≤ z i - u.floor i := sub_nonneg.mpr (l i)
  have k : (S.v i).VanishesTo (p ≫ₐ u.bound.lift) (z i - u.floor i) := by
    rw [(S.v i).vanishesTo_iff_budget A' u.high _ pos,Bundle.map_seq _ A,
      u.bound.map_lift,Bundle.budget_twist_right]
    apply h.mono
    rw [(S.v i).twist_neg, ← neg_add, neg_le_neg_iff,
      ← le_sub_iff_add_le, ← map_sub]
    classical
    have e : S.hem (Pi.single i (z i - u.floor i)) = (S.v i).twist (z i - u.floor i) :=
      Twist.ext (manyPath_single S.v i _)
    rw [←e]
    refine S.hem_mono (fun j => ?_)
    by_cases b : j = i
    · subst j
      rw [Pi.single_eq_same]; exact le_rfl
    · rw [Pi.single_eq_of_ne b]
      exact sub_nonneg.mpr (l j)
  intro a b m n
  exact (gen a b).trans (Mor.range_le_ker_iff.mpr (by
    rw [← AF.map_seq]; exact k m.le n))

variable [∀ i, (S.v i).canSpec.Good]

lemma Pays.sub (h : u.Pays i X t) (l : Y ≤ X) : u.Pays i Y t :=
  Specialization.Scores.sub h l

lemma Pays.tensor {X' : A'.Cut} (h : u.Pays i X t) (k : u'.Pays i X' r) :
    (u.tensor u').Pays i (X.tensor X') (t+r) := by
  let v := u.tensor u'
  have bud : (u.high.tensor u'.high).Integral v.high (aid _) := by
    have b := (T.from_twist (-S.hem u.floor)).tensor (T'.from_twist (-S.hem u'.floor))
    rw [←Bundle.budget_zero,Bundle.budget_twist_right,zero_add]
    simpa [v,Tuck.tensor,neg_add,add_comm] using! b
  have e : (u.bound.lift ⊗ₐ u'.bound.lift) ≫ₐ bud.lift = v.bound.lift := by
    apply (A.tensor A').map_injective v.high
    rw [Bundle.map_seq _ (u.high.tensor u'.high),bud.map_lift,Mor.seq_aid,
      Bundle.map_tensor,u.bound.map_lift,u'.bound.map_lift,v.bound.map_lift]
  have a := (Specialization.Scores.tensor h k).post v.high bud.lift
  rw [e, sub_add_sub_comm] at a
  exact a

omit [∀ i, (S.v i).canSpec.Good] in
lemma of_span {ι : Type*} (Z : ι → A.Cut)
    (gen : ∀ a b, a < b → ∀ K,
      (∀ j, (S.v i).canSpec.sp a b A (Z j) ≤ K) → (S.v i).canSpec.sp a b A X ≤ K)
    (pay : ∀ j, u.Pays i (Z j) t) :
    u.Pays i X t :=
  fun a b m n => gen a b m _ (fun j => pay j m n)

lemma gain [Excess B.R] [Fintype G]
    (u : Tuck S A T f) (g : S.Good)
    (hf : f.Monic) (hx : A.Rational X)
    {ι : Type*} (w : Finset ι) (m : ι → ℝ)
    (nn : ∀ j ∈ w, 0 ≤ m j) (all : ∑ j ∈ w, m j = rk X)
    (score : G → ι → ℝ)
    (pay : ∀ i b, u.floor i < b → ∃ Z ≤ X, u.Pays i Z b ∧
      ∑ j ∈ w with b ≤ score i j, m j ≤ rk Z) :
    (A.d X).toReal + 1 / Nat.card G * ∑ i, ∑ j ∈ w, score i j * m j ≤
    (T.d (f.push X)).toReal := by
  let k i := (∑ j ∈ w, score i j * m j) - u.floor i * rk X
  have a := d_harvest (fun i => (S.v i).canSpec) g.groups.coprime Finset.univ
    (B := u.high) (f := u.bound.lift) (by rw [u.bound.map_lift]; exact hf) hx k ?_
  · rw [u.bound.map_lift,Bundle.d_twist] at a
    have eq : B.R.rank (f.push X).obj = rk X := (len _).sb_push_monic hf _
    rw [eq,Twist.deg_neg,g.deg_hem,(u.bound.rational_push hx).d_eq,
      ←EReal.coe_add,EReal.toReal_coe] at a
    simp only [g.weight, k, ←Finset.mul_sum, Finset.sum_sub_distrib,←Finset.sum_mul] at a
    rw [(u.bound.rational_push hx).d_eq,EReal.toReal_coe]
    linarith
  · intro i
    simp only [k, ←all, Finset.mul_sum, ←Finset.sum_sub_distrib, ←sub_mul]
    apply Specialization.harvest_scores _ _ _ _ w m (fun j => score i j - u.floor i) nn
    intro b p
    obtain ⟨Z,l,h,z⟩ := pay i (b + u.floor i) (lt_add_of_pos_left _ p)
    unfold Pays at h
    rw [add_sub_cancel_right] at h
    refine ⟨Z,l,h,?_⟩
    simpa only [le_sub_iff_add_le] using! z

lemma of_arrow {p : Mor A'.obj A.obj} {z : G → ℝ}
    (l : u.floor ≤ z)
    (h : A'.Budget T (A'.map A p ≫ₐ f) (-S.hem z))
    (m : ∀ a b, (((S.v i).reduce a b).map p).Monic) :
    u.Pays i (A'.map A p).range (z i) := by
  apply of_input l h
  intro a b
  rw [←Mor.push_top, ←Specialization.push_sp_monic _ _ _ A' A (m a b)]
  exact Mor.push_le_range ..

lemma of_proj {p : Mor A.obj A.obj} {z : G → ℝ}
    (l : u.floor ≤ z)
    (h : A.Budget T (A.map A p ≫ₐ f) (-S.hem z))
    (x : X ≤ (aid _ - A.map A p).ker) :
    u.Pays i X (z i) := by
  apply of_input l h
  intro a b
  have g := (S.v i).canSpec.push_sp_le a b A A (aid _ - p) (X := X) (Y := ⊥)
    (by rw [Bundle.map_sub,Bundle.map_aid,Mor.push_le_iff,Mor.pull_bot]; exact x)
  rw [Specialization.sp_bot,AF.map_sub,AF.map_aid,
    Mor.push_le_iff,Mor.pull_bot] at g
  exact g.trans (by
    intro y hy
    exact ⟨y,(sub_eq_zero.mp (by simpa using Mor.mem_ker.mp hy)).symm⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tuck
