module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Score
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import Mathlib.Tactic.Linarith

/-! Degree gains from score levels. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Secant layer cake. -/
lemma secant_layers {ι : Type*} (s : Finset ι) (x m : ι → ℝ)
    (F : ℝ → ℝ) (secant : ∀ a b, 0 ≤ a → a < b →
       (b-a)*(∑ i ∈ s with b ≤ x i, m i) ≤ F b - F a) (a b : ℝ) (l : 0 ≤ a) (r : a ≤ b) :
    ∑ i ∈ s, (min (x i) b - min (x i) a) * m i ≤ F b - F a := by
  classical
  suffices ∀ (u : Finset ι) (a b : ℝ), 0 ≤ a → a ≤ b →
      (∀ i ∈ s, a < x i → x i < b → i ∈ u) →
      ∑ i ∈ s, (min (x i) b - min (x i) a) * m i ≤ F b - F a from
    this s _ _ l r fun _ h _ _ => h
  intro u
  induction u using Finset.induction with
  | empty =>
    intro a b ha h w
    rcases h.eq_or_lt with rfl | h
    · simp
    apply le_trans _ (secant a b ha h)
    rw [Finset.sum_filter,Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
    split_ifs with k
    · rw [min_eq_right k,min_eq_right (h.le.trans k)]
    · have g : x i ≤ a := le_of_not_gt fun z => by simpa using w i hi z (not_le.mp k)
      rw [min_eq_left (g.trans h.le),min_eq_left g,sub_self,zero_mul,mul_zero]
  | @insert j _ _ ih =>
    intro a b ha h w
    let c := min b (max a (x j))
    have ac : a ≤ c := le_min h (le_max_left ..)
    have cb : c ≤ b := min_le_left ..
    have k := add_le_add (ih a c ha ac ?_) (ih c b (ha.trans ac) cb ?_)
    · simpa only [←Finset.sum_add_distrib, ←add_mul, sub_add_sub_cancel'] using k
    · intro i hi z t
      refine (Finset.mem_insert.mp (w i hi z (t.trans_le cb))).resolve_left ?_
      rintro rfl
      exact t.not_ge (min_le_of_right_le (max_le z.le le_rfl))
    · intro i hi z t
      refine (Finset.mem_insert.mp (w i hi (ac.trans_lt z) t)).resolve_left ?_
      rintro rfl
      exact z.not_ge (le_min t.le (le_max_right ..))

namespace Specialization
open scoped Ac
variable {R : Arith} {v : R.Place} (s : Specialization v) (A B : R.Bundle) (f : Mor A.obj B.obj)

def harvest (X : A.Cut) (b : ℝ) : ℝ :=
  v.len (s.sp 0 b A X ⊓ ((v.reduce 0 b).map f).ker).obj

lemma harvest_nonneg (X b) : 0 ≤ s.harvest A B f X b :=
  v.len_nonneg _

variable [s.Good]

lemma step {X Y : A.Cut} (k : Y ≤ X) {a b : ℝ}
    (p : 0 ≤ a) (q : a < b) (h : s.Scores A B f Y b) :
    (b-a)*R.rank Y.obj ≤ s.harvest A B f X b - s.harvest A B f X a := by
  let Z t := s.sp 0 t A X ⊓ ((v.reduce 0 t).map f).ker
  let e := v.slide 0 a 0 b A.obj
  let g := v.slide 0 b a b A.obj
  have m : e.Monic := v.slide_prefix_monic p q.le _
  have r : e.push (Z a) = Z b ⊓ g.ker := by
    have eq : e.range = g.ker := ExactA.iff_range.mp (v.slide_exact p q.le _)
    rw [←eq, ←Mor.push_pull]
    congr 1
    unfold e Z
    rw [Mor.pull_inf, s.slide_prefix_pull_sp p q.le, ←Mor.ker_seq,
      ←v.slide_nat,Mor.ker_seq,(v.slide_prefix_monic p q.le _).ker,Mor.pull_bot]
  have u : s.sp a b A Y ≤ g.push (Z b) := by
    rw [←s.slide_suffix_push_sp p q.le]
    exact g.push_mono (le_inf (s.sp_mono 0 b A k) (h (p.trans_lt q) (by simp)))
  rw [←show width a b = b-a from max_eq_left (sub_nonneg.mpr q.le),←s.len_sp]
  unfold harvest Place.len
  change _ ≤ R.deg (Z b).obj / _ - R.deg (Z a).obj / _
  rw [←sub_div, ←R.deg_push_of_monic m,r, ←R.deg_push]
  exact div_le_div_of_nonneg_right (R.deg_strictMono.monotone u) v.weight_pos.le

/-- Scores can be read off against generic rank without any local splitting of X. -/
lemma harvest_scores {ι : Type*} (t : Finset ι) (m d : ι → ℝ) (pos : ∀ i ∈ t, 0 ≤ m i)
    (X : A.Cut)
    (h : ∀ b : ℝ, 0 < b → ∃ Y ≤ X, s.Scores A B f Y b ∧
      ∑ i ∈ t with b ≤ d i, m i ≤ R.rank Y.obj) :
    ∃ a, ∑ i ∈ t, d i * m i ≤ s.harvest A B f X a := by
  obtain ⟨a,qa⟩ := (t.finite_toSet.image d).insert 0 |>.bddAbove
  have p : 0 ≤ a := qa (Set.mem_insert _ _)
  refine ⟨a, le_trans ?_ (le_trans (secant_layers t d m (s.harvest A B f X) ?_ 0 a le_rfl p)
    (sub_le_self _ (s.harvest_nonneg ..)))⟩
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (pos i hi)
    rw [min_eq_left (qa (Set.mem_insert_of_mem _ ⟨i,hi,rfl⟩))]
    linarith [min_le_right (d i) 0]
  · intro x y u w
    obtain ⟨Y,k,g,r⟩ := h y (u.trans_lt w)
    exact (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr w.le)).trans (s.step A B f k u w g)

lemma harvest_eq (hf : (A.map B f).Monic) (X b) :
    s.harvest A B f X b = s.excessMap 0 b A B f X ⊥ := by
  have e : R.rank (⊥ : A.Cut).obj = 0 := Sb.rk_bot A.gen
  simp [excessMap,harvest,hf.ker,e]

end Specialization

lemma d_harvest {R : Arith} [Excess R] {A B : R.Bundle}
    {ι : Type*} {v : ι → R.Place} (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (p : Pairwise (fun i j => (v i).Coprime (v j)))
    (t : Finset ι) {f : Mor A.obj B.obj} (hf : (A.map B f).Monic) {X : A.Cut} (hx : A.Rational X)
    (k : ι → ℝ) (h : ∀ i, ∃ b, k i ≤ (s i).harvest A B f X b) :
    (A.d X).toReal + ∑ i ∈ t, (v i).weight * k i ≤ (B.d ((A.map B f).push X)).toReal := by
  choose b hb using h
  have z := sum_weight_mul_excessMap_le p s t 0 b f hx B.rational_bot
  simp only [sup_bot_eq, Mor.pull_bot,hf.ker,inf_bot_eq,Bundle.d_bot,EReal.toReal_zero,
    add_zero,sub_zero] at z
  refine le_sub_iff_add_le'.mp (le_trans ?_ z)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((hb i).trans ((s i).harvest_eq A B f hf _ _).le) (v i).weight_pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
