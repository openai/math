module

public import OAI.NumberTheory.EllipticRank.Star.Screen.Chart
import OAI.NumberTheory.RankCircuits.Bose.Assembly

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Screen
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor WireGeometry Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.RankCircuits Chip Bose

variable {S I : Type} {W : Finset S → ℝ} (p : Rate W)

private lemma slope {f : ℝ → ℝ} {w c : ℝ}
    (h : Doubles f w c) (hpos : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ w := by
  by_contra! hw
  obtain ⟨n, hn⟩ := exists_nat_gt ((f 1 + 2*c) / (-w * Real.log 2))
  replace hn := (div_lt_iff₀ (mul_pos (neg_pos.mpr hw) (Real.log_pos (by norm_num)))).mp hn
  linarith only [hn, le_of_abs_le (h.iter n 1 zero_lt_one),
    hpos (2^n*1) (by positivity)]

private def cold (s : Finset S) := s.image fun x => (⟨x,0⟩ : Pair S)
private lemma cold_good (x : S) (s : Finset S) : Good ⟨x,1⟩ (cold s) := by
  simp [Good, cold]

private lemma cold_gain {x : S} {s : Finset S} (hx : x ∈ s) : ∃ c,
    Doubles (fun t => thermal p id t ⟨x,1⟩ (cold s)) (W s) c := by
  obtain ⟨c,hc⟩ := doubling S ℚ _ _ (cold_good x s)
  refine ⟨c, ?_⟩
  simpa [sites, cold, Finset.image_image, Function.comp_def, hx] using hc p id

include p

lemma diminishing {s u : Finset S} (hs : s.Nonempty) (hu : s ⊆ u) (v : Finset S) :
    W (u ∪ v) - W u ≤ W (s ∪ v) - W s := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,d₁⟩ := cold_gain p (Finset.mem_union_left v hx)
  obtain ⟨_,d₂⟩ := cold_gain p hx
  obtain ⟨_,d₃⟩ := cold_gain p (Finset.mem_union_left v (hu hx))
  obtain ⟨_,d₄⟩ := cold_gain p (hu hx)
  apply sub_nonneg.mp
  apply slope ((d₁.sub d₂).sub (d₃.sub d₄))
  intro t ht
  simp only [Pi.sub_apply, sub_nonneg]
  apply (show ∀ a b c d : ℝ, a+d ≤ b+c → a-b ≤ c-d by intros; linarith)
  rw [←EReal.coe_le_coe_iff]
  simp only [EReal.coe_add]
  simp_rw [coe_thermal _ (cold_good x _) _ ht]
  let R := billPair id t (⟨x,1⟩ : Pair S)
  let F (u : Finset S) := (cold u).image (billPair id t)
  have e (u : Finset S) : (cold (u ∪ v)).image (billPair id t) = F u ∪ F v := by simp [F,cold,Finset.image_union]
  rw [e,e]
  have h := model_increment p R R (F s) (F v) (F u)
  have hu' : F s ⊆ F u := Finset.image_subset_image (Finset.image_subset_image hu)
  rw [Finset.union_insert, model_insert, Finset.union_eq_left.mpr hu'] at h
  exact h

lemma widen {s u : Finset S} (hs : s.Nonempty) (hu : s ⊆ u) : W s ≤ W u := by
  simpa [Finset.union_eq_right.mpr hu] using diminishing p hs hu u

lemma free_shadow {s : Finset S} (hs : s.Nonempty)
    {t : Finset I} (ht : t.Nonempty) (f : I → S) (z : S)
    (free : W (insert z (t.image f)) ≤ W (t.image f)) :
    W (insert z s) - W s ≤ ∑ i ∈ t, (W (insert (f i) s) - W s) := by
  have free' : W (insert z s) ≤ W (s ∪ t.image f) := by
    apply (widen p (Finset.insert_nonempty ..)
      (Finset.insert_subset_insert _ Finset.subset_union_left)).trans
    apply sub_nonpos.mp
    have h := diminishing p (ht.image f)
      (show t.image f ⊆ s ∪ t.image f from Finset.subset_union_right) {z}
    rw [Finset.union_singleton, Finset.union_singleton] at h
    exact h.trans (sub_nonpos.mpr free)
  refine (sub_le_sub_right free' _).trans ?_
  clear free free' ht
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert h]
    have e := diminishing p hs (show s ⊆ s ∪ t.image f from Finset.subset_union_left) {f i}
    rw [Finset.union_singleton, Finset.union_singleton] at e
    linarith only [e, ih]
