module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Cell
import Mathlib.Tactic.Linarith

/-!
# The normalized simplex score

Order properties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set

variable {L : Type} [CompleteLattice L]

section
variable {α : Type} (c : α → L) (v : α → ℝ) {t : ℝ}

lemma score_nonneg : 0 ≤ score c v := by
  intro t
  change (if t ≤ 0 then ⊤ else ⊥) ≤ _
  split_ifs with ht
  · unfold score
    refine le_iInf₂ fun s hs => ?_
    dsimp
    rw [ite_eq_left (hs.trans_le ht)]
  · exact bot_le

lemma le_score (i : α) : c i ≤ (score c v).ge (min (v i) 1) := by
  unfold score
  refine le_iInf₂ fun t ht => ?_
  dsimp
  split_ifs
  · exact le_top
  · exact le_iSup₂_of_le i ht le_rfl

lemma score_gt_le (ht : 0 ≤ t) (x : L) :
    (score c v).gt t ≤ x ↔ ∀ i, t < min (v i) 1 → c i ≤ x := by
  refine ⟨fun h i hi => (le_score c v i).trans (((score c v).ge_le_gt hi).trans h), fun h => ?_⟩
  rw [score, Score.gt_ofAntitone]
  refine iSup₂_le fun s hs => ?_
  rw [ite_eq_right (ht.trans hs.le).not_gt]
  exact iSup₂_le fun i hi => h _ (hs.trans hi)

lemma score_le {g : Score L} (hg : 0 ≤ g)
    (h : ∀ i, c i ≤ g.ge (min (v i) 1)) : score c v ≤ g := by
  refine Score.le_iff_gt.mpr (fun t => ?_)
  rcases lt_or_ge t 0 with ht|ht
  · have top : ⊤ ≤ g.ge 0 := by simpa [Score.zero_def] using hg 0
    exact le_top.trans (top.trans (g.ge_le_gt ht))
  · exact (score_gt_le _ _ ht _).mpr (fun i hi => (h i).trans (g.ge_le_gt hi))

lemma score_inRange : (score c v).InRange 0 1 := by
  refine ⟨score_nonneg c v, score_le _ _ (fun t => ?_) (fun i => by simp)⟩
  by_cases ht : t ≤ 0
  · simp [Score.zero_def, ht, ht.trans zero_le_one]
  · simp [Score.zero_def, ht]

end

variable {ι S : Type} [Fintype ι] {r : ι → ℝ} {b c : Block}

lemma affine_le_one (hr : 0 ≤ r) {h : ℝ} {u : ℝ} (hu : u ∈ Icc 0 h) {y : ι → ℝ}
    (hy : 0 ≤ y) : affine h r u y ≤ 1 :=
  (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hy i))).trans
    (sub_le_self _ (div_nonneg hu.1 (hu.1.trans hu.2)))

namespace Pavement
variable (P : Pavement ι S L)

lemma simplex_inRange (b s r) : (P.simplex b s r).InRange 0 1 := score_inRange ..

omit [Fintype ι] in
lemma ramp_inRange (b) : (P.ramp b).InRange 0 1 := score_inRange ..

lemma tile_le_simplex (hr : 0 ≤ r) (s : ι → S)
    {u : ℝ} (hu : u ∈ Icc 0 b.h) {y : ι → ℝ} (hy : y ∈ Icc 0 1) :
    P.tile (b.age u) s y ≤ (P.simplex b s r).ge (affine b.h r u y) := by
  rw [← min_eq_left (affine_le_one hr hu hy.1)]
  exact le_score (c := fun z : Icc (0 : ℝ) b.h × Icc (0 : ι → ℝ) 1 =>
    P.tile (b.age z.1) s z.2) (v := fun z => affine b.h r z.1 z.2) (⟨u, hu⟩, ⟨y, hy⟩)

lemma simplex_le {s : ι → S} {g : Score L} (hg : 0 ≤ g)
    (h : ∀ u ∈ Icc 0 b.h, ∀ y ∈ Icc 0 1, P.tile (b.age u) s y ≤ g.ge (affine b.h r u y)) :
    P.simplex b s r ≤ g :=
  score_le _ _ hg (fun z => (h z.1 z.1.2 z.2 z.2.2).trans (g.ge_antitone (min_le_left ..)))

lemma simplex_gt_le {s : ι → S} {x : L} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 b.h, ∀ y ∈ Icc 0 1, t < affine b.h r u y → P.tile (b.age u) s y ≤ x) :
    (P.simplex b s r).gt t ≤ x :=
  (score_gt_le _ _ ht _).mpr (fun z hz => h z.1 z.1.2 z.2 z.2.2 (lt_min_iff.mp hz).1)

omit [Fintype ι] in
lemma rect_le_ramp {u : ℝ} (hu : u ∈ Icc 0 b.h) :
    P.rect (b.age u) ≤ (P.ramp b).ge (1 - u / b.h) := by
  have h : 1 - u / b.h ≤ 1 := sub_le_self _ (div_nonneg hu.1 (hu.1.trans hu.2))
  rw [← min_eq_left h]
  exact le_score (c := fun t : Icc (0 : ℝ) b.h => P.rect (b.age t))
    (v := fun t => 1 - t.1 / b.h) ⟨u, hu⟩

lemma simplex_le_ramp (b) (s : ι → S) (hr : 0 ≤ r) : P.simplex b s r ≤ P.ramp b :=
  P.simplex_le (P.ramp_inRange _).1 fun _ hu _ hy => (P.tile_le_rect ..).trans
    ((P.rect_le_ramp hu).trans ((P.ramp b).ge_antitone
      (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hy.1 i)))))

namespace Valid

variable [Ranked L] {w : ℝ} {P : Pavement ι S L} (R : P.Valid w)

include R

lemma simplex_zero (hb : b.Weak w) (s : ι → S) : P.simplex b s 0 = P.ramp b := by
  refine le_antisymm (P.simplex_le_ramp _ _ le_rfl) <|
    score_le _ _ (P.simplex_inRange ..).1 fun u => ?_
  have h := P.tile_le_simplex (r := 0) le_rfl s u.2 (right_mem_Icc.mpr zero_le_one)
  rw [R.tile_one (hb.age u.2)] at h
  simp only [affine, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at h
  exact h.trans ((P.simplex b s 0).ge_antitone (min_le_left ..))

lemma simplex_mono (hb : b.Weak w) (hc : c.Weak w) (h : b ≤ c) (s : ι → S)
    {r' : ι → ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') :
    P.simplex b s r' ≤ P.simplex c s r := by
  refine P.simplex_le (P.simplex_inRange ..).1 fun u hu y hy => ?_
  have hu' : u ∈ Icc 0 c.h := ⟨hu.1, hu.2.trans h.2⟩
  have e : affine b.h r' u y ≤ affine c.h r u y := by
    refine sub_le_sub (sub_le_sub_left ?_ _) <|
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrr' i) (hy.1 i)
    rcases hu.1.eq_or_lt with e|e
    · simp [← e]
    exact div_le_div_of_nonneg_left hu.1 (e.trans_le hu.2) h.2
  exact (R.tile_mono (hb.age hu) (hc.age hu') (Block.age_le_age h.1 le_rfl) s
    hy.1 le_rfl hy.2).trans <| (P.tile_le_simplex hr s hu' hy).trans
    ((P.simplex c s r).ge_antitone e)

lemma simplex_support_le_rect (hb : b.Weak w) (s : ι → S) (r) :
    (P.simplex b s r).gt 0 ≤ P.rect b :=
  P.simplex_gt_le le_rfl fun _ hu _ _ _ => (P.tile_le_rect ..).trans
    (R.mono (hb.age hu) hb (Block.age_le hu.2))

end Valid
end Pavement
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
