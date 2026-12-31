module

public import OAI.NumberTheory.Langlands.EN.WorldCost
public import OAI.NumberTheory.Langlands.EN.Loss
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Charges

Some further consequences for cost with references in
`Wv:pressure:references`, `Wv:pressure:minimization`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.World

open WorldLaw Lab

variable {K : LabelKit} {V : Type} {A : Lab K} {L : ALab K} (W : World K V)

/-- The charge, before weighting. -/
@[expose]
noncomputable def chargeAt (p : RefSite V) (x : State W.gen A) (z : State (W.geo p) A) : ℝ :=
  lon z - (W.sunAt p).J x z

variable [WorldLaw W]

lemma chargeAt_gen (x z : State W.gen A) : W.chargeAt .gen x z = slack x z := by
  rw [chargeAt, sunAt_gen_J, slack]

lemma chargeAt_nonneg {p : RefSite V} {x : State W.gen L.lab} {z : State (W.geo p) L.lab}
    (hx : High (.reg L) x 1) (hz : Low L (.id _) z 0) :
    0 ≤ W.chargeAt p x z := by
  rw [chargeAt, sub_nonneg]
  exact ((W.sunAt p).J_le hx hz).trans_eq (one_mul _)

set_option backward.isDefEq.respectTransparency.types false in
lemma cost_minus_one (S : RefSpec V) (z : W.Refs S A) (x : State W.gen A) :
    W.cost S z (warm x (-1)) = W.height x + ↑(∑ i, S.w i * W.chargeAt _ x (z i)) := by
  rw [cost_warm, cost_def, sub_coe_sub, sub_coe_eq_add, neg_one_mul, ← sub_eq_add_neg, neg_sub]
  simp only [chargeAt, mul_sub, Finset.sum_sub_distrib]

lemma height_le_cost {S : RefSpec V} (hs : S.Valid W.wt) {z : W.Refs S L.lab}
    {x : State W.gen L.lab} (hx : High (.reg L) x 1) (hz : ∀ i, Low L (.id _) (z i) 0) :
    W.height x ≤ W.cost S z (warm x (-1)) := by
  rw [cost_minus_one]
  refine le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ => ?_))
  exact mul_nonneg (hs.nonneg i) (W.chargeAt_nonneg hx (hz i))

lemma charge_le_cost {S : RefSpec V} (hs : S.Valid W.wt) {z : W.Refs S L.lab}
    {x : State W.gen L.lab} (hx : High (.reg L) x 1) (hz : ∀ i, Low L (.id _) (z i) 0)
    (i : S.ι) :
    ↑(S.w i * W.chargeAt _ x (z i)) ≤ W.cost S z (warm x (-1)) := by
  rw [cost_minus_one]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_add_of_nonneg_left (height_nonneg x))
  exact Finset.single_le_sum (f := fun j => S.w j * W.chargeAt _ x (z j))
    (fun j _ => mul_nonneg (hs.nonneg j) (W.chargeAt_nonneg hx (hz j))) (Finset.mem_univ i)

lemma cost_oneGen (r : State W.gen A) :
    W.cost (.oneGen V) (fun _ => r) = fun x => W.height x - ↑(pairing x r) := by
  funext x
  erw [cost, augCost_oneGen]

  exact congrArg (fun t : ℝ => W.height x - ↑t) (W.sunAt_gen_J x r)

lemma dist_minimizer_oneGen (r : State W.gen A) :
    let y := W.minimizer (.oneGen V) (fun _ => r)
    W.height y + ↑(dist y r ^ 2) ≤ W.height r := by
  intro y
  have hs := W.isHN (RefSpec.valid_oneGen wt_nonneg) (fun _ => r)
  rw [W.cost_oneGen] at hs
  have h := hs.support r
  rw [pairing_self, coe_le_sub_coe] at h
  have k := hs.value.le
  rw [sub_coe_le_coe] at k
  refine le_trans (add_le_add_left k _) (le_of_eq_of_le ?_ h)
  rw [← EReal.coe_add, dist_sq_eq y r, pairing_comm y r, EReal.coe_eq_coe_iff]
  ring

lemma cost_gen_ray {ι : Type} [Fintype ι] (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ t i) (r : State W.gen A) :
    W.cost (.generic V w) (fun i => @dilate (State W.gen A) _ _ (t i) r) =
      W.cost (.oneGen V) (fun _ => @dilate (State W.gen A) _ _ (∑ i, w i * t i) r) := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (ht i)
  funext x
  rw [W.cost_oneGen]
  dsimp only
  erw [pairing_dilate_right _ _ h, Finset.sum_mul, cost_def]
  congr 2
  change (∑ i, w i * (W.sunAt .gen).J x (dilate (t i) r)) = _
  exact Finset.sum_congr rfl fun i _ => by
    rw [sunAt_gen_J, pairing_dilate_right _ _ (ht i), mul_assoc]

end OAI.NumberTheory.Langlands.EN.World
