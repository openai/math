module

public import OAI.NumberTheory.Langlands.EN.Defect
public import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Loss comparison

`Wv:gates:losslemma`. The two heating steps also work with ordinary
polarized pairing in local geometry: both heat trajectories being in
split loci, we know exact changes in squared norm and the CAT inequality
gives the needed pairing gain. For solar pairing we then test along solar
images.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter Topology

variable {K : LabelKit} {G H : Geo K} {A B : Lab K} {L : ALab K} {l u t : ℝ}

lemma pairing_le_warm_snd (x : State G (A.prod B)) (a : State G A) (b : State G B)
    (ht : 0 ≤ t) :
    pairing x (a ⊗ₑ b) - t * entropy (.snd ..) x ≤ pairing x (a ⊗ₑ warm b t) := by
  have h := dist_heat_sq_le (.snd ..) (a ⊗ₑ b) x ht
  rw [entropy_snd, heat_snd _ _ ht, dist_comm _ x, dist_comm _ x] at h
  simp only [pairing, dist_tens_zero_sq, dist_warm_zero_sq]
  linear_combination h / 2

lemma Carries.pairing_push {e : Gate A B} {x : State G A} {y : State G B} (h : Carries e x y)
    (z : State G A) : pairing (push e z) y = pairing z x := by
  rw [← h.eq, EN.pairing_push]

/-- Loss comparison for pairing, even in local geometry. -/
lemma pairing_loss_bound (x y : State G L.lab) {z : State G L.lab} (hz : Caps L z l u) :
    pairing x z - pairing y z ≤ (u-l)*gapD L x y + l*(lon x - lon y) := by
  -- e: (a,b) → (a,b-a). f: (a,b-a) → (b-a,b).
  let e := (shear L (.id _)).symm
  let f := (Gate.swap ..).trans (shear L (.id _))
  let c := anchor G L.lab
  have he : Carries e (z ⊗ₑ c l) (z ⊗ₑ c l) := hz.low.emit.carries.symm
  have hf : Carries f (z ⊗ₑ c u) (c u ⊗ₑ z) := (Carries.swap ..).trans hz.high.emit.carries
  have gef (a b : L) : e.trans f (a,b) = (b-a,b) := by
    simp only [e, f, Gate.trans_apply, shear_symm_apply, shear_apply, Gate.swap_apply,
      Map.id_apply, add_sub_cancel]
  have hg : Carries (e.trans f) (c u ⊗ₑ warm z (u-l)) (c u ⊗ₑ warm z (u-l)) := by
    have hz' : Low L (.id _) (warm z (u-l)) u := by
      simpa only [add_sub_cancel] using hz.low.warm (u-l)
    refine ((((isEven_anchor G L u).carries.prod (.refl _)).trans (.swap ..)).trans
      (hz'.emit.carries.trans (.swap ..))).congr ?_
    rintro ⟨a,b⟩
    rw [gef]
    change (-(a : L) + (b : L), b) = _
    rw [add_comm, sub_eq_add_neg]

  have ht := sub_nonneg.mpr hz.le
  have h₁ := pairing_le_warm_snd (push e (x ⊗ₑ y)) z (c l) ht
  have h₂ := pairing_le_warm_snd (push (e.trans f) (x ⊗ₑ y)) (c u) z ht
  have energy : entropy (.snd ..) (push e (x ⊗ₑ y)) = gapD L x y - lon x := by
    have h := gapD_sub L x y
    rw [gapD, defect, entropy_snd] at h
    dsimp only [e]
    linear_combination h
  rw [energy, warm_anchor, add_sub_cancel, he.pairing_push, pairing_tens, pairing_anchor] at h₁
  rw [hg.pairing_push, pairing_tens, pairing_anchor, pairing_comm y (warm ..),
    pairing_warm, pairing_comm z y,
    entropy_push_of _ (.snd ..) _ (by rintro ⟨_,_⟩ ⟨_,_⟩; rw [gef, gef]; rfl), entropy_snd,
    push_trans, hf.pairing_push] at h₂
  dsimp only [c] at h₁ h₂
  linear_combination h₁ + h₂

lemma pairing_loss (x y : State G L.lab) {z : State G L.lab} (hz : Caps L z 0 t) :
    pairing x z - pairing y z ≤ t * gapD L x y := by
  simpa using pairing_loss_bound x y hz

namespace Solar

variable (R : Solar G H)

lemma defect_le (L : ALab K) (f : Map A L.lab) (x : State G A) (y : State G L.lab) :
    defect L f (R x) (R y) ≤ defect L f x y := by
  rw [defect_eq, defect_eq, ← R.map_tens, R.lon_map]
  gcongr
  exact R.entropy_le ..

variable [IsCone G]

lemma loss_bound (x y : State G L.lab) {z : State H L.lab} (hz : Caps L z l u) :
    R.J x z - R.J y z ≤ (u-l)*gapD L x y + l*(lon x - lon y) := by
  refine le_of_tendsto ((R.tendsto_J x z).sub (R.tendsto_J y z)) ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [← sub_div, div_le_iff₀ hs]
  refine (pairing_loss_bound _ _ hz).trans ?_
  have h := mul_le_mul_of_nonneg_left (R.defect_le L (.id _) (dilate s y) (dilate s x))
    (sub_nonneg.mpr hz.le)
  rw [defect_dilate _ _ _ _ hs.le] at h
  rw [R.lon_map, R.lon_map, lon_dilate _ hs.le, lon_dilate _ hs.le, gapD, gapD]
  linear_combination h

lemma loss (x y : State G L.lab) {z : State H L.lab} (hz : Caps L z 0 t) :
    R.J x z - R.J y z ≤ t * gapD L x y := by
  simpa using R.loss_bound x y hz

lemma J_mono {x y : State G L.lab} (h : Emits L x y) {z : State H L.lab} (hz : Caps L z 0 t) :
    R.J y z ≤ R.J x z := by
  simpa only [h.gapD_zero, mul_zero, sub_nonpos] using R.loss y x hz

lemma le_J {x : State G L.lab} (h : Low L (.id _) x l)
    {z : State H L.lab} (hz : Caps L z 0 t) :
    l * lon z ≤ R.J x z := by
  rw [← R.J_anchor_left]
  exact R.J_mono h hz

lemma J_nonneg {x : State G L.lab} (h : Low L (.id _) x 0)
    {z : State H L.lab} (hz : Caps L z 0 t) :
    0 ≤ R.J x z := by simpa using R.le_J h hz

lemma J_le {x : State G L.lab} (h : High (.reg L) x u)
    {z : State H L.lab} (hz : Low L (.id _) z 0) :
    R.J x z ≤ u * lon z :=
  (R.J_le_pairing ..).trans ((pairing_comm ..).trans_le (pairing_le_high hz (h.solar R)))

end Solar

lemma slack_nonneg {x y : State G L.lab} (hx : High (.reg L) x 1) (hy : Low L (.id _) y 0) :
    0 ≤ slack x y := by
  rw [slack, sub_nonneg, pairing_comm, ← one_mul (lon y)]
  exact pairing_le_high hy hx

lemma slack_anchor_left (x : State G A) (u : ℝ) :
    slack (anchor G A u) x = (1-u) * lon x := by
  rw [slack, pairing_comm, pairing_anchor, sub_mul, one_mul]

lemma slack_anchor_right (x : State G A) (t : ℝ) :
    slack x (anchor G A t) = t * (rate G A - lon x) := by
  rw [slack, lon_anchor, pairing_anchor, mul_sub]

lemma slack_anchor (G : Geo K) (A : Lab K) (u v : ℝ) :
    slack (anchor G A u) (anchor G A v) = (1-u)*v*rate G A := by
  rw [slack_anchor_left, lon_anchor, mul_assoc]

lemma slack_push (e : Gate A B) (x y : State G A) :
    slack (push e x) (push e y) = slack x y := by
  rw [slack, lon_push, pairing_push, slack]

lemma slack_tens (x x' : State G A) (y y' : State G B) :
    slack (x ⊗ₑ y) (x' ⊗ₑ y') = slack x x' + slack y y' := by
  rw [slack, lon_tens, pairing_tens, slack, slack, add_sub_add_comm]

lemma slack_tens_zero {x x' : State G A} {y y' : State G B}
    (hx : 0 ≤ slack x x') (hy : 0 ≤ slack y y') :
    slack (x ⊗ₑ y) (x' ⊗ₑ y') = 0 ↔ slack x x' = 0 ∧ slack y y' = 0 := by
  rw [slack_tens]
  exact add_eq_zero_iff_of_nonneg hx hy

lemma slack_anchor_zero (G : Geo K) (A : Lab K) (u v : ℝ) :
    slack (anchor G A u) (anchor G A v) = 0 ↔ u = 1 ∨ v = 0 ∨ rate G A = 0 := by
  rw [slack_anchor, mul_assoc, mul_eq_zero, sub_eq_zero, eq_comm (a := 1), mul_eq_zero]

lemma Solar.slack_le (R : Solar G H) (x y : State G A) :
    slack (R x) (R y) ≤ slack x y := by
  rw [slack, slack, R.lon_map]
  gcongr
  exact R.pairing_le ..

end OAI.NumberTheory.Langlands.EN
