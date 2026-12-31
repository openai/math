module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Further outcomes of the trim action -/

set_option autoImplicit false
open Filter Topology NNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim

open scoped Ac

variable {C : Ac} [Tensor C]

@[expose] public section

structure Extras (r : Rank C) : Prop where
  positive {i j : ℝ} (cut : Cut i j) {X Y : C} (f : Mor X Y) :
    0 < (r.trim i j).val f ↔ 0 < r.val f
  deficit {i j : ℝ} (cut : Cut i j) {X Y : C} (f : Mor X Y) :
    ((r.val f : ℝ) - (r.trim i j).val f) * (j - i) ≤
      i * (r.dim X - (r.val f : ℝ)) + (1 - j) * (r.dim Y - (r.val f : ℝ))
  /-- Offset monotonicity (set t=0), and log-convexity in both offsets. -/
  offsets {i j i₀ j₀ i₁ j₁ t : ℝ}
      (cut : Cut i j) (cut₀ : Cut i₀ j₀) (cut₁ : Cut i₁ j₁)
      (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hl : (1 - t) * (i₀ / (j₀ - i₀)) + t * (i₁ / (j₁ - i₁)) ≤ i / (j - i))
      (hr : (1 - t) * ((1 - j₀) / (j₀ - i₀)) + t * ((1 - j₁) / (j₁ - i₁)) ≤ (1 - j) / (j - i))
      {X Y : C} (f : Mor X Y) :
    (r.trim i j).val f ≤ (r.trim i₀ j₀).val f ^ (1 - t) * (r.trim i₁ j₁).val f ^ t
  /-- Perspective form. -/
  prices {i j i₀ j₀ i₁ j₁ t : ℝ}
      (cut : Cut i j) (cut₀ : Cut i₀ j₀) (cut₁ : Cut i₁ j₁)
      (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hi : i = (1 - t) * i₀ + t * i₁)
      (hj : j = (1 - t) * j₀ + t * j₁)
      {X Y : C} (f : Mor X Y) :
    (r.trim i j).val f ^ (j - i) ≤
      ((r.trim i₀ j₀).val f ^ (j₀ - i₀)) ^ (1 - t) * ((r.trim i₁ j₁).val f ^ (j₁ - i₁)) ^ t
  split {i j : ℝ} (cut : Cut i j) :
    r.trim i j = (r.trim i 1).trim 0 ((j - i) / (1 - i))

end

variable {i j : ℝ} {x D E : ℝ≥0}

lemma cover_offset (hx : 0 < x) (hd : 0 < D) (he : 0 < E) (hij : 0 < j - i) (v : ℝ≥0) :
    x ≤ D ^ i * v ^ (j - i) * E ^ (1 - j) ↔
      x * ((x / D) ^ (i / (j - i)) * (x / E) ^ ((1 - j) / (j - i))) ≤ v := by
  rw [← rpow_le_rpow_iff hij (y := v), mul_rpow, mul_rpow,
    ← rpow_mul, ← rpow_mul, div_mul_cancel₀ _ hij.ne', div_mul_cancel₀ _ hij.ne',
    div_rpow, div_rpow, div_mul_div_comm, ← mul_div_assoc, ← rpow_add hx.ne',
    ← rpow_add hx.ne', show j - i + (i + (1 - j)) = 1 by ring, rpow_one,
    div_le_iff₀ (by positivity), mul_left_comm (v ^ _) (D ^ _), mul_assoc]

lemma mix {a₀ a₁ b₀ b₁ t : ℝ} (hx : 0 < x) (hd : 0 < D) (he : 0 < E) :
    x * (D ^ ((1 - t) * a₀ + t * a₁) * E ^ ((1 - t) * b₀ + t * b₁)) =
      (x * (D ^ a₀ * E ^ b₀)) ^ (1 - t) * (x * (D ^ a₁ * E ^ b₁)) ^ t := by
  simp only [mul_rpow, ← rpow_mul, rpow_add hd.ne', rpow_add he.ne']
  rw [mul_mul_mul_comm (x ^ _), ← rpow_add hx.ne', sub_add_cancel, rpow_one]
  ring_nf

lemma gap (cut : Cut i j) : 0 < j - i := sub_pos.mpr cut.2.1

variable {i₀ j₀ i₁ j₁ t : ℝ}
  (cut : Cut i j) (cut₀ : Cut i₀ j₀) (cut₁ : Cut i₁ j₁)
  (ht : 0 ≤ t) (ht' : t ≤ 1)

include cut cut₀ cut₁ ht ht' in
lemma cover_mix {v₀ v₁ : ℝ≥0}
    (hl : (1 - t) * (i₀ / (j₀ - i₀)) + t * (i₁ / (j₁ - i₁)) ≤ i / (j - i))
    (hr : (1 - t) * ((1 - j₀) / (j₀ - i₀)) + t * ((1 - j₁) / (j₁ - i₁)) ≤ (1 - j) / (j - i))
    (hD : x ≤ D) (hE : x ≤ E)
    (h₀ : x ≤ D ^ i₀ * v₀ ^ (j₀ - i₀) * E ^ (1 - j₀))
    (h₁ : x ≤ D ^ i₁ * v₁ ^ (j₁ - i₁) * E ^ (1 - j₁)) :
    x ≤ D ^ i * (v₀ ^ (1 - t) * v₁ ^ t) ^ (j - i) * E ^ (1 - j) := by
  rcases eq_or_ne x 0 with e|e
  · rw [e]; positivity
  have hx := pos_iff_ne_zero.mpr e
  have hd := hx.trans_le hD
  have he := hx.trans_le hE
  have l := div_pos hx hd
  have r := div_pos hx he
  rw [cover_offset hx hd he (gap cut₀)] at h₀
  rw [cover_offset hx hd he (gap cut₁)] at h₁
  rw [cover_offset hx hd he (gap cut)]
  refine (mul_le_mul_right (mul_le_mul'
    (rpow_le_rpow_of_exponent_ge l ((div_le_one hd).mpr hD) hl)
    (rpow_le_rpow_of_exponent_ge r ((div_le_one he).mpr hE) hr)) _).trans ?_
  rw [mix hx l r]
  exact mul_le_mul' (rpow_le_rpow h₀ (by linarith)) (rpow_le_rpow h₁ ht)

include cut cut₀ cut₁ ht ht' in
lemma offsets (r : Rank C)
    (hl : (1 - t) * (i₀ / (j₀ - i₀)) + t * (i₁ / (j₁ - i₁)) ≤ i / (j - i))
    (hr : (1 - t) * ((1 - j₀) / (j₀ - i₀)) + t * ((1 - j₁) / (j₁ - i₁)) ≤ (1 - j) / (j - i))
    {X Y : C} (f : Mor X Y) :
    (r.trim i j).val f ≤ (r.trim i₀ j₀).val f ^ (1 - t) * (r.trim i₁ j₁).val f ^ t := by
  have h₀ := (cut₀.duet r).isTrim.candidate
  have h₁ := (cut₁.duet r).isTrim.candidate
  rw [mul_comm]
  refine ((cut.duet r).criterion (.geo (.soft h₁.toSoft) (.soft h₀.toSoft) ht ht')).mp ?_ f
  intro X Y g
  change _ ≤ _ * (_ ^ t * _) ^ _ * _
  rw [mul_comm (_ ^ t)]
  exact cover_mix cut cut₀ cut₁ ht ht' hl hr
    (r.le_dim_dom g) (r.le_dim_cod g) (h₀.cover _) (h₁.cover _)

public theorem extras (r : Rank C) : Extras r where
  positive cut _ _ f := by
    have d := cut.duet r
    refine ⟨fun h => h.trans_le ((d.2.le f.op).trans (d.1.le f)), ?_⟩
    intro h
    have k := d.isTrim.candidate.cover f
    change _ ≤ _ * (r.trim _ _).val _ ^ _ * _ at k
    apply pos_iff_ne_zero.mpr
    intro e
    rw [e, zero_rpow (gap cut).ne', mul_zero, zero_mul] at k
    exact h.not_ge k
  deficit {i j} cut {X Y} f := by
    have h : (r.val f : ℝ) ≤
        (r.dim X : ℝ) ^ i * ((r.trim i j).val f : ℝ) ^ (j - i) * (r.dim Y : ℝ) ^ (1 - j) := by
      exact_mod_cast (cut.duet r).isTrim.candidate.cover f
    have := h.trans (Real.geom_mean_le_arith_mean3_weighted cut.1 (gap cut).le
      (sub_nonneg.mpr cut.2.2) (by positivity) (by positivity) (by positivity) (by ring))
    linarith
  offsets cut c₀ c₁ h h' := offsets cut c₀ c₁ h h' r
  prices {i j i₀ j₀ i₁ j₁ t} cut c₀ c₁ h h' hi hj _ _ f := by
    let u := t * (j₁ - i₁) / (j - i)
    have eu : 1 - u = (1 - t) * (j₀ - i₀) / (j - i) := by
      rw [eq_div_iff (gap cut).ne', sub_mul]
      unfold u
      rw [div_mul_cancel₀ _ (gap cut).ne', hi, hj]
      ring
    have ht := sub_nonneg.mpr h'
    have g := gap cut
    have g₀ := gap c₀
    have g₁ := gap c₁
    have hu : 0 ≤ u := by unfold u; positivity
    have hu' : u ≤ 1 := by rw [← sub_nonneg, eu]; positivity
    apply (rpow_le_rpow (offsets cut c₀ c₁ hu hu' r ?_ ?_ f) g.le).trans_eq
    · rw [mul_rpow, ← rpow_mul, ← rpow_mul, eu, div_mul_cancel₀ _ g.ne']
      unfold u
      rw [div_mul_cancel₀ _ g.ne', ← rpow_mul, ← rpow_mul, mul_comm (1 - t), mul_comm t]
    · rw [eu]
      unfold u
      apply le_of_eq
      field_simp
      rw [hi]
    · rw [eu]
      unfold u
      apply le_of_eq
      field_simp
      rw [hj]
      ring
  split {i j} cut := by
    have d := cut.duet r
    rw [nest _ (show Cut i 1 from ⟨cut.1, cut.2.1.trans_le cut.2.2, le_rfl⟩)
        ⟨le_rfl, d.2.pos, d.2.le_one⟩, mul_zero, add_zero, mul_div_cancel₀ _ d.1.pos.ne',
      add_sub_cancel]

end Trim

open scoped Ac

section

variable {C : Ac} [Tensor C] (r : Rank C) {X Y : C}
variable {ι : Type} (s : Finset ι)

lemma sum_bound (f : ι → Mor X Y) : r.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, r.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, r.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (r.add _ _).trans (by gcongr)

variable {Z : ι → C}

/-- Rank is subadditive on arbitrary finite vertical stacks (take the
`j` to be biproduct inclusions; no universal property needed). Thus this
applies to the trim too. -/
public theorem Trim.vertical_stack (f : ∀ i, Mor X (Z i)) (j : ∀ i, Mor (Z i) Y) :
    r.val (∑ i ∈ s, f i ≫ₐ j i) ≤ ∑ i ∈ s, r.val (f i) :=
  (sum_bound ..).trans (Finset.sum_le_sum fun _ _ => r.seq_left ..)

/-- Similarly for horizontal stacks (take projections). -/
public theorem Trim.horizontal_stack (f : ∀ i, Mor (Z i) Y) (p : ∀ i, Mor X (Z i)) :
    r.val (∑ i ∈ s, p i ≫ₐ f i) ≤ ∑ i ∈ s, r.val (f i) :=
  (sum_bound ..).trans (Finset.sum_le_sum fun _ _ => r.seq_right ..)

end

end OAI.NumberTheory.Langlands.BlochKato.Price
