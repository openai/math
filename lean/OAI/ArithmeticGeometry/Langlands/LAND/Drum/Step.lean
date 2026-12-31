module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Pair

/-! # Dyadic transposition constants -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace

def pulse (a : S) (g : Price S F) (k : ℕ) (v : S) (j : ℕ) : ℝ :=
  pair a g (Tape (2^j*k)) 0 v / root j

def step (a : S) (g : Price S F) (k : ℕ) (v : S) : ℝ :=
  limsup (pulse a g k v) atTop

variable [ScoreAPI] [VolXAPI] (geo : Geo a g)

variable {v : S} (hv : ⟪a,v⟫ = 0)

omit [ScoreAPI] [VolXAPI] in
include hv in
private lemma colors_perp : ∀ i, ⟪a,colors v i⟫ = 0 := by simp [colors,hv]

include geo hv

lemma pulse_low (k : ℕ) : atTop.IsCoboundedUnder (· ≤ ·) (pulse a g k v) := by
  apply isCoboundedUnder_le_of_le _ (x := 0)
  intro j
  rw [pulse, ← pair_two geo]
  exact div_nonneg (route_ticket geo (colors_perp hv) _ _ _).1 (root_pos _).le

lemma pulse_high (k : ℕ) : ∀ᶠ j in atTop, pulse a g k v j ≤ (k+1)*(1+16*‖v‖) := by
  let d : ℝ := 1+16*‖v‖
  have hd : 0 < d := by unfold d; positivity
  have ht : travel (colors v) (Equiv.swap false true) ≤ 2*‖v‖ := by
    unfold travel
    rw [Real.sqrt_le_iff]
    simp [finsum_eq_sum_of_fintype,colors]
    nlinarith [norm_nonneg v]
  filter_upwards [((root_tend.atTop_mul_const (by positivity : 0<(k:ℝ)+1)).atTop_mul_const hd
    ).eventually (eventually_ge_atTop (8*radius (colors v)))] with j hj
  have lg : lg (Tape (2^j*k)) ≤ (root j * (k+1))^2 := by
    refine (lg_tape _).trans ?_
    rw [mul_pow,root_sq]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

  have := cost_tail geo (colors_perp hv) _ (Equiv.swap false true)
    (mul_pos (root_pos _) (by positivity)) lg hd (by unfold d; linarith) hj (le_refl 0)
  rw [pulse, div_le_iff₀' (root_pos j),←mul_assoc,←pair_two geo]
  simpa [roof,d] using this

lemma pulse_bound (k : ℕ) : atTop.IsBoundedUnder (· ≤ ·) (pulse a g k v) :=
  ⟨_,pulse_high geo hv k⟩

lemma mul_step (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r * step a g k v = limsup (fun j ↦ r * pulse a g k v j) atTop := by
  exact (show Monotone (r * ·) from fun _ _ h ↦ mul_le_mul_of_nonneg_left h hr.le
    ).map_limsup_of_continuousAt _ (by fun_prop) (pulse_bound geo hv k) (pulse_low geo hv k)

lemma step_scale (hom : g.Homogeneous) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    step a g k (r • v) = r * step a g k v := by
  rw [mul_step geo hv _ hr]
  exact limsup_congr (Eventually.of_forall fun j ↦ by
    rw [pulse,pulse,pair_scale geo hom v hr,mul_div_assoc])

lemma step_quad (k : ℕ) : step a g (4*k) v = 2 * step a g k v := by
  rw [mul_step geo hv _ zero_lt_two, ←limsup_nat_add _ 2]
  apply limsup_congr (Eventually.of_forall fun j ↦ ?_)
  rw [pulse,pulse,root_add,show root 2 = 2 by simp [root],
    pow_add,mul_assoc]
  field_simp
  rfl


omit hv in
lemma step_bounds [WireAPI] (hom : g.Homogeneous) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : S, ⟪a,v⟫ = 0 →
      c * ‖v‖ ≤ step a g 1 v ∧ step a g 1 v ≤ 34 * ‖v‖ := by
  obtain ⟨c,hc,h⟩ := pair_lower geo
  refine ⟨c,hc,fun v hv ↦ ?_⟩
  by_cases hz : v = 0
  · subst v
    have := step_scale geo hv hom 1 zero_lt_two
    rw [smul_zero] at this
    rw [norm_zero]
    constructor <;> linarith
  have hp := norm_pos_iff.mpr hz
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hw : ⟪a,u⟫ = 0 := by rw [real_inner_smul_right,hv,mul_zero]
  have lower : c ≤ step a g 1 u := le_limsup_of_frequently_le
    ((h u hu hw).mono (by intro j hj; rw [pulse,mul_one]; exact hj)) (pulse_bound geo hw 1)
  have upper := limsup_le_of_le (pulse_low geo hw 1) (pulse_high geo hw 1)
  change step a g 1 u ≤ _ at upper
  rw [hu] at upper
  norm_num at upper
  have he := step_scale geo hw hom 1 hp
  rw [show ‖v‖ • u = v from smul_inv_smul₀ hp.ne' _] at he
  rw [he,mul_comm]
  exact ⟨mul_le_mul_of_nonneg_left lower hp.le,
    (mul_le_mul_of_nonneg_left upper hp.le).trans_eq (mul_comm ..)⟩

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
