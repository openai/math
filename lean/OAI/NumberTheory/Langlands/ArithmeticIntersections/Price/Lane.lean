module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.StepInduction

/-!
# Aligned pool pairs in lane coordinates

For each pitch shift and label we have a lane, parametrized synchronously in
log-time. Useful for orbit subdivisions and aligned-pair estimates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Set Real

lemma colored_sum_leg {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Finite G] [DiscreteTopology G] (x ℓ : ℝ) (T : Set G) [Fintype T] (a : ℝ) :
    Profile.colored x (x + ℓ) T a = ∑ g : T, leg x ℓ g.val a := by
  ext z
  rw [Profile.sum_apply, Profile.colored, Profile.coe_bar]
  by_cases h : z.2 ∈ T
  · rw [Fintype.sum_eq_single (⟨z.2, h⟩ : T)]
    · simp [leg_apply, indicator, h]
    · exact fun g hg => of_not_not fun hn =>
        hg (Subtype.ext (mem_of_leg_ne_zero hn).2.symm)
  · rw [indicator_of_notMem (show z ∉ TimeGroup.rect x (x+ℓ) T from fun hz => h hz.2)]
    symm; exact Finset.sum_eq_zero fun g _ => of_not_not fun hn =>
      h ((mem_of_leg_ne_zero hn).2.symm ▸ g.2)

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
local notation "G" => Gal(K/ℚ)

@[ext] structure Lane (v : FinPlace K) where
  j : ℤ
  g : G

namespace Lane
variable {v} (S : Subgroup Gal(K/ℚ)) (p q : Lane v) {x y z a b t s : ℝ}

def time (t : ℝ) : ℝ := t + p.j * logPrime v.p

def point (t : ℝ) : TimeGroup G := (Multiplicative.ofAdd (p.time t), p.g)

lemma time_sub (x y : ℝ) : p.time y - p.time x = y - x := by unfold time; ring

lemma time_shift (t : ℝ) :
    p.time t + ((q.j - p.j : ℤ) : ℝ) * logPrime v.p = q.time t := by
  unfold time; push_cast; ring

/-- Distinct as pools. -/
def Apart : Prop := p.j ≠ q.j ∨ p.g ∉ pool S q.g

def band (x y a : ℝ) : Profile G :=
  Profile.colored (p.time x) (p.time y) (pool S p.g) a

lemma step_band (x y a : ℝ) : (p.band S x y a).Step :=
  Profile.step_bar _ _ .of_discrete _


lemma apart_symm (h : p.Apart S q) : q.Apart S p :=
  h.imp Ne.symm (mt mem_pool_symm ·)

@[simp] lemma apart_bot : p.Apart ⊥ q ↔ p ≠ q := by
  cases p; cases q; simp [Apart]; tauto

lemma apart_shift (h : p.Apart S q) : q.j-p.j ≠ 0 ∨ p.g ∉ pool S q.g :=
  h.imp_left (sub_ne_zero.mpr ∘ Ne.symm)

lemma band_bot (x y a : ℝ) : p.band ⊥ x y a = leg (p.time x) (y-x) p.g a := by
  rw [band, leg, pool_bot, ← p.time_sub, add_sub_cancel]

open Classical in
lemma band_apply (x y a : ℝ) (z : TimeGroup G) :
    p.band S x y a z =
      if z.1.toAdd - p.j * logPrime v.p ∈ Ioc x y ∧ z.2 ∈ pool S p.g then max a 0 else 0 := by
  simp [band, Profile.colored, Profile.coe_bar, time, indicator, lt_sub_iff_add_lt]

lemma band_split (hxy : x ≤ y) (hyz : y ≤ z) (a : ℝ) :
    p.band S x z a = p.band S x y a + p.band S y z a := by
  ext w
  rw [Profile.add_apply, band_apply, band_apply, band_apply]
  grind

lemma band_mono (x y : ℝ) : Monotone (p.band S x y) := by
  intro a b h z
  rw [band_apply, band_apply]
  split
  · exact max_le_max_right _ h
  · exact le_rfl

@[simp] lemma band_zero (x y : ℝ) : p.band S x y 0 = 0 := by ext; simp [band_apply]

lemma mem_of_band_ne_zero {z : TimeGroup G} (h : p.band S x y a z ≠ 0) :
    z.1.toAdd - p.j * logPrime v.p ∈ Ioc x y ∧ z.2 ∈ pool S p.g := by
  rw [band_apply] at h
  exact of_not_not fun hn => h (ite_eq_right hn)

lemma band_point (ht : t ∈ Ioc x y) (ha : 0 ≤ a) :
    p.band S x y a (p.point t) = a := by
  rw [band_apply, ite_eq_left _, max_eq_left ha]
  simp [point, time, ht]

/-- Label proportion. -/
def share : ℝ := Nat.card S / Nat.card G

lemma share_pos : 0 < share S :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

lemma mass_band (hxy : x ≤ y) (ha : 0 ≤ a) :
    (p.band S x y a).mass = ((y-x) * share S) * a := by
  rw [band, Profile.mass_colored, time_sub, ← Nat.card_coe_set_eq, card_pool,
    max_eq_left (sub_nonneg.mpr hxy), max_eq_left ha, share]

lemma band_sum_leg (x y a : ℝ) [Fintype (pool S p.g)] :
    p.band S x y a = ∑ g : pool S p.g, leg (p.time x) (y-x) g.val a := by
  rw [← colored_sum_leg, band, ← p.time_sub, add_sub_cancel]

lemma sync_time (hl : y-x ≤ logPrime v.p) (hs : s ∈ Ioc x y) (ht : t ∈ Ioc x y)
    {j : ℤ} (hj : q.time t = p.time s + j * logPrime v.p) :
    s = t ∧ j = q.j - p.j := by
  have he : t = s + ((j - (q.j - p.j) : ℤ) : ℝ) * logPrime v.p := by
    push_cast
    unfold time at hj
    linarith
  have e := int_eq_zero_of_close (by
    rw [abs_lt]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]) he
  exact ⟨by simpa [e] using he.symm, sub_eq_zero.mp e⟩

lemma band_support {z : TimeGroup G} (h : p.band S x y a z ≠ 0) :
    ∃ t ∈ Ioc x y, z.1.toAdd = p.time t :=
  ⟨_, (p.mem_of_band_ne_zero S h).1, (sub_add_cancel ..).symm⟩

lemma band_inf (hl : y-x ≤ logPrime v.p) (hne : p.Apart S q) (a b : ℝ) :
    p.band S x y a ⊓ q.band S x y b = 0 := by
  ext z
  rw [Profile.inf_apply, Profile.zero_apply]
  by_cases hp : p.band S x y a z = 0
  · rw [hp, inf_eq_left.mpr (Profile.nonneg_apply ..)]
  by_cases hq : q.band S x y b z = 0
  · rw [hq, inf_eq_right.mpr (Profile.nonneg_apply ..)]
  rcases hne with hj | hg
  · obtain ⟨s, hs, h⟩ := p.band_support S hp
    obtain ⟨t, ht, h'⟩ := q.band_support S hq
    exact False.elim (hj (sub_eq_zero.mp
      (p.sync_time q hl hs ht (j := 0) (by rw [← h, ← h']; simp)).2.symm).symm)
  · exact False.elim (hg (mem_pool_trans
      (mem_pool_symm (p.mem_of_band_ne_zero S hp).2) (q.mem_of_band_ne_zero S hq).2))

lemma point_inj (hl : y-x ≤ logPrime v.p) (hs : s ∈ Ioc x y) (ht : t ∈ Ioc x y)
    (e : p.point s = q.point t) :
    s = t ∧ p = q := by
  obtain ⟨he,hj⟩ := p.sync_time q hl hs ht (j := 0) (by simpa [point] using congrArg (·.1.toAdd) e.symm)
  exact ⟨he, Lane.ext (sub_eq_zero.mp hj.symm).symm (congrArg Prod.snd e)⟩

variable [IsGalois ℚ K]

def touch (t : ℝ) :=
  exp (p.time t) * poolCoeff (coeff v) S (q.j - p.j) p.g q.g

lemma touch_nonneg (t : ℝ) : 0 ≤ p.touch S q t :=
  mul_nonneg (exp_pos _).le (poolCoeff_nonneg ..)

lemma touch_swap (t : ℝ) : p.touch S q t = q.touch S p t := by
  rw [touch, poolCoeff_swap, ← mul_assoc, ← exp_add, time_shift, neg_sub, touch]

lemma touch_exp (t : ℝ) : p.touch S q t = exp t * p.touch S q 0 := by
  simp [touch, time, exp_add, mul_assoc]

lemma touch_mono : Monotone (p.touch S q) := by
  intro s t h
  rw [touch_exp S p q s, touch_exp S p q t]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (touch_nonneg ..)

lemma touch_bot (t : ℝ) :
    p.touch ⊥ q t = contact v (p.point t) (q.point t) := by
  rw [contact_eq (show (q.point t).1.toAdd = (p.point t).1.toAdd + _ * _ from (p.time_shift q t).symm),
    touch, poolCoeff_bot]
  rfl

lemma overlap_band (hxy : x ≤ y) (hl : y-x ≤ logPrime v.p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap v (p.band S x y a) (q.band S x y b) =
      share S * a * b * (p.touch S q y - p.touch S q x) := by
  classical
  rw [p.band_sum_leg, q.band_sum_leg, overlap_sum_left]
  have h (g : pool S p.g) :
      overlap v (leg (p.time x) (y-x) g.val a)
        (∑ h : pool S q.g, leg (q.time x) (y-x) h.val b) =
      b * poolCoeff (coeff v) S (q.j-p.j) p.g q.g *
        (a * (exp (p.time y) - exp (p.time x)) / Nat.card G) := by
    rw [overlap_sum_right, ← p.time_shift q,
      ← poolCoeff_congr v S _ g.2 (mem_pool_self S q.g),
      poolCoeff, tsum_fintype, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [overlap_leg hl _ _ _ hb, moment_leg _ _ (sub_nonneg.mpr hxy) ha,
      ← p.time_sub x y, add_sub_cancel]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_pool, touch, share]
  ring

lemma band_away (hxy : x ≤ y) (hyz : y ≤ z) (hl : z-x ≤ logPrime v.p) (a b : ℝ) :
    Away v (p.band S x y a) (q.band S y z b) := by
  intro i k ho
  rw [mul_eq_zero]
  by_contra! h
  obtain ⟨s,hs,h₁⟩ := p.band_support S h.1
  obtain ⟨t,ht,h₂⟩ := q.band_support S h.2
  obtain ⟨j,hj,_⟩ := ho
  rw [h₁,h₂] at hj
  exact (hs.2.trans_lt ht.1).ne' (p.sync_time q hl
    ⟨hs.1,hs.2.trans hyz⟩ ⟨hxy.trans_lt ht.1,ht.2⟩ hj).1.symm


/-! A Darboux refinement trick for the overlap bounds. -/

open Filter Topology

private lemma tighten {x y : ℝ} (hxy : x < y)
    (F : ℝ → ℝ) (hF : Monotone F) (e : ℝ → ℝ → ℝ)
    (hadd : ∀ s t u, x ≤ s → s < t → t < u → u ≤ y → e s u = e s t + e t u)
    (he : ∀ s t, x ≤ s → s < t → t ≤ y → e s t ≤ (t-s) * (F t - F s)) :
    e x y ≤ 0 := by
  have h (c : ℝ) (hc : 0 < c) :
      ∀ s t, s < t → x ≤ s → t ≤ y → e s t ≤ c * (F t - F s) := by
    refine concat_short (P := fun s t => x ≤ s → t ≤ y → _) finite_empty hc ?_ ?_
    · intro s t u hst htu h₁ h₂ hs hu
      rw [hadd s t u hs hst htu hu, ← sub_add_sub_cancel (F u) (F t) (F s), mul_add, add_comm (e s t)]
      exact add_le_add (h₂ (hs.trans hst.le) hu) (h₁ hs (htu.le.trans hu))
    · intro s t hst htc _ hs ht
      exact (he s t hs hst ht).trans
        (mul_le_mul_of_nonneg_right htc.le (sub_nonneg.mpr (hF hst.le)))
  rw [← zero_mul (F y - F x)]
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi 0) (tendsto_id.mul_const _))
    (mem_of_superset self_mem_nhdsWithin fun _ hc => h _ hc x y hxy le_rfl le_rfl)

lemma touch_le_diff (s t : ℝ) : (t-s) * p.touch S q s ≤ p.touch S q t - p.touch S q s := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t-s)) (p.touch_nonneg S q s)
  rw [le_sub_iff_add_le, ← add_one_mul]
  refine h.trans_eq ?_
  rw [touch_exp S p q s, touch_exp S p q t, ← mul_assoc, ← exp_add, sub_add_cancel]

lemma diff_touch_le (s t : ℝ) : p.touch S q t - p.touch S q s ≤ (t-s) * p.touch S q t := by
  linarith [touch_le_diff S p q t s]

lemma tighten_lower (hxy : x < y) {c : ℝ} (hc : 0 ≤ c)
    (e : ℝ → ℝ → ℝ)
    (hadd : ∀ s t u, x ≤ s → s < t → t < u → u ≤ y → e s u = e s t + e t u)
    (he : ∀ s t, x ≤ s → s < t → t ≤ y → c * ((t-s) * p.touch S q s) ≤ e s t) :
    c * (p.touch S q y - p.touch S q x) ≤ e x y := by
  apply sub_nonpos.mp
  refine tighten hxy (fun t => c * p.touch S q t)
    (fun _ _ h => mul_le_mul_of_nonneg_left (p.touch_mono S q h) hc)
    (fun s t => c * (p.touch S q t - p.touch S q s) - e s t) ?_ ?_
  · intro s t u hs h₁ h₂ hu
    rw [hadd s t u hs h₁ h₂ hu]
    ring
  · intro s t hs hst ht
    linarith [he s t hs hst ht, mul_le_mul_of_nonneg_left (p.diff_touch_le S q s t) hc]

lemma tighten_upper (hxy : x < y) {c : ℝ} (hc : 0 ≤ c)
    (e : ℝ → ℝ → ℝ)
    (hadd : ∀ s t u, x ≤ s → s < t → t < u → u ≤ y → e s u = e s t + e t u)
    (he : ∀ s t, x ≤ s → s < t → t ≤ y → e s t ≤ c * ((t-s) * p.touch S q t)) :
    e x y ≤ c * (p.touch S q y - p.touch S q x) := by
  apply sub_nonpos.mp
  refine tighten hxy (fun t => c * p.touch S q t)
    (fun _ _ h => mul_le_mul_of_nonneg_left (p.touch_mono S q h) hc)
    (fun s t => e s t - c * (p.touch S q t - p.touch S q s)) ?_ ?_
  · intro s t u hs h₁ h₂ hu
    rw [hadd s t u hs h₁ h₂ hu]
    ring
  · intro s t hs hst ht
    linarith [he s t hs hst ht, mul_le_mul_of_nonneg_left (p.touch_le_diff S q s t) hc]

end Lane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
