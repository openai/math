module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Gaussian cutoff and energy gates for the tidal multiplier

Elementary functions built from the smooth-step and exponential. In particular:
* `sash h x`: regularize 1/x with a Gaussian cutoff at scale h in √x;
  later resolve this smoothly also on the obstruction x=0 by a layers formula,
  to explicitly identify symbols. `chord2` is the squared angular distance
  (squared chord length).
* `gate x y`, `door p x y`: symmetric densities for a pair of energies, with
  the cutoff in their ratio (and for `door`, also in their magnitudes,
  staying in the valuation range [-p,p] where both energies are positive;
  no lift issues at zero).
* `tailLim`: linear limiting procedure at scale 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZPrice
open ZoomCalc

variable [Zoom]

section
variable {x y h : K} {p : ℝ}

lemma exp_neg_price (hx : 0 ≤ x) : Price 0 (-x).exp :=
  .of_le (.one) (K.exp_nonneg (.of_nonpos (neg_nonpos.mpr hx))) (by
    rw [← K.exp_zero]; exact K.exp_le_exp .zero (neg_nonpos.mpr hx))

lemma exp_neg_support (hx : 0 ≤ x) (h : (-x).exp ≠ 0) : Price 0 x := by
  have he : ExpOK (-x) := .of_nonpos (neg_nonpos.mpr hx)
  rw [← neg_neg x, ← K.log_exp he ((K.exp_nonneg he).lt_of_ne h.symm)]
  exact (Price.log _).neg

def sash (h x : K) : K :=
  ∫ᶻ t, (h^2)⁻¹ * K.exp (-(t * (x * (h^2)⁻¹))) ∂unitZ

section
variable {A B : Type} [Reps A B] {s : Set A} {g : A → K}

lemma lift_sash [GenericTheory] [IntegrationTheory] (hg : LiftsOn g s) (hn : ∀ i ∈ s, 0 ≤ g i) (h : K) :
    LiftsOn (fun i => sash h (g i)) s := by
  unfold sash; refine .integralZ_finite ?_
  rw [unitZ_set_k]
  refine .mul (.const _) (.exp (.neg (.mul (.snd .id) (.mul (hg.comp (.fst .id)
    (fun _ hi => hi.1)) (.const _)))) (fun i hi => .of_nonpos ?_))
  exact neg_nonpos.mpr (mul_nonneg hi.2.1 (mul_nonneg (hn _ hi.1) (by positivity)))

end

private lemma lift_ax (hx : 0 ≤ x) :
    LiftsOn (fun t : K => K.exp (-(t * (x * (h^2)⁻¹)))) (Set.Icc 0 1) :=
  .exp (.neg (.mul .id (.const _))) (fun _ ht =>
    .of_nonpos (neg_nonpos.mpr (mul_nonneg ht.1 (by positivity))))

lemma sash_zero (h : K) : sash h 0 = (h^2)⁻¹ := by
  simp only [sash, zero_mul, mul_zero, neg_zero, K.exp_zero, mul_one, unitZ_const]
lemma d_eq {f : K → K} {a b t : K} (h : HasDifZ f t 1 a) (e : a = b) : HasDifZ f t 1 b :=
  e ▸ h

variable [IntegrationTheory] [ElemTheory]

lemma sash_eq (hx : 0 ≤ x) :
    sash h x * x = 1 - K.exp (-(x * (h^2)⁻¹)) := by
  rw [sash, ← integralZ_mul_const, unitZ]
  let F := fun t => -K.exp (-(t * (x * (h^2)⁻¹)))
  rw [integralZ_eq_sub (f := F)]
  · change F 1 - F 0 = _
    unfold F
    rw [zero_mul, neg_zero, K.exp_zero, one_mul, neg_sub_neg]
  · change LiftsOn _ (Set.uIcc 0 1); rw [Set.uIcc_of_le zero_le_one]
    exact (lift_ax hx).neg
  · change LiftsOn _ (Set.uIcc 0 1); rw [Set.uIcc_of_le zero_le_one]
    exact .mul (.mul (.const _) (lift_ax hx)) (.const _)
  · intro t ht
    change t ∈ Set.uIoo 0 1 at ht
    rw [Set.uIoo_of_le zero_le_one] at ht
    refine d_eq ((((HasDifZ.id (x:=t) (v:=1)).mul (.const (x * (h^2)⁻¹))).neg.exp
      (.of_nonpos (neg_nonpos.mpr (mul_nonneg ht.1.le (by positivity))))).neg) ?_
    ring

lemma sash_exact (hh : ExactPrice p h) (hx : 0 ≤ x) (hfar : ¬Price (p+p) x) :
    sash h x = x⁻¹ := by
  have hne : x ≠ 0 := fun he => hfar (by rw [he]; exact .zero)
  refine mul_right_cancel₀ hne ?_
  rw [sash_eq hx, inv_mul_cancel₀ hne]
  suffices K.exp (-(x * (h^2)⁻¹)) = 0 by rw [this, sub_zero]
  by_contra he
  have hq := exp_neg_support (by positivity) he
  apply hfar
  zprice [hq, hh]

lemma price_weight_sash (h : K) (hx : 0 ≤ x) : Price 0 (sash h x * x) := by
  rw [sash_eq hx]
  exact .sub .one (exp_neg_price (by positivity))

/-- Arc estimate if `x` is price `a` along delta. If `a` cheaper (larger x) than
`2p`, also require sharp price at the center. -/
lemma arc_sash [ArcTheory] {f : K → K} {a : ℝ}
    (hh : ExactPrice p h) (hf : Arc f) (hn : ∀ t ∈ delta, 0 ≤ f t)
    (hp : ∀ t ∈ delta, Price a (f t))
    (hl : a < p+p → Low a (f 0)) : Arc (fun t => sash h (f t)) := by
  by_cases ha : a < p+p
  · refine (hf.inv hp (hl ha)).congr fun t ht => (sash_exact hh (hn _ ht) ?_).symm
    intro h
    zprice [hf.high_sub hp ht zero_mem_delta, hl ha, h, ha]
  refine arc_integralZ_finite ?_ ?_
  · rw [unitZ_set_k]
    intro u hu
    have h0 := hn 0 zero_mem_delta
    refine .mul (.const _) (.exp (.neg (.mul (.const _) (.mul hf (.const _))))
      (.of_nonpos (neg_nonpos.mpr (mul_nonneg hu.1 (by positivity)))) ?_)
    have hu' : Price 0 u := .of_le .one hu.1 hu.2
    have hg : ∀ t ∈ delta, Price 0 (-(u * (f t * (h^2)⁻¹))) := by
      intro t ht
      zprice [hp _ ht, hh, hu', ha]
    exact fun _ ht => (hg _ ht).sub (hg _ zero_mem_delta)
  · intro t ht; rw [unitZ_set_k]
    exact .mul (.const _) (lift_ax (hn _ ht))

def layer (h t x : K) : K :=
  2 / (h^2 * t^3) * K.exp (-(x * ((h*t)^2)⁻¹))

omit [IntegrationTheory] [ElemTheory] in
lemma lift_layer {A R : Type} [Reps A R] {s : Set A} {u f : A → K}
    (hh : h ≠ 0)
    (hu : LiftsOn u s) (hf : LiftsOn f s)
    (hun : ∀ i ∈ s, u i ≠ 0) (hfn : ∀ i ∈ s, 0 ≤ f i) :
    LiftsOn (fun i => layer h (u i) (f i)) s :=
  .mul (.div (.const _) (.mul (.const _) (hu.pow 3)) (fun _ hi =>
      mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ (hun _ hi))))
    (.exp (.neg (.mul hf (.inv ((LiftsOn.mul (.const _) hu).pow 2)
      (fun _ hi => pow_ne_zero _ (mul_ne_zero hh (hun _ hi))))))
      (fun _ hi => .of_nonpos (neg_nonpos.mpr (mul_nonneg (hfn _ hi) (by positivity)))))

lemma sash_layer (hh : h ≠ 0) (hx : 0 ≤ x) (hy : 0 < y) :
    sash (h*y) x - sash h x = ∫ᶻ t, layer h t x ∂boxZ y 1 := by
  let F (t : K) := -sash (h*t) x
  have ns : ∀ t ∈ Set.uIcc y 1, t ≠ 0 :=
    fun _ ht => ((lt_min hy zero_lt_one).trans_le ht.1).ne'
  have far : x ≠ 0 → F = fun t =>
      -((1 - K.exp (-(x * ((h*t)^2)⁻¹))) * x⁻¹) := by
    intro hn
    funext t; rw [← sash_eq hx, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [integralZ_eq_sub (f := F) _ (lift_layer hh .id (.const x) ns fun _ _ => hx)]
  · unfold F; rw [mul_one, neg_sub_neg]
  · intro t ht
    have tn := ns t (Set.uIoo_subset_uIcc_self ht)
    have d : HasDifZ (fun r => ((h*r)^2)⁻¹) t 1 (-(2 / (h^2 * t^3))) := by
      refine d_eq ((((HasDifZ.const h).mul (.id (x := t) (v := 1))).pow 2).inv
        (pow_ne_zero _ (mul_ne_zero hh tn))) ?_
      field_simp
      ring
    by_cases hn : x = 0
    · unfold layer F
      simp only [hn, sash_zero, zero_mul, neg_zero, K.exp_zero, mul_one]
      exact d_eq d.neg (neg_neg _)
    rw [far hn]
    have e := ((HasDifZ.const x).mul d).neg.exp
      (.of_nonpos (neg_nonpos.mpr (mul_nonneg hx (by positivity))))
    refine d_eq ((((HasDifZ.const 1).sub e).mul (.const x⁻¹)).neg) ?_
    unfold layer; field_simp; ring
  · have l : LiftsOn (fun t => ((h*t)^2)⁻¹) (Set.uIcc y 1) :=
      .inv ((LiftsOn.mul (.const _) .id).pow 2)
        (fun _ ht => pow_ne_zero _ (mul_ne_zero hh (ns _ ht)))
    by_cases hn : x = 0
    · unfold F; simp only [hn, sash_zero]; exact l.neg
    rw [far hn]
    exact .neg (.mul (.sub (.const _) (.exp (.neg (.mul (.const _) l)) (fun _ _ =>
      .of_nonpos (neg_nonpos.mpr (mul_nonneg hx (by positivity)))))) (.const _))

end

/-! ## Energy gates -/

variable {x y z : K} {a p : ℝ} {f g : K → K}
variable {A R : Type} [Reps A R] {S : Set A} {u v : A → K}

abbrev Firm (a : ℝ) (x : K) := 0 < x ∧ ExactPrice a x

lemma Firm.ne (h : Firm a x) : x ≠ 0 := h.1.ne'

lemma Firm.change (hx : Firm a x) (hy : High a (y - x)) : Firm a y := by
  zprice +sign [hx, hy]

lemma mon_firm (a : ℝ) : Firm a (mon a) := ⟨mon_pos a,.mon _⟩

lemma exists_firm (hx : 0 < x) : ∃ a, Firm a x := by
  obtain ⟨a,h⟩ := exists_exact hx.ne'
  exact ⟨a,hx,h⟩

lemma arc_supp {B : Type} [Arcs B] [Zero B] {k : K → B}
    (h : ∀ i ∈ delta, k i ≠ 0 → Arc k) : Arc k := by
  by_contra hn
  refine hn ((Arc.const 0).congr (fun i hi => Eq.symm (by
    by_contra hk; exact hn (h i hi hk))))

local notation "sw" => K.smoothTransition

lemma sw_support (hn : sw x ≠ 0) : 0 < x ∧ Low 0 x :=
  ⟨lt_of_not_ge (fun h => hn (K.smoothTransition.zero_of_nonpos h)),
    fun h => hn (K.smoothTransition.zero_of_small h)⟩

def stair (p : ℝ) (x : K) : K := sw (x / mon p)

lemma stair_support (h : stair p x ≠ 0) : 0 < x ∧ Low p x := by
  zprice +sign [sw_support h]

lemma price_stair (p : ℝ) (x : K) : Price 0 (stair p x) :=
  Price.smoothTransition _

lemma stair_one (hx : 0 < x) (hp : ¬Price p x) : stair p x = 1 :=
  K.smoothTransition.one_of_one_le ((one_le_div (mon_pos _)).mpr
    (le_of_not_gt (fun h => hp ((Price.mon p).of_le hx.le h.le))))

lemma stair_zero (hx : High p x) : stair p x = 0 :=
  by_contra (fun h => (stair_support h).2 hx)

lemma lift_stair (p : ℝ) (hu : LiftsOn u S) :
    LiftsOn (fun i => stair p (u i)) S :=
  .smoothTransition (hu.div (.const _) (fun _ _ => (mon_pos _).ne'))

lemma arc_stair [ArcTheory] [ElemTheory] (hf : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t - f 0)) :
    Arc (fun t => stair p (f t)) := by
  have hd : Arc (fun t => f t / mon p) :=
    hf.div (.const _) (fun _ _ => .mon p) (ExactPrice.mon p).low
  refine hd.smoothTransition fun t ht => ?_
  rw [← sub_div]
  zprice [hp t ht]

lemma rel_stair [ArcTheory] [ElemTheory] (p : ℝ) (hf : Arc f)
    (he : ∀ t ∈ delta, Firm a (f t)) :
    Arc (fun t => stair p (f t)) := by
  by_cases ha : a < p
  · exact (Arc.const 1).congr fun t ht =>
      (stair_one (he t ht).1 (by zprice [he t ht, ha])).symm
  exact arc_stair hf (fun t ht => by zprice [he t ht, he 0 zero_mem_delta, ha])

def cap (p : ℝ) (x : K) : K :=
  1 - stair p x - stair p (-x)

lemma price_cap (p : ℝ) (x : K) : Price 0 (cap p x) :=
  .sub (.sub .one (price_stair ..)) (price_stair ..)

lemma cap_neg (p : ℝ) (x : K) : cap p (-x) = cap p x := by
  rw [cap, cap, neg_neg, sub_right_comm]

lemma cap_one (h : High p x) : cap p x = 1 := by
  rw [cap, stair_zero h, stair_zero h.neg, sub_zero, sub_zero]

lemma cap_support (h : cap p x ≠ 0) : Price p x := by
  have pos (z : K) (hz : 0 < z) (hn : cap p z ≠ 0) : Price p z := by
    by_contra ha
    apply hn
    have : stair p (-z) = 0 :=
      by_contra (fun h => not_lt_of_ge (neg_nonpos.mpr hz.le) (stair_support h).1)
    rw [cap, stair_one hz ha, this, sub_zero, sub_self]
  rcases lt_trichotomy 0 x with hx|hx|hx
  · exact pos x hx h
  · rw [← hx]; exact .zero
  · rw [← neg_neg x]
    exact (pos _ (neg_pos.mpr hx) (by rwa [cap_neg])).neg

lemma lift_cap (p : ℝ) (hu : LiftsOn u S) : LiftsOn (fun i => cap p (u i)) S :=
  .sub (.sub (.const _) (lift_stair _ hu)) (lift_stair _ hu.neg)

lemma arc_cap [ArcTheory] [ElemTheory] (hf : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t - f 0)) : Arc (fun t => cap p (f t)) :=
  .sub (.sub (.const _) (arc_stair hf hp)) (arc_stair hf.neg (fun t ht => by
    rw [neg_sub_neg]; exact (hp t ht).sub_symm))

def window (p : ℝ) (x : K) : K :=
  stair p x * (1 - stair (-p) x)

lemma window_support (h : window p x ≠ 0) : 0 < x ∧ Low p x ∧ Price (-p) x := by
  obtain ⟨hx,hp⟩ := stair_support (left_ne_zero_of_mul h)
  refine ⟨hx,hp,by_contra (fun hn => h ?_)⟩
  rw [window, stair_one hx hn, sub_self, mul_zero]

lemma price_window (p : ℝ) (x : K) : Price 0 (window p x) :=
  ((price_stair p x).mul (.sub .one (price_stair (-p) x))).mono (zero_add _).ge

lemma window_one (hx : Firm a x) (h₁ : a < p) (h₂ : -p < a) : window p x = 1 := by
  rw [window, stair_one hx.1 (by zprice [hx,h₁]), stair_zero (by zprice [hx,h₂]),
    sub_zero, mul_one]

lemma rel_window [ArcTheory] [ElemTheory] (p : ℝ) (hf : Arc f)
    (he : ∀ t ∈ delta, Firm a (f t)) : Arc (fun t => window p (f t)) :=
  .mul (rel_stair _ hf he) (.sub (.const _) (rel_stair _ hf he))

lemma lift_window (p : ℝ) (hu : LiftsOn u S) : LiftsOn (fun i => window p (u i)) S :=
  .mul (lift_stair _ hu) (.sub (.const _) (lift_stair _ hu))

def root (x : K) : K := K.sqrt (4 * K.pi * x)
def chip (x : K) : K := root x / x

lemma firm_root (hx : Firm a x) : Firm (a/2) (root x) := by
  unfold root; zprice +sign [hx, K.pi_pos]

lemma firm_chip (hx : Firm a x) : Firm (-a/2) (chip x) := by
  unfold chip; zprice +sign [firm_root hx,hx]

lemma fourPi : 0 < 4 * K.pi := mul_pos (by norm_num) K.pi_pos

lemma root_sq (hx : 0 ≤ x) : root x ^ 2 = 4 * K.pi * x :=
  K.sq_sqrt (mul_nonneg fourPi.le hx)

lemma root_pos (hx : 0 < x) : 0 < root x := K.sqrt_pos.mpr (mul_pos fourPi hx)

lemma root_support (h : root x ≠ 0) : 0 < x :=
  pos_of_mul_pos_right
    (K.sqrt_pos.mp ((K.sqrt_nonneg _).lt_of_ne h.symm)) fourPi.le

lemma chip_support (h : chip x ≠ 0) : 0 < x :=
  root_support (fun he => h (by rw [chip, he, zero_div]))

lemma root_chip (hx : 0 < x) : root x * chip x = 4 * K.pi := by
  rw [chip, ← mul_div_assoc, ← sq, root_sq hx.le, mul_div_cancel_right₀ _ hx.ne']

lemma lift_root (hu : LiftsOn u S) : LiftsOn (fun i => root (u i)) S :=
  .sqrt (.mul (.const _) hu)

lemma rel_root [ElemTheory] (hf : Arc f) (he : ∀ t ∈ delta, Firm a (f t)) :
    Arc (fun t => root (f t)) := by
  refine .sqrt (p := a) (.mul (.const _) hf) (by zprice [he _ zero_mem_delta]) ?_
  intro t ht
  zprice [he t ht, he _ zero_mem_delta]

lemma rel_chip [ArcTheory] [ElemTheory] (hf : Arc f)
    (he : ∀ t ∈ delta, Firm a (f t)) : Arc (fun t => chip (f t)) :=
  (rel_root hf he).div hf (fun t ht => (he t ht).2.price) (he _ zero_mem_delta).2.low

def ratio (x y : K) : K := sw (y/x) * sw (x/y)

lemma price_ratio (x y : K) : Price 0 (ratio x y) :=
  ((Price.smoothTransition _).mul (.smoothTransition _)).mono (zero_add _).ge

lemma ratio_support (h : ratio x y ≠ 0) (hx : Firm a x) : Firm a y := by
  zprice +sign [hx, sw_support (left_ne_zero_of_mul h), sw_support (right_ne_zero_of_mul h)]

lemma ratio_one (hx : Firm a x) (hy : High a (y - x)) : ratio x y = 1 := by

  have h₁ : High 0 (1 - y/x) := by
    rw [one_sub_div hx.ne]
    zprice [hx,hy]
  have h₂ : High 0 (1 - x/y) := by
    rw [one_sub_div (hx.change hy).ne]
    zprice [hx,hy]
  rw [ratio, K.smoothTransition.one_of_small h₁,
    K.smoothTransition.one_of_small h₂, mul_one]

lemma rel_ratio [ArcTheory] [ElemTheory] (hf : Arc f) (hg : Arc g)
    (he : ∀ t ∈ delta, Firm a (f t)) (he' : ∀ t ∈ delta, Firm a (g t)) :
    Arc (fun t => ratio (f t) (g t)) := by
  have pair {f g : K → K} (hf : Arc f) (hg : Arc g)
      (he : ∀ t ∈ delta, Firm a (f t)) (he' : ∀ t ∈ delta, Firm a (g t)) :
      Arc (fun t => sw (g t / f t)) := by
    have h (t) (ht : t ∈ delta) : Price 0 (g t / f t) := by zprice [he t ht,he' t ht]
    exact (hg.div hf (fun _ ht => (he _ ht).2.price) (he _ zero_mem_delta).2.low
      ).smoothTransition (fun _ ht => (h _ ht).sub (h _ zero_mem_delta))
  exact .mul (pair hf hg he he') (pair hg hf he' he)

/-- Symmetric kernel density in radially unitary variables, energies
`x y` and probability angular measure. We leave a factor `4π` outside,
so the gate as is corresponds to `dφ dz`. -/
def gate (x y : K) : K :=
  ratio x y * (chip x * chip y)

def door (p : ℝ) (x y : K) : K :=
  window p x * window p y * gate x y

lemma gate_swap (x y : K) : gate x y = gate y x := by
  unfold gate ratio; rw [mul_comm (chip x), mul_comm (sw _)]

lemma door_swap (p : ℝ) (x y : K) : door p x y = door p y x := by
  unfold door; rw [gate_swap, mul_comm (window p x)]

lemma gate_support (h : gate x y ≠ 0) : ∃ a, Firm a x ∧ Firm a y := by
  obtain ⟨a,ha⟩ := exists_firm
    (chip_support (left_ne_zero_of_mul (right_ne_zero_of_mul h)))
  exact ⟨a, ha, ratio_support (left_ne_zero_of_mul h) ha⟩

lemma door_support (h : door p x y ≠ 0) :
    ∃ a, Firm a x ∧ Firm a y ∧ -p ≤ a ∧ a ≤ p := by
  obtain ⟨a,hx,hy⟩ := gate_support (right_ne_zero_of_mul h)
  exact ⟨a,hx,hy,by zprice [hx, window_support (left_ne_zero_of_mul (left_ne_zero_of_mul h))]⟩

lemma price_gate (hx : Firm a x) (hy : Firm a y) : Price (-a) (gate x y) := by
  unfold gate; zprice [price_ratio x y, firm_chip hx, firm_chip hy]

lemma price_door (p : ℝ) (x y : K) : Price (-p) (door p x y) := by
  by_cases hn : door p x y = 0
  · rw [hn]; exact .zero
  obtain ⟨a,hx,hy,-,hp⟩ := door_support hn
  unfold door; zprice [price_window p x, price_window p y, price_gate hx hy, hp]

lemma door_eq (hy : Firm a y) (h₁ : -p < a) (h₂ : a < p) :
    door p x y = gate x y := by
  by_cases hn : gate x y = 0
  · rw [door, hn, mul_zero]
  rw [gate_swap] at hn
  have hx := ratio_support (left_ne_zero_of_mul hn) hy
  rw [door, window_one hx h₂ h₁, window_one hy h₂ h₁, one_mul, one_mul]

lemma rel_door [ArcTheory] [ElemTheory] (p : ℝ) (hf : Arc f) (hg : Arc g)
    (he : ∀ t ∈ delta, Firm a (f t)) (he' : ∀ t ∈ delta, Firm a (g t)) :
    Arc (fun t => door p (f t) (g t)) :=
  .mul (.mul (rel_window _ hf he) (rel_window _ hg he'))
    (.mul (rel_ratio hf hg he he') (.mul (rel_chip hf he) (rel_chip hg he')))

lemma firm_walk [ArcTheory] (hf : Arc f) {s : K} (hs : s ∈ delta)
    (hx : Firm a (f s)) (hp : ∀ t ∈ delta, Price a (f t - f 0)) :
    ∀ t ∈ delta, Firm a (f t) := by
  have h0 : Price a (f 0) := by zprice [hp s hs,hx]
  have hb : ∀ t ∈ delta, Price a (f t) :=
    fun t ht => by zprice [hp t ht,h0]
  exact fun _ ht => hx.change (hf.high_sub hb ht hs)

lemma arc_door [ArcTheory] [ElemTheory] (hf : Arc f) (hg : Arc g)
    (he : ∀ t ∈ delta, Price p (f t - f 0)) (he' : ∀ t ∈ delta, Price p (g t - g 0)) :
    Arc (fun t => door p (f t) (g t)) := by
  refine arc_supp fun s hs hn => ?_
  obtain ⟨a,hx,hy,-,ha⟩ := door_support hn
  exact rel_door _ hf hg (firm_walk hf hs hx (fun _ ht => (he _ ht).mono ha))
    (firm_walk hg hs hy (fun _ ht => (he' _ ht).mono ha))

lemma lift_door (p : ℝ) (hu : LiftsOn u S) (hv : LiftsOn v S) :
    LiftsOn (fun i => door p (u i) (v i)) S := by
  refine .glue₂ (.and (.ne hu (.const 0)) (.ne hv (.const 0)))
    (.or (.high hu p) (.high hv p)) ?_ ?_ ?_
  · intro i _
    by_cases hx : u i = 0
    · exact .inr (.inl (by rw [hx]; exact .zero))
    by_cases hy : v i = 0
    · exact .inr (.inr (by rw [hy]; exact .zero))
    exact .inl ⟨hx,hy⟩
  · have h : {a | a ∈ S ∧ u a ≠ 0 ∧ v a ≠ 0} ⊆ S := fun _ hi => hi.1
    have l := hu.mono h
    have k := hv.mono h
    exact .mul (.mul (lift_window _ l) (lift_window _ k))
      (.mul (.mul (k.div l (fun _ hi => hi.2.1)).smoothTransition
                   (l.div k (fun _ hi => hi.2.2)).smoothTransition)
        (.mul ((lift_root l).div l (fun _ hi => hi.2.1))
              ((lift_root k).div k (fun _ hi => hi.2.2))))
  · refine (LiftsOn.const 0).congr (fun i hi => Eq.symm ?_)
    by_contra hn
    obtain ⟨_,hx,hy,-,hl⟩ := door_support hn
    zprice [hx,hy,hl,hi.2]

lemma scale_chip (hx : 0 < x) : x.sqrt * chip (x*y) = chip y := by
  unfold chip root
  rw [mul_left_comm _ x, K.sqrt_mul hx.le, ← mul_div_assoc,
      ← mul_assoc, ← sq, K.sq_sqrt hx.le, mul_div_mul_left _ _ hx.ne']

lemma scale_gate (hx : 0 < x) :
    x * gate (x*y) (x*z) = gate y z := by
  have e : x * (chip (x*y) * chip (x*z)) = chip y * chip z := by
    rw [← scale_chip (y:=y) hx, ← scale_chip (y:=z) hx,
      mul_mul_mul_comm x.sqrt, ← sq, K.sq_sqrt hx.le]
  unfold gate ratio
  rw [mul_div_mul_left _ _ hx.ne', mul_div_mul_left _ _ hx.ne', mul_left_comm x, e]

/-! ## Linear limiting

Force linearity also on junk (not bandlimited) fields, while agreeing with
the price limit as positive scale tends to zero.
-/

section
open Filter

variable {B : Type} [Prices B] [AddCommGroup B] [PriceGroup B]

omit [Zoom] in
lemma convs_add {u v : ℕ → B} {x y : B} (hx : Convs u x) (hy : Convs v y) :
    Convs (u + v) (x + y) :=
  fun q => ((hx q).and (hy q)).mono fun n h => by
    rw [Pi.add_apply, add_sub_add_comm]
    exact h.1.add h.2

variable [Module KC B] [PriceSMul KC B]

omit [PriceGroup B] in
lemma convs_smul {u : ℕ → B} {x : B} (hx : Convs u x) (c : KC) :
    Convs (c • u) (c • x) := by
  obtain ⟨s,h⟩ := exists_price c
  exact fun q => (hx (q-s)).mono fun n hn => by
    rw [Pi.smul_apply, ← smul_sub, ← add_sub_cancel s q]
    exact h.smul hn

theorem squeeze :
    ∃ L : (K → B) →ₗ[KC] B, ∀ u b, Convs (fun n => u (mon n)) b → L u = b := by
  let U : Submodule KC (K → B) :=
    { carrier := {u | ∃ b, Convs (fun n => u (mon n)) b}
      add_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_,convs_add hx hy⟩
      zero_mem' := ⟨0, .const 0⟩
      smul_mem' := fun c _ ⟨_,hx⟩ => ⟨_, convs_smul hx c⟩ }
  have h (u : U) : ∃ b, Convs (fun n => (u : K → B) (mon n)) b := u.2
  choose l hl using h
  let L : U →ₗ[KC] B :=
    { toFun := l
      map_add' := fun x y => (hl _).uniq (convs_add (hl x) (hl y))
      map_smul' := fun c x => (hl _).uniq (convs_smul (hl x) c) }
  obtain ⟨F,e⟩ := L.exists_extend
  refine ⟨F, fun u b hu => ?_⟩
  let i : U := ⟨u,b,hu⟩
  exact (LinearMap.congr_fun e i).trans ((hl i).uniq hu)

def tailLim : (K → B) →ₗ[KC] B := squeeze.choose

theorem tailLim_price [PriceComplete B] {w : K → B} {d : ℝ}
    (hw : ∀ {p q x y}, Firm p x → Firm q y → p ≤ q → Price (p+d) (w x - w y))
    (hx : Firm p x) : Price (p+d) (w x - tailLim w) := by
  have hc : PriceCauchy (fun n => w (mon n)) := by
    intro r
    obtain ⟨n,h⟩ := exists_nat_ge (r-d)
    refine ⟨n,fun i hi j hj => ?_⟩
    rcases le_total (i:ℝ) j with hij|hij
    · exact (hw (mon_firm _) (mon_firm _) hij).mono
        (sub_le_iff_le_add.mp (h.trans (Nat.cast_le.mpr hi)))
    · exact ((hw (mon_firm _) (mon_firm _) hij).mono
        (sub_le_iff_le_add.mp (h.trans (Nat.cast_le.mpr hj)))).sub_symm
  obtain ⟨b,hb⟩ := hc.complete
  rw [tailLim, squeeze.choose_spec w b hb]
  apply Price.sub_symm
  refine hb.sub_price ?_
  obtain ⟨n,h⟩ := exists_nat_ge p
  exact (eventually_ge_atTop n).mono (fun i hi =>
    (hw hx (mon_firm _) (h.trans (Nat.cast_le.mpr hi))).sub_symm)

end

/-! ## Squared chord -/

def chord2 (d : Fin 3 → K) : K := d ⬝ᵥ d

lemma chord2_nonneg (d : Fin 3 → K) : 0 ≤ chord2 d := by
  rw [chord2, ← krad_sq]
  exact sq_nonneg _

lemma chord2_neg (d : Fin 3 → K) : chord2 (-d) = chord2 d := by
  rw [chord2, chord2, neg_dotProduct, dotProduct_neg, neg_neg]

lemma chord2_smul (c : K) (d : Fin 3 → K) : chord2 (c • d) = c^2 * chord2 d := by
  rw [chord2, chord2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

@[zprice_rule chord2]
lemma valZ_chord2 (d : Fin 3 → K) : valZ (chord2 d) = 2 * valZ d := by
  have h : valZ (krad d) = valZ d :=
    le_antisymm (valZ_le_valZ.mpr (fun _ => price_krad_iff.mp))
      (valZ_le_valZ.mpr (fun _ => price_krad_iff.mpr))
  rw [chord2, ← krad_sq, valZ_pow, h, Nat.cast_ofNat]

variable {F : K → Fin 3 → K}

lemma arc_chord2 (h : Arc F) : Arc (fun t => chord2 (F t)) :=
  by unfold chord2 dotProduct; exact .sum fun i _ => (h.apply i).mul (h.apply i)

lemma lift_chord2 {F : A → Fin 3 → K} (h : LiftsOn F S) :
    LiftsOn (fun i => chord2 (F i)) S :=
  by unfold chord2 dotProduct; exact .sum fun i _ => (h.apply i).mul (h.apply i)

lemma arc_sash_chord2 [IntegrationTheory] [ArcTheory] [ElemTheory]
    (hx : ExactPrice p x) (h : Arc F)
    (hp : ∀ t ∈ delta, Price p (F t - F 0)) :
    Arc (fun t => sash x (chord2 (F t))) := by
  have : ∃ a, a ≤ p ∧ Price a (F 0) ∧ (a < p → Low a (F 0)) := by
    by_cases hp : Price p (F 0)
    · exact ⟨p,le_rfl,hp,fun h => (lt_irrefl _ h).elim⟩
    obtain ⟨a,ha⟩ := exists_exact (show F 0 ≠ 0 by zprice [hp])
    exact ⟨a,by zprice [ha,hp], ha.price, fun _ => ha.low⟩
  obtain ⟨a,ha,h0,hl⟩ := this
  refine arc_sash (a:=a+a) hx (arc_chord2 h) (fun _ _ => chord2_nonneg _) ?_ ?_
  · intro t ht; zprice [ha,h0,hp t ht]
  · intro e; zprice [e,hl]

lemma support_sash [IntegrationTheory] [ElemTheory] {d : Fin 3 → K}
    (hx : ExactPrice a x) (hy : ExactPrice p y) (hp : a ≤ p)
    (h : sash x (chord2 d) ≠ sash y (chord2 d)) : Price a d := by
  by_contra hn
  exact h ((sash_exact hx (chord2_nonneg _) (by zprice [hn])).trans
    (sash_exact hy (chord2_nonneg _) (by zprice [hn,hp])).symm)

lemma support_layer {d : Fin 3 → K} (hxy : Price p (x*y))
    (h : layer x y (chord2 d) ≠ 0) : Price p d := by
  have he := exp_neg_support (mul_nonneg (chord2_nonneg _) (by positivity)) (right_ne_zero_of_mul h)
  have hl := left_ne_zero_of_mul h
  zprice [hxy,he,hl]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
