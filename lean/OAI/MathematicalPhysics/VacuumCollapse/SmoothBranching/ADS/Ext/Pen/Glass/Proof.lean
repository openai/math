module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Angular cutoffs: proof

There are three parts:

* The speed test and its homogeneity. A scalar *tap* for a
  single gate has a cutoff and an inverse, based on the same
  speed with different thresholds.
* Arc regularity. We track only speed variations relative to the
  threshold or to the leading term of the speed itself.
  Together with the saturated momentum norm
  this gives joint widths across full phase space and improved widths.
* Lifting and rendering. Although the inverse formula has
  potentially vanishing denominators, the problem areas are
  protected by gates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Set Filter

section
open scoped ZoomCalc.ZRead

/-! ## Scalar properties -/

open Recipe

variable [Zoom]
local notation "S" => K.smoothTransition

namespace Scalar
variable {a u Q : K}

lemma trans (x : K) : S x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩

lemma mask_zero (ha : a ≤ 1/8) : mask S a = 0 :=
  K.smoothTransition.zero_of_nonpos (by linarith)

lemma mask_one (ha : 1/4 ≤ a) : mask S a = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

lemma off (ha : a ≤ 1/8) :
    tap S a u Q = 1 ∧ invTap S a u Q = 0 := by
  simp [tap, invTap, mask_zero ha]

lemma small {x : K} (hx : x ≤ Q) (hq : 0 < Q) : S (x / Q - 1) = 0 :=
  K.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hq).mpr hx))

lemma large {x : K} (hx : 2 * Q ≤ x) (hq : 0 < Q) : S (x / Q - 1) = 1 :=
  K.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr ((le_div_iff₀ hq).mpr (by rwa [one_add_one_eq_two])))

lemma rise (hu : 2 * Q ≤ u^2) (hq : 0 < Q) : tap S a u Q = 1 := by
  simp [tap, large hu hq]

lemma shut (ha : 1/4 ≤ a) (hu : u^2 ≤ Q) (hq : 0 < Q) : tap S a u Q = 0 := by
  simp [tap, small hu hq, mask_one ha]

lemma mute (hu : 16 * u^2 ≤ Q) (hq : 0 < Q) : invTap S a u Q = 0 := by
  simp [invTap, small hu hq]

lemma prod {x y : K} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x * y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma complement {x : K} (hx : x ∈ Icc 0 1) : 1 - x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

lemma tap_icc : tap S a u Q ∈ Icc 0 1 :=
  complement (prod (trans _) (complement (trans _)))

lemma charge {b : ℝ} (hq : 0 < Q) (hlow : Low (2*b) Q) :
    Price (-b) (invTap S a u Q) := by
  rcases le_or_gt (16*u^2) Q with h | h
  · rw [mute h hq]
    exact .zero
  have hlu : Low b u := by zprice +sign [h, hq, hlow]
  exact (((Price.smoothTransition _).mul (Price.smoothTransition _)).div hlu).mono (by linarith)

lemma active {b : ℝ} (hq : 0 < Q) (hlow : Low (2*b) Q)
    (ha : 1/4 ≤ a) (h : tap S a u Q ≠ 0) :
    invTap S a u Q * u = 1 ∧ Low b u := by
  have hu : Q < u^2 := lt_of_not_ge fun h' => h (shut ha h' hq)
  have hlu : Low b u := by zprice +sign [hu, hq, hlow]
  refine ⟨?_, hlu⟩
  rw [invTap, mask_one ha, large (by linarith) hq, one_mul,
    div_mul_cancel₀ _ hlu.ne_zero]

lemma scale (c : K) (hc : c ≠ 0) :
    tap S a (c*u) (c^2*Q) = tap S a u Q ∧
      c * invTap S a (c*u) (c^2*Q) = invTap S a u Q := by
  rw [tap, invTap, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hc),
    mul_left_comm 16, mul_div_mul_left _ _ (pow_ne_zero _ hc),
    mul_div_assoc', mul_div_mul_left _ _ hc]
  exact ⟨rfl,rfl⟩

end Scalar

/-! ## Momentum size -/

def energy (p : K4) := p ⬝ᵥ p
lemma energy_nonneg (p : K4) : 0 ≤ energy p :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (p i)
lemma energy_price {p : K4} {e : ℝ} (h : Price e p) : Price (2*e) (energy p) := by
  unfold energy
  zprice [h]
lemma energy_low {p : K4} {e : ℝ} (h : Low e p) : Low (2*e) (energy p) := by
  intro hq
  apply h
  rw [high_pi_iff]
  intro i
  have he : p i * p i ≤ energy p :=
    Finset.single_le_sum (f := fun j => p j * p j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  zprice +sign [he, hq]

def normSat (τ : K) (p : K4) : K := sat S τ (energy p)
lemma energy_le (τ : K) (p : K4) : energy p ≤ normSat τ p :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Scalar.trans _).2))

lemma sat_lower {τ : K} (ht : τ ≠ 0) (p : K4) :
    τ^2 ≤ 2 * normSat τ p := by
  rcases le_total (τ^2) (2 * energy p) with h | h
  · exact h.trans (by gcongr; apply energy_le)
  · rw [normSat, sat, Scalar.small h (sq_pos_of_ne_zero ht)]
    linarith [energy_nonneg p]

lemma sat_pos {τ : K} (ht : τ ≠ 0) (p : K4) : 0 < normSat τ p := by
  linarith [sat_lower ht p, sq_pos_of_ne_zero ht]

lemma sat_energy {τ : K} {p : K4} {e : ℝ} (ht : High e τ) (hp : Low e p) :
    normSat τ p = energy p := by
  rcases eq_or_ne τ 0 with rfl | hne
  · simp [normSat,sat]
  have he : 2 * τ^2 ≤ 2 * energy p := by
    zprice +sign [ht, energy_low hp, energy_nonneg p]
  simp [normSat, sat, Scalar.large he (sq_pos_of_ne_zero hne)]

lemma sat_low {τ : K} {p : K4} {e : ℝ} (hp : Low e p) :
    Low (2*e) (normSat τ p) := by
  zprice +sign [energy_le τ p, energy_low hp, energy_nonneg p]

/-! ## Test, angle, rotation -/

def scale (τ b : K) (p : K4) := b ^ 2 * normSat τ p

def cell (τ : K) (g : K4 → Wing.M4) (s : Stave K) (b : K4 → K)
    (x p : K4) (i : Ix) :=
  tap S (Gate s i x) (speed τ g s i x p) (scale τ (b x) p)

def recip (τ : K) (g : K4 → Wing.M4) (s : Stave K) (b : K4 → K)
    (x p : K4) (i : Ix) :=
  invTap S (Gate s i x) (speed τ g s i x p) (scale τ (b x) p)

section
variable (τ : K) (g : K4 → Wing.M4) (s : Stave K) (b : K4 → K)

lemma cutoff (i : Ix) (x p : K4) :
    (make τ g s b).χ i (x,p) = meet (cell τ g s b x p) i := by
  cases i <;> rfl

lemma inverse (i : Ix) (x p : K4) :
    (make τ g s b).I i (x,p) = factor τ i * recip τ g s b x p i := by
  cases i <;> rfl

end

lemma meet_zero {t : Ix → K} {i : Ix} (h : t i = 0) : meet t i = 0 := by
  rcases i with _ | (_|_) <;> simp [meet,h]

lemma meet_one {t : Ix → K} {i : Ix} (h : ∀ j, like i j → t j = 1) : meet t i = 1 := by
  cases i
  · exact h _ .rfl
  · rw [meet, h _ (by simp [like]), h _ (by simp [like]), mul_one]

lemma cutoff_icc {τ : K} {g : K4 → Wing.M4} {s : Stave K} {b : K4 → K}
    (i : Ix) (x p : K4) : (make τ g s b).χ i (x,p) ∈ Icc 0 1 := by
  rw [cutoff]
  have h (j) : cell τ g s b x p j ∈ Icc 0 1 := Scalar.tap_icc
  cases i
  · exact h _
  · exact Scalar.prod (h _) (h _)

lemma scale_pos {τ b : K} (ht : τ ≠ 0) (hb : b ≠ 0) (p : K4) :
    0 < scale τ b p :=
  mul_pos (sq_pos_of_ne_zero hb) (sat_pos ht p)

lemma scale_low {τ b : K} {e : ℝ} {p : K4} (hb : Low e b) (hp : Low e p) :
    Low (2 * (2 * e)) (scale τ b p) := by
  unfold scale
  zprice [hb, sat_low (τ := τ) hp]

lemma scale_lower (τ b : K) (p : K4) : b^2 * (p ⬝ᵥ p) ≤ scale τ b p :=
  mul_le_mul_of_nonneg_left (energy_le τ p) (sq_nonneg _)

lemma factor_price {r : Stave.Gear} {τ : K} (ht : Price r.pitch τ) (i : Ix) :
    Price (fee r i) (factor τ i) := by
  cases i
  · exact ht
  · exact .one

variable {ρ : Type} {r : Stave.Gear} {τ : K}
variable {g : (ρ → K) → K4 → Wing.M4} {s : (ρ → K) → Stave K}
variable {b : (ρ → K) → K4 → K}

lemma b_nonneg (h : r.Valid) : 0 ≤ r.b := h.η_nonneg.trans h.η_le

namespace Guard
variable (h : Guard r τ g s b)
include h

lemma valid : r.Valid := (h.quality.legal 0).valid

lemma high : High r.b τ :=
  ⟨_, by linarith [b_nonneg h.valid, h.valid.lt_pitch], h.pitch.price⟩

lemma low {v x i} (ha : 1/8 ≤ Gate (s v) i x) : Low r.b (b v x) :=
  (h.band.ready v x i ((by norm_num : (1:K)/16 ≤ 1/8).trans ha)).2.2.1

lemma active {v x i} {p : K4} (hp : Low r.b p)
    (hχ : (make τ (g v) (s v) (b v)).χ i (x,p) ≠ 0)
    (ha : 1/4 ≤ Gate (s v) i x) :
    (make τ (g v) (s v) (b v)).I i (x,p) * speed τ (g v) (s v) i x p = factor τ i ∧
    Low (2*r.b) (speed τ (g v) (s v) i x p) := by
  have hb := h.low ((by norm_num : (1:K)/8 ≤ 1/4).trans ha)
  rw [cutoff] at hχ
  have hc : cell τ (g v) (s v) (b v) x p i ≠ 0 :=
    fun he => hχ (meet_zero he)
  obtain ⟨he,hl⟩ := Scalar.active (scale_pos h.pos.ne' hb.ne_zero p) (scale_low hb hp) ha hc
  exact ⟨by rw [inverse, mul_assoc, recip, he, mul_one], hl⟩

lemma test (v) : Test r τ (g v) (s v) (make τ (g v) (s v) (b v)) where
  cutoff := cutoff_icc
  reciprocal _ _ _ hp hχ ha := (h.active hp hχ ha).1
  low _ _ _ hp hχ ha := (h.active hp hχ ha).2
  paid i x p hp := by
    rw [inverse, recip]
    apply (factor_price h.pitch.price i).mul
    rcases le_total (Gate (s v) i x) (1/8) with ha | ha
    · rw [(Scalar.off ha).2]
      exact .zero
    · have hb := h.low ha
      exact Scalar.charge (scale_pos h.pos.ne' hb.ne_zero p) (scale_low hb hp)
  conic i x p a ha hp hp' := by
    have hq : scale τ (b v x) (a • p) = a^2 * scale τ (b v x) p := by
      rw [scale, scale, sat_energy h.high hp, sat_energy h.high hp',
          energy, energy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hs (j) : speed τ (g v) (s v) j x (a • p) =
        a * speed τ (g v) (s v) j x p := by rw [speed, speed, smul_dotProduct, smul_eq_mul]
    constructor
    · have hc : cell τ (g v) (s v) (b v) x (a • p) = cell τ (g v) (s v) (b v) x p := by
        funext j
        rw [cell, cell, hs, hq, (Scalar.scale a ha.ne').1]
      rw [cutoff, cutoff, hc]
    · rw [inverse, inverse, mul_left_comm, recip, recip, hs, hq, (Scalar.scale a ha.ne').2]

lemma angle (v) : Angle r τ (g v) (s v) (b v) (make τ (g v) (s v) (b v)) where
  clear i x p hp hc := by
    rw [cutoff]
    refine meet_one fun j hj => ?_
    rcases le_or_gt (Gate (s v) j x) (1/8) with ha | ha
    · exact (Scalar.off ha).1
    · have hq := scale_pos h.pos.ne' (h.low ha.le).ne_zero p
      refine Scalar.rise ((mul_le_mul_of_nonneg_right
        (by norm_num : (2:K) ≤ 4) hq.le).trans ?_) hq
      rw [scale, sat_energy h.high hp, ← mul_assoc]
      exact hc j hj ha
  shut i x p ha hs := by
    rw [cutoff]
    have hb := h.low ((by norm_num : (1:K)/8 ≤ 1/4).trans ha)
    exact meet_zero (Scalar.shut ha (hs.trans (scale_lower ..))
      (scale_pos h.pos.ne' hb.ne_zero p))
  mute i x p hm := by
    rw [inverse, recip]
    apply mul_eq_zero_of_right
    rcases le_or_gt (Gate (s v) i x) (1/8) with ha | ha
    · exact (Scalar.off ha).2
    · exact Scalar.mute ((hm.resolve_left ha.not_ge).trans (scale_lower ..))
        (scale_pos h.pos.ne' (h.low ha.le).ne_zero p)

end Guard

lemma meet_perm (σ : Equiv.Perm Bool) {t t' : Ix → K}
    (h : ∀ i, t' (i.map σ) = t i) (i : Ix) :
    meet t' (i.map σ) = meet t i := by
  cases i
  · exact h none
  · simp only [Option.map_some, meet, ← h]
    have hne : σ false ≠ σ true := σ.injective.ne (by decide)
    generalize σ false = a, σ true = b at *
    cases a <;> cases b <;> simp_all [mul_comm]

lemma rotate {σ : Equiv.Perm Bool} {ε : Ix → K}
    {g g' : K4 → Wing.M4} {s s' : Stave K} {b b' : K4 → K}
    {x p x' p' : K4}
    (h : Compat σ ε τ g s b x p g' s' b' x' p') (i : Ix) :
    (make τ g' s' b').χ (i.map σ) (x',p') = (make τ g s b).χ i (x,p) ∧
    (make τ g' s' b').I (i.map σ) (x',p') = ε i * (make τ g s b).I i (x,p) := by
  have hcell (j : Ix) :
      cell τ g' s' b' x' p' (j.map σ) = cell τ g s b x p j ∧
      recip τ g' s' b' x' p' (j.map σ) = ε j * recip τ g s b x p j := by
    rw [cell, cell, recip, recip]
    rcases h.cell j with ⟨ha,ha'⟩ | ⟨ha,hb,hs⟩
    · rw [(Scalar.off ha).1,(Scalar.off ha).2,(Scalar.off ha').1,(Scalar.off ha').2,mul_zero]
      exact ⟨rfl,rfl⟩
    · have he := h.sign j
      have hne : ε j ≠ 0 := fun he' => by simp [he'] at he
      have hq : scale τ (b' x') p' = (ε j)^2 * scale τ (b x) p := by
        simp [scale, hb, he, normSat, energy, h.norm]
      rw [hs, hq, ha]
      refine ⟨(Scalar.scale _ hne).1, ?_⟩
      apply mul_left_cancel₀ hne
      rw [(Scalar.scale _ hne).2, ← mul_assoc, ← sq, he, one_mul]
  have hf : factor τ (i.map σ) = factor τ i := by cases i <;> rfl
  rw [cutoff, cutoff, inverse, inverse, hf, (hcell i).2]
  exact ⟨meet_perm σ (fun j => (hcell j).1) i, mul_left_comm ..⟩

/-! ## The scalar arc test

Suppose along an arc the threshold-square Q has a fixed scale.
If speed is large compared to this threshold we're outside the
transition; if not, we can test the transition at price zero.
In either case we're fine with arc inversion: in use the speed
has fixed scale.
-/

namespace Scalar
variable [ArcTheory] [ElemTheory]
variable {a u Q : K → K} {e : ℝ}

omit [ArcTheory] in
lemma arc_trans (ha : Arc a) (h : ∀ t ∈ delta, Price 0 (a t)) :
    Arc (fun t => S (a t)) :=
  ha.smoothTransition fun t ht => (h t ht).sub (h 0 zero_mem_delta)

lemma arc_price (hm : Arc (fun t => mask S (a t))) (hu : Arc u) (hq : Arc Q)
    (pos : ∀ t ∈ delta, 0 < Q t)
    (low : ∀ t ∈ delta, ExactPrice (2*e) (Q t))
    (small : ∀ t ∈ delta, Price e (u t)) :
    Arc (fun t => tap S (a t) (u t) (Q t)) ∧
    Arc (fun t => invTap S (a t) (u t) (Q t)) := by
  have trans' {x : K → K} (hx : Arc x) (hx' : ∀ t ∈ delta, Price (2*e) (x t)) :
      Arc (fun t => S (x t / Q t - 1)) := by
    apply arc_trans ((hx.div hq (fun _ ht => (low _ ht).price)
      (low _ zero_mem_delta).low).sub (.const 1))
    intro t ht
    zprice [hx' _ ht, low _ ht]
  have hsq (t) (ht : t ∈ delta) : Price (2*e) (u t ^ 2) := by zprice [small _ ht]
  constructor
  · exact .sub (.const _) (hm.mul (.sub (.const _) (trans' (hu.pow 2) hsq)))
  · by_cases h : High e (u 0)
    · refine (Arc.const 0).congr fun t ht => Eq.symm (mute ?_ (pos t ht))
      have ht' : High e (u t) := by
        zprice [hu.high_sub small ht zero_mem_delta, h]
      zprice +sign [ht', low t ht, pos t ht]
    · exact (hm.mul (trans' (.mul (.const 16) (hu.pow 2))
        (fun t ht => by zprice [hsq t ht]))).div hu small h

lemma arc_tap (ha : Arc a) (hu : Arc u) (hq : Arc Q)
    (pa : ∀ t ∈ delta, Price 0 (a t))
    (pos : ∀ t ∈ delta, 0 < Q t)
    (low : ∀ t ∈ delta, ExactPrice (2*e) (Q t)) (tame : Tame e u) :
    Arc (fun t => tap S (a t) (u t) (Q t)) ∧
    Arc (fun t => invTap S (a t) (u t) (Q t)) := by
  have hm : Arc (fun t => mask S (a t)) := by
    refine arc_trans (((Arc.const 8).mul ha).sub (.const 1)) fun t ht => ?_
    zprice [pa t ht]
  rcases tame with hp | ⟨d,hd⟩
  · exact arc_price hm hu hq pos low hp
  rcases le_or_gt e d with he | he
  · exact arc_price hm hu hq pos low (fun _ ht => (hd _ ht).price.mono he)
  have big (t) (ht : t ∈ delta) : 2 * Q t ≤ u t ^ 2 := by
    zprice +sign [low t ht, hd t ht, he]
  exact ⟨(Arc.const 1).congr (fun t ht => (rise (big t ht) (pos t ht)).symm),
    (hm.div hu (fun _ ht => (hd _ ht).price) (hd _ zero_mem_delta).low).congr fun t ht => by
      rw [invTap, large ((big t ht).trans (by linarith [sq_nonneg (u t)])) (pos t ht), mul_one]⟩

end Scalar

lemma arc_dot {p q : K → K4} (hp : Arc p) (hq : Arc q) :
    Arc (fun t => p t ⬝ᵥ q t) :=
  Arc.sum fun i _ => (hp.apply i).mul (hq.apply i)

/-- The squared saturation has fixed scale, even near zero momentum. -/
structure Saturated (e : ℝ) (τ : K) (p : K → K4) : Prop where
  arc : Arc (fun t => normSat τ (p t))
  pos (t) : t ∈ delta → 0 < normSat τ (p t)
  scale (t) : t ∈ delta → ExactPrice (2*e) (normSat τ (p t))

lemma saturated_energy {e : ℝ} {p : K → K4} (ht : High e τ) (hp : Arc p)
    (he : ∀ t ∈ delta, ExactPrice e (p t)) : Saturated e τ p := by
  have h (t) (hd : t ∈ delta) := sat_energy ht (he _ hd).low
  exact
    { arc := (arc_dot hp hp).congr (fun t hd => (h t hd).symm)
      pos := fun t hd => (energy_nonneg _ |>.trans (energy_le ..)).lt_of_ne'
        (sat_low (he t hd).low).ne_zero
      scale := fun t hd =>
        ⟨by rw [h t hd]; exact energy_price (he _ hd).price, sat_low (he t hd).low⟩ }

lemma saturated_knee [ElemTheory] {e : ℝ} {p : K → K4} (ht : ExactPrice e τ)
    (hp : Arc p) (he : ∀ t ∈ delta, Price e (p t)) : Saturated e τ p := by
  have h (t) (hd : t ∈ delta) := energy_price (he t hd)
  refine ⟨?_, fun _ _ => sat_pos ht.low.ne_zero _, ?_⟩
  · have ha : Arc (fun t => S (2 * energy (p t) / τ^2 - 1)) := by
      refine Scalar.arc_trans ?_ fun t hd => by zprice [ht, h t hd]
      simp only [div_eq_mul_inv]
      exact .sub (.mul (.mul (.const _) (arc_dot hp hp)) (.const _)) (.const _)
    exact .add (arc_dot hp hp) (.mul (.const _) (.sub (.const _) ha))
  · intro t hd
    constructor
    · unfold normSat sat
      zprice [Price.smoothTransition (2 * energy (p t) / τ^2 - 1), h t hd, ht]
    · zprice +sign [ht, sat_lower ht.low.ne_zero (p t)]

/-- Speed test at one gate along an arc. -/
def Watch (e : ℝ) (a b u : K → K) : Prop :=
  (∀ t ∈ delta, a t ≤ 1/8) ∨
    (Arc a ∧ (∀ t ∈ delta, Price 0 (a t)) ∧
      Arc b ∧ Arc u ∧
      ∃ d : ℝ, (∀ t ∈ delta, ExactPrice d (b t)) ∧ Tame (e + d) u)

section
variable [ArcTheory] [ElemTheory]

lemma arc_recipe {e : ℝ} {g : K → K4 → Wing.M4} {s : K → Stave K}
    {b : K → K4 → K} {x p : K → K4} (hs : Saturated e τ p)
    (hw : ∀ i, Watch e (fun t => Gate (s t) i (x t)) (fun t => b t (x t))
      (fun t => speed τ (g t) (s t) i (x t) (p t))) (i : Ix) :
    Arc (fun t => (make τ (g t) (s t) (b t)).χ i (x t,p t)) ∧
    Arc (fun t => (make τ (g t) (s t) (b t)).I i (x t,p t)) := by
  have hc (j) :
      Arc (fun t => cell τ (g t) (s t) (b t) (x t) (p t) j) ∧
      Arc (fun t => recip τ (g t) (s t) (b t) (x t) (p t) j) := by
    rcases hw j with off | ⟨ha,pa,hb,hu,d,hd,ht⟩
    · exact ⟨(Arc.const 1).congr (fun t h => (Scalar.off (off _ h)).1.symm),
        (Arc.const 0).congr (fun t h => (Scalar.off (off _ h)).2.symm)⟩
    · exact Scalar.arc_tap ha hu ((hb.pow 2).mul hs.arc) pa
        (fun t h => mul_pos (sq_pos_of_ne_zero (hd t h).low.ne_zero) (hs.pos _ h))
        (fun t h => by unfold scale; zprice [hd t h, hs.scale t h]) ht
  simp only [cutoff,inverse]
  refine ⟨?_, (Arc.const _).mul (hc i).2⟩
  cases i
  · exact (hc none).1
  · exact (hc _).1.mul (hc _).1

lemma probe {e : ℝ} {g : K → K4 → Wing.M4} {s : K → Stave K}
    {b : K → K4 → K} {x p : K → K4} (h : Probe e τ g s b x p) (i : Ix) :
    Arc (fun t => (make τ (g t) (s t) (b t)).χ i (x t,p t)) ∧
    Arc (fun t => (make τ (g t) (s t) (b t)).I i (x t,p t)) := by
  by_cases ht : High e τ
  · exact arc_recipe (saturated_energy ht h.arc h.scale_p) h.at_gate i
  obtain ⟨e',ht'⟩ := exists_exact (Low.ne_zero ht)
  have he : e' ≤ e := by zprice [ht', ht]
  have hsat := saturated_knee ht' h.arc (fun _ hd => (h.scale_p _ hd).price.mono he)
  refine arc_recipe hsat (fun j => ?_) i
  rcases h.at_gate j with ho | ⟨ha,pa,hb,hu,d,hd,hm⟩
  · exact Or.inl ho
  · exact Or.inr ⟨ha,pa,hb,hu,d,hd,
      hm.imp_left (fun hm _ hh => (hm _ hh).mono (by linarith))⟩

end

/-! ## Regularity of velocities

We only need this through bright areas. For H, we pick a
single back branch; its applicability persists through the disc.
-/

open DSL

lemma gate_uniform (h : Stave.Quality r g s) (i : Ix) :
    UniformZ r.b (fun z : (ρ → K) × K4 => Gate (s z.1) i z.2) := by
  cases i with
  | none => exact h.flag
  | some e => exact (h.wing e).chart.pad

lemma gate_price (h : Stave.Quality r g s) (i : Ix) (v x) :
    Price 0 (Gate (s v) i x) := by
  have hc : Gate (s v) i x ∈ Icc 0 1 := by
    cases i with
    | none => exact (h.legal v).sail.flag _
    | some e => exact ((h.legal v).wing e).chart.pad _
  exact Price.one.of_le hc.1 hc.2

lemma still_pos {u w : K} (hw : High 0 (w - u)) (hu : Stave.Bright u) :
    0 < w := by
  obtain ⟨c,hc,h⟩ := hu
  have : 0 < K.real c := by zprice +sign [hc]
  zprice +sign [hw,h,hc,this]

def BasePos (c : (ρ → K) → Chart K) (z : (ρ → K) × Coord K) :=
  (c z.1).pos z.2

def LiftBranch (c : (ρ → K) → Chart K) (j : Branch) (z : (ρ → K) × K4) :=
  (z.1, (c z.1).back j z.2)

lemma ruling_dif (c : (ρ → K) → Chart K) (v x) :
    difZ (c v).pos x (0,1) = difZ (BasePos c) (v,x) (0,0,1) :=
  difZ_congr_line (Eventually.of_forall fun _ => by simp [BasePos])

lemma ruling_rep {e : Bool} (h : Stave.Quality r g s)
    (z : (ρ → K) × K4) {c : (ρ → K) → Chart K}
    (hc : c = fun v => ((s v).wing e).chart) (j : Branch)
    (hp : 0 < (c z.1).pad z.2) (hs : 0 < (c z.1).share j z.2) :
    V τ (g z.1) (s z.1) (some e) z.2 =
      -difZ (BasePos c) (LiftBranch c j z) (0,0,1) := by
  have hl : (c z.1).Legal := by rw [hc]; exact ((h.legal _).wing e).chart
  rw [LiftBranch, ← ruling_dif]
  conv_lhs => rw [← hl.pos_back hp hs]
  subst c
  exact V_pos hl (by rw [hl.light_back hp hs]; exact hp)

section
variable [ArcTheory] [Finite ρ]

lemma gate_high (h : Stave.Quality r g s) (i : Ix)
    {v x} {z : (ρ → K) × K4} (hz : z ∈ disc r.b (v,x)) :
    High 0 (Gate (s z.1) i z.2 - Gate (s v) i x) := by
  simpa only [zero_add, sub_self] using
    ((gate_uniform h i).hol _).high_sub_disc (fun _ _ => gate_price h i _ _) hz
      mem_disc_self (mem_disc.mp hz)

lemma stable_share {c : (ρ → K) → Chart K}
    (hc : Chart.Quality r.b r.b c) {v x} (hp : 0 < (c v).pad x) :
    ∃ j, ∀ z ∈ disc r.b (v,x), 0 < (c z.1).share j z.2 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le
    (f := fun _ => 1/16) (g := fun j => (c v).share j x) Finset.univ_nonempty
    (by rw [(hc.legal _).sum_share hp]; norm_num [Branch])
  refine ⟨j, fun z hz => still_pos (u := (c v).share j x) ?_
    ⟨1/16, by norm_num, by simpa [map_ofNat] using hj⟩⟩
  have hprice (y : (ρ → K) × K4) : Price 0 ((c y.1).share j y.2) :=
    Price.one.of_le ((hc.legal _).share j _).1 ((hc.legal _).share j _).2
  simpa only [zero_add, sub_self] using
    ((hc.share j).hol _).high_sub_disc (fun y _ => hprice y) hz mem_disc_self (mem_disc.mp hz)

lemma lift_close {c : (ρ → K) → Chart K}
    (hc : Chart.Quality r.b r.b c) (hr : r.Valid) {v x} {j : Branch}
    (hp : ∀ z ∈ disc r.b (v,x), 0 < (c z.1).pad z.2)
    (hs : ∀ z ∈ disc r.b (v,x), 0 < (c z.1).share j z.2)
    {z : (ρ → K) × K4} (hz : z ∈ disc (2*r.b) (v,x)) :
    LiftBranch c j z ∈ disc r.b (LiftBranch c j (v,x)) := by
  have hz' := disc_anti (by linarith [b_nonneg hr] : r.b ≤ 2*r.b) hz
  have hb := ((hc.back j).hol _).high_sub_of_difZ
    (fun y hy _ => hc.dif_back (hp y hy) (hs y hy)) hz' mem_disc_self (mem_disc.mp hz)
  have hb' : High r.b ((c z.1).back j z.2 - (c v).back j x) :=
    hb.mono (by linarith)
  apply mem_disc.mpr
  exact high_prod_iff.mpr ⟨(mem_disc.mp hz').fst, hb'⟩

def Bounded (r : Stave.Gear) (V : (ρ → K) → K4 → K4) (v : ρ → K) (x : K4) : Prop :=
  Price (-2*r.b) (V v x) ∧ Hol (Function.uncurry V) (disc (2*r.b) (v,x))

lemma bounded_ruling (h : Stave.Quality r g s) {e : Bool} {v x}
    (ha : Stave.Bright (Gate (s v) (some e) x)) :
    Bounded r (fun v => V τ (g v) (s v) (some e)) v x := by
  let c := fun v => ((s v).wing e).chart
  have hc : Chart.Quality r.b r.b c := (h.wing e).chart
  have hr := (h.legal v).valid
  have hp (z) (hz : z ∈ disc r.b (v,x)) : 0 < (c z.1).pad z.2 :=
    still_pos (gate_high h (some e) hz) ha
  obtain ⟨j,hs⟩ := stable_share hc (v := v) (x := x) (hp _ mem_disc_self)
  have he (z) (hz : z ∈ disc r.b (v,x)) :
      V τ (g z.1) (s z.1) (some e) z.2 = -difZ (BasePos c) (LiftBranch c j z) (0,0,1) :=
    ruling_rep h z rfl j (hp z hz) (hs z hz)
  constructor
  · dsimp only
    rw [he (v,x) mem_disc_self]
    have hl : 0 < (c v).light ((c v).back j x) :=
      ((hc.legal v).light_back (hp _ mem_disc_self) (hs _ mem_disc_self)).symm ▸
        hp (v,x) mem_disc_self
    exact (hc.dif_pos hl (h := (0,0,1)) (by zprice [])).neg.mono (by linarith [b_nonneg hr])
  · intro z za hz
    have hz' (t) (ht : t ∈ delta) := disc_anti
      (by linarith [b_nonneg hr] : r.b ≤ 2*r.b) (hz ht)
    have la : Arc (fun t => LiftBranch c j (z t)) :=
      za.fst.pair ((hc.back j).hol _ za (fun t ht => hz' t ht))
    have hb : Hol (BasePos c) (disc r.b (LiftBranch c j (v,x))) := hc.pos.hol _
    exact (hb.arc_difZ (.disc ..) la (.const _) (fun _ ht => lift_close hc hr hp hs
      (hz ht))).neg.congr (fun t ht => (he _ (hz' t ht)).symm)

lemma bounded_velocity (h : Stave.Quality r g s) (ht : ExactPrice r.pitch τ)
    (v x) (i) (ha : Stave.Bright (Gate (s v) i x)) :
    Bounded r (fun v => V τ (g v) (s v) i) v x := by
  cases i with
  | some e => exact bounded_ruling h ha
  | none =>
    constructor
    · dsimp only [V, velocity]
      zprice [ht, (h.legal v).nominal.inv_price x, (h.legal v).sail.freq (x := x) ha]
    · intro z za hz
      have hr := (h.legal v).valid
      have hz' : MapsTo z delta (disc r.b (v,x)) :=
        fun _ ht => disc_anti (by linarith [b_nonneg hr] : r.b ≤ 2*r.b) (hz ht)
      have ai := h.nominal_inv.hol _ za hz'
      have av := (Arc.const τ).smul (h.freq.hol _ za hz')
      exact fun i => arc_dot (ai i) av

/-! ## Joint widths

Work with an arc in spacetime, parameter and momentum.
Gates are stable into the r.b disc. If not too dim at the center,
we can read band and velocity throughout. Speed variation is
then high enough by Schwarz. This establishes Watch.

The accounting will allow width 1000*pitch in general
(near zero momentum we ensure motion in momentum is small
compared to the knee). For sufficient momenta, it will also
allow width 1000*r.b.
-/

namespace Guard
variable (h : Guard r τ g s b)
include h

lemma side {v x} {i} (ha : 1/10 ≤ Gate (s v) i x)
    {z : (ρ → K) × K4} (hz : z ∈ disc r.b (v,x)) : 1/16 ≤ Gate (s z.1) i z.2 := by
  by_contra! hn
  have hd : Gate (s z.1) i z.2 - Gate (s v) i x ≤ -(1/32) := by linarith
  zprice +sign [hd, gate_high h.quality i hz]

lemma bright {v x} {i} (ha : 1/10 ≤ Gate (s v) i x)
    {z : (ρ → K) × K4} (hz : z ∈ disc r.b (v,x)) : Stave.Bright (Gate (s z.1) i z.2) :=
  ⟨1/16, by norm_num, by simpa [map_ofNat] using h.side ha hz⟩

lemma off {v x} {i} (ha : Gate (s v) i x < 1/10)
    {z : (ρ → K) × K4} (hz : z ∈ disc r.b (v,x)) : Gate (s z.1) i z.2 ≤ 1/8 := by
  by_contra! hn
  have hd : 1/50 ≤ Gate (s z.1) i z.2 - Gate (s v) i x := by linarith
  zprice +sign [hd, gate_high h.quality i hz]

lemma speed_shift {v x i} (ha : 1/10 ≤ Gate (s v) i x)
    {e : ℝ} {p p' : K4} {v' x'}
    (hp : Price e p) (hp' : High (e+3*r.b) (p'-p))
    (hz : (v',x') ∈ disc (10*r.b) (v,x)) :
    High (e+r.b) (speed τ (g v') (s v') i x' p' - speed τ (g v) (s v) i x p) := by
  let u := fun z : (ρ → K) × K4 => V τ (g z.1) (s z.1) i z.2
  have hb := b_nonneg h.valid
  have hu : Hol u (disc (2*r.b) (v,x)) :=
    (bounded_velocity h.quality h.pitch _ _ _ (h.bright ha mem_disc_self)).2
  have pu (z) (hz : z ∈ disc (2*r.b) (v,x)) : Price (-2*r.b) (u z) :=
    (bounded_velocity h.quality h.pitch _ _ _
      (h.bright ha (disc_anti (by linarith : r.b ≤ 2*r.b) hz))).1
  have hz' := disc_anti (by linarith : 2*r.b ≤ 10*r.b) hz
  change High _ (p' ⬝ᵥ u (v',x') - p ⬝ᵥ u (v,x))
  rw [← sub_add_sub_cancel _ (p ⬝ᵥ u (v',x')),
      ← sub_dotProduct, ← dotProduct_sub]
  apply High.add
  · zprice [hp', pu _ hz']
  · zprice [hp, hb, hu.high_sub_disc pu hz' mem_disc_self (mem_disc.mp hz)]

omit h [Finite ρ] [ArcTheory] in
lemma tame_of_shift {e : ℝ} {u : K → K} {x : K} (h : ∀ t ∈ delta, High e (u t - x)) :
    Tame e u := by
  by_cases hx : High e x
  · exact Or.inl fun t ht => by zprice [hx,h _ ht]
  · obtain ⟨c,hc⟩ := exists_exact (Low.ne_zero hx)
    exact Or.inr ⟨c, fun t ht => by zprice [hx,hc,h _ ht]⟩

lemma watch {z : K → (ρ → K) × K4} {P : K → K4} {e : ℝ}
    (az : Arc z) (ap : Arc P) {v x} {p : K4}
    (hp : Price e p) (dp : ∀ t ∈ delta, High (e+3*r.b) (P t-p))
    (dz : MapsTo z delta (disc (10*r.b) (v,x))) (i : Ix) :
    Watch e (fun t => Gate (s (z t).1) i (z t).2)
      (fun t => b (z t).1 (z t).2)
      (fun t => speed τ (g (z t).1) (s (z t).1) i (z t).2 (P t)) := by
  have hb := b_nonneg h.valid
  have dz' : MapsTo z delta (disc r.b (v,x)) :=
    fun _ ht => disc_anti (by linarith : r.b ≤ 10*r.b) (dz ht)
  have dz'' : MapsTo z delta (disc (2*r.b) (v,x)) :=
    fun _ ht => disc_anti (by linarith : 2*r.b ≤ 10*r.b) (dz ht)
  rcases lt_or_ge (Gate (s v) i x) (1/10) with ha | ha
  · exact Or.inl fun _ ht => h.off ha (dz' ht)
  obtain ⟨_,_,hl,hb'⟩ := h.band.ready v x i (h.side ha mem_disc_self)
  have av := (bounded_velocity h.quality h.pitch v x i (h.bright ha mem_disc_self)).2
  obtain ⟨d,hd⟩ := exists_exact hl.ne_zero
  have dle : d ≤ r.b := by zprice [hl,hd]
  refine Or.inr ⟨(gate_uniform h.quality i).hol _ az dz',
    fun _ _ => gate_price h.quality _ _ _, hb' az dz',
    arc_dot ap (av az dz''), d, ?_, ?_⟩
  · intro t ht
    have hfee (y) (hy : y ∈ disc r.b (v,x)) : Price (-r.b) (Function.uncurry b y) :=
      (h.band.ready _ _ _ (h.side ha hy)).2.1
    have high := hb'.high_sub_disc hfee (dz' ht) mem_disc_self (mem_disc.mp (dz ht))
    simp only [Function.uncurry_apply_pair] at high
    change ExactPrice d (Function.uncurry b (z t))
    zprice [hb,hd,dle,high]
  · exact tame_of_shift fun _ ht => (h.speed_shift ha hp (dp _ ht) (dz ht)).mono (by linarith)

variable [ElemTheory]

lemma joint (i : Ix) (w : ℝ) {v x} {p : K4}
    (hw : 1000*r.pitch ≤ w ∨ (Low r.b p ∧ 1000*r.b ≤ w))
    {z : K → (ρ → K) × K4 × K4} (az : Arc z)
    (dz : MapsTo z delta (disc w (v,x,p))) :
    Arc (fun t => (make τ (g (z t).1) (s (z t).1) (b (z t).1)).χ i (z t).2) ∧
    Arc (fun t => (make τ (g (z t).1) (s (z t).1) (b (z t).1)).I i (z t).2) := by
  let y := fun t => ((z t).1, (z t).2.1)
  let P := fun t => (z t).2.2
  have ay : Arc y := az.fst.pair az.snd.fst
  have ap : Arc P := az.snd.snd
  have hb := b_nonneg h.valid
  have hg := h.valid.lt_pitch
  have hw' : 10*r.b ≤ w := by rcases hw with h | ⟨_,h⟩ <;> linarith
  have dy : MapsTo y delta (disc (10*r.b) (v,x)) := by
    intro t ht
    have dz' := mem_disc.mp (disc_anti hw' (dz ht))
    exact mem_disc.mpr (high_prod_iff.mpr ⟨dz'.fst,dz'.snd.fst⟩)
  have dp (t) (ht : t ∈ delta) : High w (P t - p) := (mem_disc.mp (dz ht)).snd.snd

  obtain ⟨e,he,hpe,hS⟩ : ∃ e, e+3*r.b ≤ w ∧ Price e p ∧ Saturated e τ P := by
    by_cases hp : Price r.pitch p
    · have hi : r.pitch+3*r.b ≤ w := by zprice [hp, hw, hb, hg]
      exact ⟨_, hi, hp, saturated_knee h.pitch ap (fun t ht => by zprice [hp,hi,hb,dp t ht])⟩
    · obtain ⟨e,he⟩ := exists_exact (by zprice [hp] : p ≠ 0)
      have hi : e+3*r.b ≤ w := by zprice [he,hp,hw,hb,hg]
      have ht : High e τ := by zprice [he,hp,h.pitch]
      exact ⟨_, hi, he.price, saturated_energy ht ap (fun t ht => by zprice [he,hi,hb,dp t ht])⟩

  exact arc_recipe (x := fun t => (z t).2.1) hS
    (h.watch ay ap hpe (fun _ ht => (dp _ ht).mono he) dy) i

end Guard

end

/-! ## Rendering and lifting -/

open Ultra
local notation "SR" => Real.smoothTransition

namespace Scalar
variable {a u Q : K} {A v W : Hy ℝ}

lemma reads (ha : Reads a A) (hu : Reads u v) (hq : Reads Q W)
    (hne : 1/16 ≤ a → Q ≠ 0) :
    Reads (tap S a u Q) (tap SR A v W) ∧
    Reads (invTap S a u Q) (invTap SR A v W) := by
  rcases lt_or_ge a (1/16) with ho | ho
  · -- gate off; even raw, both transitions irrelevant
    have hx : Reads (8*a-1) (8*A-1) := by zread [ha]
    have hm : Ev (mask SR A = 0) := (hx.ev_lt Reads.zero (by linarith)).mono
      (fun h => Real.smoothTransition.zero_of_nonpos h.le)
    obtain ⟨hc,hr⟩ := off (u := u) (Q := Q) (by linarith : a ≤ 1/8)
    rw [hc, hr]
    exact ⟨Reads.one.congr (hm.mono fun h => by simp [tap,h]),
      Reads.zero.congr (hm.mono fun h => by simp [invTap,h])⟩
  · have hno := hne ho
    constructor
    · unfold tap mask
      zread [ha,hu,hq]
      exact hno
    · rcases eq_or_ne u 0 with rfl | h
      · -- raw speed may be tiny rather than zero
        have hx : Reads (16 * (0:K)^2 / Q - 1) (16 * v^2 / W - 1) := by
          zread [hu,hq]
          exact hno
        rw [show invTap S a 0 Q = 0 by simp [invTap]]
        exact Reads.zero.congr ((hx.ev_lt Reads.zero (by simp)).mono fun h => by
          simp [invTap, Real.smoothTransition.zero_of_nonpos h.le])
      · unfold invTap mask
        zread [ha,hu,hq] <;> assumption

end Scalar

namespace Guard
variable (h : Guard r τ g s b)
include h
local notation "R4" => (Fin 4 → ℝ)

lemma stamp_reads {P : Hy ℝ} {A : Hy (Ix → R4 → ℝ)}
    {W : Hy (Ix → R4 → R4)} {B : Hy (R4 → ℝ)}
    {v : ρ → K} {x p : K4} {X Y : Hy R4}
    (ht : Reads τ P) (hp : Reads p Y)
    (ha : ∀ i, Reads (Gate (s v) i x) (A i X))
    (hw : ∀ i, Reads (V τ (g v) (s v) i x) (W i X))
    (hb : Reads (b v x) (B X)) (i : Ix) :
    Reads ((make τ (g v) (s v) (b v)).χ i (x,p)) ((stamp SR P A W B).χ i (X,Y)) ∧
    Reads ((make τ (g v) (s v) (b v)).I i (x,p)) ((stamp SR P A W B).I i (X,Y)) := by
  have hq : Reads (scale τ (b v x) p) (B X ^ 2 * sat SR P (Y ⬝ᵥ Y)) := by
    unfold scale normSat energy Recipe.sat
    zread (keeping) [ht,hp,hb]
    exact pow_ne_zero _ h.pos.ne'
  have hu (j) : Reads (speed τ (g v) (s v) j x p) (Y ⬝ᵥ W j X) := by
    unfold speed
    zread [hp,hw j]
  have hc (j) := Scalar.reads (ha j) (hu j) hq
    (fun hbright => (scale_pos h.pos.ne' (h.band.ready _ _ _ hbright).1.ne' p).ne')
  constructor
  · cases i
    · exact (hc none).1
    · exact (hc _).1.mul (hc _).1
  · cases i
    · exact ht.mul (hc none).2
    · exact Reads.one.mul (hc _).2

lemma pos_hol (e : Bool) (v a) : Hol ((s v).wing e).chart.pos (disc r.b a) := by
  intro z az hz
  exact ((h.quality.wing e).chart.pos.hol (v,a)) ((Arc.const v).pair az)
    (fun _ ht => mem_disc.mpr (high_prod_iff.mpr
      ⟨by simp, mem_disc.mp (hz ht)⟩))

variable [TransferTheory] [FilterTheory]

section
variable {v : ρ → K} {P : Hy ℝ} {G : Hy (R4 → Matrix (Fin 4) (Fin 4) ℝ)}
  {T : Hy (Stave ℝ)} {B : Hy (R4 → ℝ)}

lemma velocity_reads (ht : Reads τ P) (hg : Models (g v) G) (hs : (s v).Renders T)
    {x : K4} {X : Hy R4} (hx : Reads x X) (i : Ix) :
    Reads (V τ (g v) (s v) i x) (velocity (Render.difZ P) P G T i X) := by
  cases i with
  | none =>
    exact ((hg.reads_univ hx).inv_mat ((h.quality.legal v).nominal.det_neg x).ne).mulVec
      (ht.smul (hs.sail.freq.reads_univ hx))
  | some e =>
    have hc := (hs.wing e).chart
    have hp := h.valid.lt_pitch
    have hb := b_nonneg h.valid
    rw [V, velocity]
    simp only [velocity]
    exact .neg (.sum fun j _ => ((hc.share j).reads_univ hx).smul
      ((hc.pos.restrict _).render_difZ (h.pos_hol _ _ _) ht h.pitch
        (by linarith) (by linarith) ((hc.back j).reads_univ hx)
        (Reads.zero.pair Reads.one)))

lemma renders (ht : Reads τ P) (hg : Models (g v) G) (hs : (s v).Renders T)
    (hb : Models (b v) B) :
    (make τ (g v) (s v) (b v)).Renders (render P G T B) := by
  have ha (i) : Models (Gate (s v) i) (Gate T i) := by
    cases i
    · exact hs.sail.flag
    · exact (hs.wing _).chart.pad
  have hc (z : K4 × K4) (Z : Hy (R4 × R4)) (hz : Reads z Z) :=
    h.stamp_reads (A := Gate T) (W := velocity (Render.difZ P) P G T)
      ht hz.snd (fun i => (ha i).reads_univ hz.fst)
      (h.velocity_reads ht hg hs hz.fst) (hb.reads_univ hz.fst)
  exact
    { χH := fun z _ Z hz => (hc z Z hz (some false)).1
      χT := fun z _ Z hz => (hc z Z hz none).1
      ih := fun e z _ Z hz => (hc z Z hz (some e)).2
      it := fun z _ Z hz => (hc z Z hz none).2 }

end

/-- Joint liftability of the velocities. -/
lemma lifts_velocity (i : Ix) :
    Lifts (fun z : (ρ → K) × K4 => V τ (g z.1) (s z.1) i z.2) := by
  cases i with
  | none =>
    exact h.quality.nominal_inv.lifts.mulVec ((LiftsOn.const _).smul h.quality.freq.lifts)
  | some e =>
    simp only [V, velocity]
    have hc := (h.quality.wing e).chart
    refine .neg (.sum fun j _ => (hc.share j).lifts.smul ?_)
    exact LiftsOn.difZ_family ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hc.pos.lifts)
      (fun _ _ => h.pos_hol e _ _) (hc.back j).lifts (.const _)

lemma lifts (i : Ix) :
    Lifts (fun z : (ρ → K) × K4 × K4 =>
      (make τ (g z.1) (s z.1) (b z.1)).χ i z.2) ∧
    Lifts (fun z : (ρ → K) × K4 × K4 =>
      (make τ (g z.1) (s z.1) (b z.1)).I i z.2) := by
  have ha (j) := (gate_uniform h.quality j).lifts
  have hw (j) := h.lifts_velocity j
  obtain ⟨B,hb⟩ := h.band.lifts
  let A : Hy ((ρ → ℝ) → Ix → R4 → ℝ) := fun v j x => (ha j).model (v,x)
  let W : Hy ((ρ → ℝ) → Ix → R4 → R4) := fun v j x => (hw j).model (v,x)
  let F : Hy ((ρ → ℝ) → Glass ℝ) := fun v =>
    stamp SR (rep τ) (A v) (W v) (fun x => B (v,x))
  have hc (z : (ρ → K) × K4 × K4) (Z : Hy ((ρ → ℝ) × R4 × R4))
      (hz : Reads z Z) :=
    let hx := hz.fst.pair hz.snd.fst
    h.stamp_reads (A := A Z.1) (W := W Z.1) (B := fun x => B (Z.1,x)) (X := Z.2.1)
      (.rep _) hz.snd.snd (fun j => (ha j).models.reads_univ hx)
      (fun j => (hw j).models.reads_univ hx) (hb.reads_univ hx) i
  exact ⟨⟨fun z => (F z.1).χ i z.2, fun z _ Z hz => (hc z Z hz).1⟩,
    ⟨fun z => (F z.1).I i z.2, fun z _ Z hz => (hc z Z hz).2⟩⟩

lemma deserves [ArcTheory] [Finite ρ] [ElemTheory] :
    Deserves r τ g s (fun v => make τ (g v) (s v) (b v)) where
  test := h.test
  χ i :=
    { uniform :=
        { lifts := (h.lifts i).1
          hol := fun _ _ az hz => (h.joint i _ (.inl le_rfl) az hz).1 }
      hol := fun _ _ _ hp _ az hz => (h.joint i _ (.inr ⟨hp,le_rfl⟩) az hz).1 }
  I i :=
    { uniform :=
        { lifts := (h.lifts i).2
          hol := fun _ _ az hz => (h.joint i _ (.inl le_rfl) az hz).2 }
      hol := fun _ _ _ hp _ az hz => (h.joint i _ (.inr ⟨hp,le_rfl⟩) az hz).2 }

end Guard

end

public theorem theory [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] :
    Theory where
  V_hol := bounded_velocity
  deserves := fun h => h.deserves
  angle := Guard.angle
  make_off := by
    intros _ _ _ _ _ i _ _ h
    rw [cutoff, inverse]
    exact ⟨meet_one (fun j hj => (Scalar.off (h j hj)).1),
      mul_eq_zero_of_right _ (Scalar.off (h i .rfl)).2⟩
  renders := fun h => h.renders
  rotate := rotate
  probe := probe

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Glass.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass
