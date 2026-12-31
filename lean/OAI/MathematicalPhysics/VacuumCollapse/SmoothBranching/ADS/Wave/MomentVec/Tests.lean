module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMaintain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Sampling moments

Reflecting proof (ADS, angular synthesis). Estimates for the trigonometric
and cotangent tests and the resulting map on densities.
In particular, the cotangent weight can be very large near the primary site,
but costs nothing in average estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MomentVec.Tests

set_option autoImplicit false

public section
noncomputable section
open scoped KArith

section
open ZoomCalc

/-! ## Frequencies -/

section
variable [Zoom]

theorem cap_int : IntK cap := .floor _

theorem cap_ge : 1 ≤ cap :=
  IntK.one.le_floor_iff.mpr (by
    simpa only [mon_zero] using (mon_strictAnti (show -3 < 0 by norm_num)).le)

theorem cap_pos : 0 < cap := zero_lt_one.trans_le cap_ge

theorem cap_price : ExactPrice (-3) cap := by
  refine ⟨(Price.mon _).of_le cap_pos.le (K.floor_le _), ?_⟩
  have h : Low (-3) (cap + 1) := by
    apply (ExactPrice.mon _).low.of_abs_le
    rw [abs_of_pos (mon_pos _)]
    exact (K.lt_floor_add_one _).le.trans (le_abs_self _)
  simpa only [add_sub_cancel_right] using h.sub (Price.one.high (by norm_num))

variable {k : K}

theorem price (hk : Allowed k) : Price (-3) k :=
  (cap_price.price.add (Price.one.mono (by norm_num))).of_abs_le
    ((abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_right zero_le_one)).trans hk.2.1,
      hk.2.2⟩).trans (le_abs_self _))

theorem allowed (hk : IntK k) (hc : |k| ≤ cap) : Allowed k :=
  ⟨hk,(abs_le.mp hc).1,(abs_le.mp hc).2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem allowed_zero : Allowed 0 := allowed .zero (by rw [abs_zero]; exact cap_pos.le)

theorem allowed_sine : Allowed (-1) := allowed IntK.one.neg (by simpa using cap_ge)

theorem allowed_cot : Allowed (cap + 1) :=
  ⟨cap_int.add .one, le_trans (neg_le_self cap_pos.le)
    (le_add_of_nonneg_right zero_le_one), le_rfl⟩

theorem c_ne (hc : k ≤ cap) : k ≠ cap + 1 :=
  (hc.trans_lt (lt_add_one cap)).ne

theorem weight_cot (x : K) : weight (cap + 1) x = K.cos (-x) / K.sin (-x) := by
  rw [weight, ite_eq_right (not_not.mpr allowed_cot), ite_eq_left rfl]

theorem weight_cos (hk : IntK k) (hs : 0 ≤ k) (hc : k ≤ cap) (x : K) :
    weight k x = K.cos (2*k*x) := by
  have ha := allowed hk ((abs_of_nonneg hs).symm ▸ hc)
  rw [weight, ite_eq_right (not_not.mpr ha), ite_eq_right (c_ne hc), ite_eq_right (not_lt.mpr hs)]

theorem weight_sin (hk : IntK k) (hs : 0 < k) (hc : k ≤ cap) (x : K) :
    weight (-k) x = K.sin (2*k*x) := by
  have ha : Allowed (-k) := allowed hk.neg (by rwa [abs_neg, abs_of_pos hs])
  rw [weight, ite_eq_right (not_not.mpr ha), ite_eq_right (c_ne ((neg_le_self hs.le).trans hc)),
    ite_eq_left (neg_lt_zero.mpr hs), neg_neg]

theorem price_weight_trig (hne : k ≠ cap + 1) (x : K) :
    Price 0 (weight k x) := by
  rw [weight, ite_eq_right hne]
  split
  · exact Price.zero
  split
  · exact Price.sin _
  · exact Price.cos _

theorem price_diff_trig (hne : k ≠ cap + 1) {x y : K} {u : ℝ}
    (h : Price u (x - y)) :
    Price (u - 3) (weight k x - weight k y) := by
  simp only [weight, ite_eq_right hne]
  by_cases hk : Allowed k
  · simp only [ite_eq_right (not_not.mpr hk)]
    have p {n : K} (hn : Price (-3) n) : Price (u - 3) (2*n*x - 2*n*y) := by
      rw [← mul_sub]
      exact (((Price.ofNat 2).mul hn).mul h).mono (by karith)
    split
    · exact (p (price hk).neg).sin_sub
    · exact (p (price hk)).cos_sub
  · simp only [ite_eq_left hk, sub_self]
    exact Price.zero

theorem arc_weight_trig [ElemTheory] (hne : k ≠ cap + 1)
    {x : K → K} (ha : Arc x)
    (hp : ∀ t ∈ delta, Price 3 (x t - x 0)) :
    Arc (fun t => weight k (x t)) := by
  have p {n : K} (hn : Price (-3) n) (t) (ht : t ∈ delta) :
      Price 0 (2*n*x t - 2*n*x 0) := by
    rw [← mul_sub]
    exact (((Price.ofNat 2).mul hn).mul (hp t ht)).mono (by norm_num)
  simp only [weight, ite_eq_right hne]
  by_cases hk : Allowed k
  · simp only [ite_eq_right (not_not.mpr hk)]
    split
    · exact Arc.sin (.mul (.const _) ha) (p (price hk).neg)
    · exact Arc.cos (.mul (.const _) ha) (p (price hk))
  · simp only [ite_eq_left hk]
    exact Arc.const _

variable {X R : Type} [Reps X R] {U : Set X} {n x : X → K}

theorem liftsOn_allowed (hn : LiftsOn n U)
    (hi : ∀ z ∈ U, IntK (n z)) : LiftsOn (fun z => Allowed (n z)) U :=
  ((LiftsOn.const True).congr (fun z hz => (eq_true (hi z hz)).symm)).and
    ((LiftsOn.int_le (.const _) hn (fun _ _ => cap_int.neg) hi).and
      (hn.int_le (.const _) hi fun _ _ => allowed_cot.1))

theorem liftsOn_weight_joint (hn : LiftsOn n U) (hi : ∀ z ∈ U, IntK (n z))
    (hx : LiftsOn x U)
    (hc : LiftsOn (fun z => K.cos (-x z) / K.sin (-x z)) U) :
    LiftsOn (fun z => weight (n z) (x z)) U := by
  classical
  refine (liftsOn_allowed hn hi).not.if_then_else (.const 0) ?_
  refine (hn.int_eq (.const _) hi fun _ _ => allowed_cot.1).if_then_else hc ?_
  refine (hn.int_lt (.const 0) hi fun _ _ => .zero).if_then_else ?_ ?_
  · exact ((LiftsOn.mul (.const _) hn.neg).mul hx).sin
  · exact ((LiftsOn.mul (.const _) hn).mul hx).cos

theorem liftsOn_weight (k : K) (hx : LiftsOn x U)
    (hc : LiftsOn (fun z => K.cos (-x z) / K.sin (-x z)) U) :
    LiftsOn (fun z => weight k (x z)) U := by
  by_cases hk : Allowed k
  · exact liftsOn_weight_joint (.const k) (fun _ _ => hk.1) hx hc
  · simp only [weight, ite_eq_left hk]
    exact .const _

end

/-! ## Estimates on a dial -/

variable [Request] [Design] [Block] [Loom]

section
variable {q q' : Site → K} {i j : Site} {u : ℝ}

theorem low_sin (h : Dial q) (hi : i ≠ 0) :
    Low Jj (K.sin (-q i)) := by
  simpa only [h.zero, zero_sub] using h.apart hi.symm

theorem sin_price (h : Dial q) (hu : ExactPrice u (i.steps j)) :
    ExactPrice (Jj + u) (K.sin (q i - q j)) := by
  have hw : ExactPrice (Jj + u) (i.steps j / Loom.N) := by
    rw [add_comm, ← sub_neg_eq_add]
    exact hu.div Loom.N_price
  have hn := div_nonneg (i.steps_nonneg j) Loom.N_pos.le
  have ht : ExactPrice 0 (20 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 20) (by norm_num)
  constructor
  · rw [← zero_add (Jj + u)]
    exact (ht.mul hw).price.of_abs_le ((h.sin i j).2.trans (le_abs_self _))
  · rw [← sub_zero (Jj + u)]
    refine (hw.div ht).low.of_abs_le ?_
    rw [abs_of_nonneg (div_nonneg hn (by norm_num : (0:K) ≤ 20))]
    exact (h.sin i j).1

theorem lifts_cot (h : Dial q) :
    Lifts (fun i => K.cos (-q i) / K.sin (-q i)) := by
  refine (LiftsOn.site_eq .id (.const 0)).split ?_ ?_
  · refine (LiftsOn.const 0).congr ?_
    rintro i ⟨-, rfl : i = 0⟩
    simp [h.zero]
  · exact (h.lifts.neg.cos.restrict _).div (h.lifts.neg.sin.restrict _)
      (fun _ hi => (low_sin h hi.2).ne_zero)

theorem lifts_weight (h : Dial q) (k : K) :
    Lifts (fun i => weight k (q i)) :=
  liftsOn_weight _ h.lifts (lifts_cot h)

theorem lifts_weight_joint (h : Dial q) :
    LiftsOn (fun z : K × Site => weight z.1 (q z.2)) {z | IntK z.1} :=
  liftsOn_weight_joint (.fst .id) (fun _ hz => hz)
    (.post (.snd .id) h.lifts) (.post (.snd .id) (lifts_cot h))

theorem price_weight (h : Dial q) (k : K) (i : Site) : Price (-Jj) (weight k (q i)) := by
  rcases eq_or_ne k (cap+1) with rfl | hk
  · rw [weight_cot]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [h.zero, neg_zero, K.sin_zero, div_zero]
      exact Price.zero
    rw [← zero_sub]
    exact (Price.cos _).div (low_sin h hi)
  · exact (price_weight_trig hk _).mono (by price [])

private theorem steps_exact (h : i ≠ j) : ∃ p, ExactPrice p (i.steps j) :=
  exists_exact (zero_lt_one.trans_le (Site.one_le_steps h)).ne'

theorem price_weight_steps (h : Dial q) (k : K) (i : Site) :
    Price (-Jj) ((0 : Site).steps i * weight k (q i)) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Site.steps_self, zero_mul]
    exact Price.zero
  obtain ⟨p,hp⟩ := steps_exact hi.symm
  have hs := sin_price h hp
  rw [h.zero, zero_sub] at hs
  have hv : 0 ≤ Jj + p := (Price.sin _).le hs.low
  rw [show -Jj = p + (0 - (Jj + p)) by ring]
  refine hp.price.mul ?_
  rcases eq_or_ne k (cap+1) with rfl | hk
  · rw [weight_cot]
    exact (Price.cos _).div hs.low
  · exact (price_weight_trig hk _).mono (sub_le_self _ hv)

theorem price_weight_sub (h : Dial q) (h' : Dial q') (k : K)
    (hd : Price u (q i - q' i)) :
    Price (u - 2*Jj) (weight k (q i) - weight k (q' i)) := by
  rcases eq_or_ne k (cap+1) with rfl | hk
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [h.zero, h'.zero, sub_self]; exact Price.zero
    have s := low_sin h hi
    have s' := low_sin h' hi
    rw [weight_cot, weight_cot, div_sub_div _ _ s.ne_zero s'.ne_zero]
    have e : ∀ a b : K, K.cos a * K.sin b - K.sin a * K.cos b = K.sin (b-a) := by
      intro a b; rw [K.sin_sub]; ring
    rw [e, neg_sub_neg, two_mul]
    exact hd.sin_of.div (s.mul s')
  · exact (price_diff_trig hk hd).mono (by price [])

end

theorem arc_weight [ElemTheory] [ArcTheory] {q : K → Site → K}
    (h : ∀ t ∈ delta, Dial (q t))
    (ha : Arc q) (hp : ∀ t ∈ delta, Price 3 (q t - q 0))
    (k : K) (i : Site) : Arc (fun t => weight k (q t i)) := by
  rcases eq_or_ne k (cap+1) with rfl | hk
  · simp only [weight_cot]
    rcases eq_or_ne i 0 with rfl | hi
    · refine (Arc.const 0).congr ?_
      intro t ht
      simp only [(h t ht).zero, neg_zero, K.sin_zero, div_zero]
    have hv (t) (ht : t ∈ delta) : Price 0 (-q t i - -q 0 i) :=
      ((h t ht).price i).neg.sub ((h 0 zero_mem_delta).price i).neg
    obtain ⟨p,hp⟩ := steps_exact hi.symm
    have hs (t) (ht : t ∈ delta) : ExactPrice (Jj + p) (K.sin (-q t i)) := by
      simpa only [(h t ht).zero, zero_sub] using sin_price (h t ht) hp
    exact ((ha i).neg.cos hv).div ((ha i).neg.sin hv)
      (fun t ht => (hs t ht).price) (hs 0 zero_mem_delta).low
  · exact arc_weight_trig hk (ha i) (fun t ht => hp t ht i)

end

open ZoomCalc Set

/-! ## Angular samples -/

section
variable [Zoom] [KAreaRender] [GenericTheory]

omit [GenericTheory] in
theorem center_even {r : ℝ} {f : KS2 → K} (hf : EvenZ r f) :
    EvenZ0 r (fun x => f x - integralZ kProb2 f) := by
  refine ⟨hf.sub (.const _), ?_⟩
  rw [integralZ_sub, integralZ_const, kProb_mass, one_smul, sub_self]

theorem price_center {p : ℝ} {f : KS2 → K} (h : Lifts f) (hp : Price p f) (x : KS2) :
    Price p (f x - integralZ kProb2 f) := by
  refine (hp x).sub ?_
  have hc : Price 0 kProb2.mass := (kProb_mass 2).symm ▸ Price.one
  simpa only [zero_add] using price_integralZ_finite hc h (fun x _ => hp x)

variable {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
  [IntegrationTheory] {f : A → KS2 → K} {r : ℝ}

omit [KAreaRender] in
theorem int_even (hf : ∀ a ∈ μ.set, EvenZ r (f a))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ)) :
    EvenZ r (fun x => ∫ᶻ a, f a x ∂μ) :=
  ⟨fun x => integralZ_congr (fun _ ha => (hf _ ha).even x),
    regularZ_integralZ_finite
      (hl.comp (.pair (.snd .id) (.fst .id)) (fun _ hx => ⟨hx.2, trivial⟩))
      (fun x hx _ ha => (hf _ ha).reg.hol x hx)⟩

theorem int_even0 (hf : ∀ a ∈ μ.set, EvenZ0 r (f a))
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ)) :
    EvenZ0 r (fun x => ∫ᶻ a, f a x ∂μ) := by
  refine ⟨int_even (fun _ ha => (hf _ ha).toEvenZ) hl, ?_⟩
  rw [← integralZ_swap_finite (ν := kProb2) hl, ← integralZ_zero μ]
  exact integralZ_congr (fun _ ha => (hf _ ha).mean_zero)

end

variable [Request] [Design] [Block] [Loom] {r p : ℝ}

@[expose]
def ray (ρ : Site → KS2 → K) (i : Site) (x : KS2) : K :=
  ρ i x - integralZ kProb2 (ρ i)

theorem from_sample (q : Site → K) (ρ : Site → KS2 → K) (k : K) :
    (fun x => ∫ᶻ i, weight k (q i) * ray ρ i x ∂siteZ) = Loom.N • sample q ρ k :=
  funext fun _ => (mul_div_cancel₀ _ Loom.N_pos.ne').symm

variable [KAreaRender] [GenericTheory]

section
variable {ρ : Site → KS2 → K} (h : Rays r p ρ)
include h

theorem ray_lifts : Lifts (Function.uncurry (ray ρ)) := by
  have a : Lifts (fun i => integralZ kProb2 (ρ i)) :=
    .integralZ_finite (h.lifts.restrict _)
  exact h.lifts.sub (a.comp (.fst .id) fun _ _ => trivial)

theorem ray_price (i : Site) (x : KS2) : Price p (ray ρ i x) :=
  price_center (h.evenZ i).lifts (h.price i) x

omit [GenericTheory] in
theorem ray_even (i : Site) : EvenZ0 r (ray ρ i) :=
  center_even (h.evenZ i)

theorem ray_col (x : KS2) : Lifts (fun i => ray ρ i x) :=
  (ray_lifts h).comp (.pair .id (.const x)) fun _ _ => trivial

variable [SiteTheory] {q : Site → K}

theorem sample_ok [IntegrationTheory] (hq : Dial q) : OK r (sample q ρ) where
  supp k hk := by
    funext x
    simp only [sample, weight, ite_eq_left hk, zero_mul, integralZ_zero, zero_div, Pi.zero_apply]
  evenZ k := by
    rw [← inv_smul_smul₀ Loom.N_pos.ne' (sample q ρ k), ← from_sample]
    refine EvenZ0.smul (int_even0 ?_ ?_) _
    · exact fun i _ => (ray_even h i).smul _
    · exact ((lifts_weight hq k).comp (.fst .id) (fun _ _ => trivial)).mul
        ((ray_lifts h).restrict _)
  lifts := by
    change LiftsOn (fun z : K × KS2 => (∫ᶻ i, weight z.1 (q i) * ray ρ i z.2 ∂siteZ) / Loom.N) _
    refine LiftsOn.div (.integralZ_finite ?_) (.const _) (fun _ _ => Loom.N_pos.ne')
    exact ((lifts_weight_joint hq).comp (.pair (.fst (.fst .id)) (.snd .id))
      (fun _ hx => hx.1)).mul
      ((ray_lifts h).comp (.pair (.snd .id) (.snd (.fst .id))) fun _ _ => trivial)

theorem sample_price (hq : Dial q) : Price p (sample q ρ) := by
  intro k x
  have h0 : Price (-Jj + p) (∫ᶻ i, weight k (q i) * ray ρ i x ∂siteZ) := by
    refine price_siteZ_steps 0 ((lifts_weight hq k).mul (ray_col h x))
      ((price_weight hq k 0).mul (ray_price h 0 x)) ?_
    intro i _
    rw [smul_eq_mul, ← mul_assoc]
    exact (price_weight_steps hq k i).mul (ray_price h i x)
  exact (h0.div Loom.N_price.low).mono (by karith)

theorem sample_lip (hq : Dial q) {q' u} (g : Dial q') (d : Price u (q - q')) :
    Price (p + u - 3 * Jj) (sample q ρ - sample q' ρ) := by
  intro k x
  simp only [Pi.sub_apply, sample]
  rw [← sub_div, ← integralZ_sub]
  simp only [← sub_mul]
  exact ((price_siteZ (((lifts_weight hq k).sub (lifts_weight g k)).mul (ray_col h x))
    (fun i => (price_weight_sub hq g k (d i)).mul (ray_price h i x))).div Loom.N_price.low).mono
    (by price [])

end

theorem sample_arc [SiteTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    {ρ : K → Site → KS2 → K} {q : K → Site → K}
    (h : ∀ t ∈ delta, Rays r p (ρ t)) (hq : ∀ t ∈ delta, Dial (q t))
    (a : Arc ρ) (b : Arc q) (d : ∀ t ∈ delta, Price 4 (q t - q 0)) :
    Arc (fun t => sample (q t) (ρ t)) := by
  intro k x
  simp only [sample, div_eq_mul_inv]
  refine (arc_integralZ_finite (fun i _ => ?_)
    (fun _ ht => (lifts_weight (hq _ ht) k).mul (ray_col (h _ ht) x))).mul (.const _)
  exact (arc_weight hq b (fun t ht => (d t ht).mono (by norm_num)) k i).mul
    ((a i x).sub (arc_integralZ_finite (fun y _ => a i y) (fun _ ht => ((h _ ht).evenZ i).lifts)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MomentVec.Tests
