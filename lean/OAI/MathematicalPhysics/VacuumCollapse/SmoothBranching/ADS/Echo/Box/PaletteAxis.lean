module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# Axial motion

Near the axis we may encounter two conventions for comoving tests
(ADS qpackwall). For time map `f`, the turn acts on both characteristic
coordinates, whereas a simpler motion applies `f` to just the time
coordinate. We compare these tests on discs at small spatial radius, where
the two motions are especially close. No palette constraints are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Rays

section

variable [Zoom]

/-- Pure time motion; cf. `turnT`. -/
def center (f : K → K) (x : KV 4) : KV 4 :=
  ktx (f (x 0)) (ksp x)

theorem ksp_center (f : K → K) (x) : ksp (center f x) = ksp x := ksp_ktx _ _

theorem center_zero (f : K → K) (x) : center f x 0 = f (x 0) := rfl

theorem tube_of_high {x : KV 4} (hx : High 0 (ksp x)) : x ∈ kTube := by
  change ksp x ⬝ᵥ ksp x ≤ 1
  rw [← krad_sq, sq_le_one_iff_abs_le_one]
  simpa only [abs_one] using
    ((high_krad_iff.mpr hx).abs_lt ExactPrice.one.low).le

theorem stereo_space (y : KESU) :
    ksp (KESU.stereo y) = (1 + KESU.z y)⁻¹ • KS3.xyz y.2 := by
  change space (vecT y.1 _) = _
  rw [space_vecT]
  change (1 + 1 * KESU.z y)⁻¹ • KS3.xyz y.2 = _
  rw [one_mul]

theorem stereo_unit {y : KESU} (hy : y ∈ KESU.half) :
    ExactPrice 0 (1 + KESU.z y) := by
  refine ⟨Price.one.add (KS3.price_z _), ExactPrice.one.low.of_abs_le ?_⟩
  rw [abs_one]
  exact (le_add_of_nonneg_right hy).trans (le_abs_self _)

theorem stereo_price {y : KESU} {r : ℝ} (hy : y ∈ KESU.half) :
    Price r (ksp (KESU.stereo y)) ↔ Price r (Rays.s y) := by
  rw [stereo_space, (stereo_unit hy).inv_smul_price_iff, add_zero, s_eq,
    price_krad_iff]

end

variable [Request] [Design] [Block] [StepTheory]

/-- At spatial radius of price `r`, the turn agrees with pure time motion
to price `r + 20`. -/
theorem Step.price_turnT_center {f : K → K} (hf : Step f) {x : KV 4} {r : ℝ}
    (hx : x ∈ kTube) (hp : Price r (ksp x)) :
    Price (r+20) (turnT f x - center f x) := by
  let y := KESU.unstereo x
  let z := turn f y
  have hy : y ∈ KESU.half := by
    rw [kTube_iff, ← KESU.z_unstereo] at hx
    exact hx
  have hz : z ∈ KESU.half := (hf.z_turn_nonneg y).mpr hy
  have es : KESU.stereo y = x := KESU.stereo_unstereo x
  have hs : Price r (Rays.s y) := (stereo_price hy).mp (es.symm ▸ hp)
  have hn : n z = n y := hf.n_turn y
  have het : Price (r+20) (KS3.xyz z.2 - KS3.xyz y.2) := by
    rw [← s_smul_n, ← s_smul_n, hn, ← sub_smul]
    simpa only [add_zero] using (hf.price_s_turn hs).smul (price_n y)
  rw [← ktx_ksp (turnT f x - center f x), price_ktx, Pi.sub_apply, center_zero,
    ksp_sub, ksp_center]
  refine ⟨?_, ?_⟩
  · exact hf.price_time_turn hs
  · have ey : KS3.xyz y.2 = (1 + KESU.z y) • ksp x := by
      rw [← es, stereo_space, smul_inv_smul₀ (stereo_unit hy).ne_zero]
    have he : Price (r+20) (KS3.xyz z.2 - (1 + KESU.z z) • ksp x) := by
      apply het.sub_trans
      rw [ey, ← sub_smul, add_sub_add_left_eq_sub]
      have e := (hf.price_z_turn (x := y) (KS3.price_z _)).sub_symm.smul hp
      simpa only [zero_add, add_comm (20 : ℝ) r] using e
    change Price _ (ksp (KESU.stereo z) - _)
    rw [stereo_space]
    simpa only [smul_sub, inv_smul_smul₀ (stereo_unit hz).ne_zero, neg_zero, zero_add] using
      (stereo_unit hz).low.inv.smul he

theorem Step.price_turnT {f : K → K} (hf : Step f) {x : KV 4} {r : ℝ}
    (hx : x ∈ kTube) (hp : Price r (ksp x)) :
    Price r (ksp (turnT f x)) := by
  have e := (hf.price_turnT_center hx hp).ksp
  rw [ksp_sub, ksp_center] at e
  exact hp.also (e.mono (le_add_of_nonneg_right (by norm_num)))

theorem Step.price_turnT_iff {f : K → K} (hf : Step f) {x : KV 4} {r : ℝ}
    (hx : x ∈ kTube) :
    Price r (ksp (turnT f x)) ↔ Price r (ksp x) := by
  refine ⟨fun h => ?_, hf.price_turnT hx⟩
  have e := hf.inv.price_turnT (hf.turnT_maps hx) h
  rwa [hf.inv_turnT] at e

theorem Step.turnT_axis {f : K → K} (hf : Step f) {x : KV 4} (hx : ksp x = 0) :
    turnT f x = center f x := by
  have hxt := tube_of_high (x := x) (by rw [hx]; exact .zero)
  by_contra ne
  obtain ⟨r, hr⟩ := exists_exact (sub_ne_zero.mpr ne)
  have hp : Price r (ksp x) := by rw [hx]; exact .zero
  have le := (hf.price_turnT_center hxt hp).le hr.low
  exact not_le.mpr (lt_add_of_pos_right _ (by norm_num)) le

namespace Step

variable {f : K → K} (hf : Step f)
include hf

theorem maps_center_ball (q : ℝ) (x) :
    Set.MapsTo (center f) (kBall q x) (kBall q (center f x)) := by
  rintro y ⟨_, h, hp⟩
  refine ⟨_, h, ?_⟩
  change Price _ (ktx _ _ - ktx _ _)
  rw [← ktx_sub]
  change Price _ (y - x) at hp
  exact (hf.price_sub (hp.apply 0)).ktx hp.ksp

theorem center_inv (x) : center f (center (Function.invFun f) x) = x := by
  rw [center, center_zero, ksp_center, hf.apply_inv, ktx_ksp]

theorem inv_center (x) : center (Function.invFun f) (center f x) = x := by
  rw [center, center_zero, ksp_center, hf.inv_apply, ktx_ksp]

end Step

namespace Walk

variable {f : K → K → K} (hf : Walk f)
include hf

omit [StepTheory] in
theorem arc_center (x) : Arc (fun t => center (f t) x) :=
  (hf.arc (x 0)).ktx (.const _)

omit [StepTheory] hf in
private theorem time_ball {r : ℝ} {x y : KV 4} (h : y ∈ kBall r x) :
    y 0 ∈ kBall r (x 0) := by
  obtain ⟨_, hr, hp⟩ := h
  change Price _ (y - x) at hp
  exact ⟨_, hr, hp.apply 0⟩

variable {x : KV 4} {q : ℝ} {y : K → KV 4}

theorem push_center (hm : Set.MapsTo y delta (kBall (3 * Jj) x)) (ha : Arc y) :
    Arc (fun t => center (f t) (y t)) :=
  (hf.push (fun _ ht => time_ball (hm ht)) (ha.apply 0)).ktx ha.ksp

theorem pop_center (hm : ∀ t ∈ delta, y t ∈ kBall (3 * Jj) (center (f t) x)) (ha : Arc y) :
    Arc (fun t => center (Function.invFun (f t)) (y t)) :=
  (hf.pop (x := x 0) (fun t ht => time_ball (hm t ht)) (ha.apply 0)).ktx ha.ksp

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {m : K → KV 4 → A}

theorem arc_from_center (hq : 3 * Jj ≤ q)
    (hh : ∀ t ∈ delta, Hol (m t) (kBall q (center (f t) x)))
    (test : ∀ z ∈ kBall q x, Arc (fun t => m t (center (f t) z)))
    (hy : ∀ t ∈ delta, y t ∈ kBall q (center (f t) x)) (ha : Arc y) :
    Arc (fun t => m t (y t)) := by
  let z (t) := center (Function.invFun (f t)) (y t)
  have hz : Set.MapsTo z delta (kBall q x) := by
    intro t ht
    rw [← (hf.ok ht).inv_center x]
    exact (hf.ok ht).inv.maps_center_ball q _ (hy t ht)
  have az := hf.pop_center (fun t ht => kBall_anti hq (hy t ht)) ha
  have g : Arc (fun t => m t (center (f t) (z t))) :=
    arc_diag (fun t u => m t (center (f t) (z u)))
      (fun t ht => hh t ht
        ((hf.ok ht).walk.push_center (fun _ hu => kBall_anti hq (hz hu)) az)
        (fun _ hu => (hf.ok ht).maps_center_ball q x (hz hu)))
      (fun _ hu => test _ (hz hu))
  exact g.congr fun _ ht => congrArg _ ((hf.ok ht).center_inv _)

theorem arc_from_turnT (hx : x ∈ kTube) (hq : 3 * Jj ≤ q)
    (hh : ∀ t ∈ delta, Hol (m t) (kBall q (turnT (f t) x)))
    (test : ∀ z ∈ kBall q x, Arc (fun t => m t (turnT (f t) z)))
    (hy : ∀ t ∈ delta, y t ∈ kBall q (turnT (f t) x)) (ha : Arc y) :
    Arc (fun t => m t (y t)) := by
  have hq₀ : 0 ≤ q := le_trans (by unfold Jj; positivity) hq
  let z (t) := turnT (Function.invFun (f t)) (y t)
  have hz : Set.MapsTo z delta (kBall q x) := by
    intro t ht
    rw [← (hf.ok ht).inv_turnT x]
    exact (hf.ok ht).inv.maps_turnT_ball hq₀ ((hf.ok ht).turnT_maps hx) (hy t ht)
  have az := hf.pop_turnT (subset_kThick hx) (fun t ht => kBall_anti hq (hy t ht)) ha
  have g : Arc (fun t => m t (turnT (f t) (z t))) :=
    arc_diag (fun t u => m t (turnT (f t) (z u)))
      (fun t ht => hh t ht
        ((hf.ok ht).walk.push_turnT (subset_kThick hx)
          (fun _ hu => kBall_anti hq (hz hu)) az)
        (fun _ hu => (hf.ok ht).maps_turnT_ball hq₀ hx (hz hu)))
      (fun _ hu => test _ (hz hu))
  exact g.congr fun _ ht => congrArg _ ((hf.ok ht).turnT_inv _)

/-- On a small disc, the two arc tests are equivalent.

We ask the spatial radius at `x` (of price `r`) to be small enough
that the difference of the motions there is strictly smaller than
the disc width (of price `q`). Each field is assumed regular on
its corresponding moved disc.
-/
theorem arc_center_iff (hx : x ∈ kTube) {r : ℝ} (hp : Price r (ksp x))
    (hq : 3 * Jj ≤ q) (hqr : q < r+20)
    (hh : ∀ t ∈ delta, Hol (m t) (kBall q (center (f t) x))) :
    (∀ z ∈ kBall q x, Arc (fun t => m t (center (f t) z))) ↔
      (∀ z ∈ kBall q x, Arc (fun t => m t (turnT (f t) z))) := by
  have hq₀ : 0 ≤ q := le_trans (by unfold Jj; positivity) hq
  have e (t) (ht : t ∈ delta) :
      kBall q (turnT (f t) x) = kBall q (center (f t) x) :=
    kBall_eq ⟨_, hqr, (hf.ok ht).price_turnT_center hx hp⟩
  constructor
  · intro test z hz
    exact hf.arc_from_center hq hh test
      (fun t ht => e t ht ▸ (hf.ok ht).maps_turnT_ball hq₀ hx hz)
      (hf.arc_turnT ⟨x, hx, kBall_anti hq₀ hz⟩)
  · intro test z hz
    exact hf.arc_from_turnT hx hq (fun t ht => (e t ht).symm ▸ hh t ht) test
      (fun t ht => (e t ht).symm ▸ (hf.ok ht).maps_center_ball q x hz)
      (hf.arc_center z)

/-- Localized comparison. The set only needs to be made up, off the
axis, of discs as in `arc_center_iff`. -/
theorem arc_center_on_iff {D : Set (KV 4)}
    (loc : ∀ x ∈ D, ∀ r, ExactPrice r (ksp x) →
      x ∈ kTube ∧ ∃ q, 3 * Jj ≤ q ∧ q < r+20 ∧ kBall q x ⊆ D ∧
        ∀ t ∈ delta, Hol (m t) (kBall q (center (f t) x))) :
    (∀ x ∈ D, Arc (fun t => m t (center (f t) x))) ↔
      ∀ x ∈ D, Arc (fun t => m t (turnT (f t) x)) := by
  constructor
  · intro g x hx
    by_cases h : ksp x = 0
    · exact (g x hx).congr (fun _ ht => congrArg _ ((hf.ok ht).turnT_axis h).symm)
    obtain ⟨r, hr⟩ := exists_exact h
    obtain ⟨xt, _, hq, hrq, sub, hh⟩ := loc x hx r hr
    exact (hf.arc_center_iff xt hr.price hq hrq hh).mp
      (fun y hy => g y (sub hy)) x mem_kBall
  · intro g x hx
    by_cases h : ksp x = 0
    · exact (g x hx).congr (fun _ ht => congrArg _ ((hf.ok ht).turnT_axis h))
    obtain ⟨r, hr⟩ := exists_exact h
    obtain ⟨xt, _, hq, hrq, sub, hh⟩ := loc x hx r hr
    exact (hf.arc_center_iff xt hr.price hq hrq hh).mpr
      (fun y hy => g y (sub hy)) x mem_kBall

/-- Comparison throughout the spatial cap. Here 17 is just a convenient
angular cost strictly below 20. -/
theorem arc_center_cap_iff
    (hh : ∀ t ∈ delta, ∀ x r, 3 * Jj ≤ r → ExactPrice r (ksp x) →
      Hol (m t) (kBall (r+17) (center (f t) x))) :
    (∀ x, Price (3 * Jj) (ksp x) → Arc (fun t => m t (center (f t) x))) ↔
      ∀ x, Price (3 * Jj) (ksp x) → Arc (fun t => m t (turnT (f t) x)) := by
  apply hf.arc_center_on_iff (D := {x | Price (3 * Jj) (ksp x)})
  intro x hx r hr
  change Price _ (ksp x) at hx
  have h := hx.le hr.low
  have hq : 3 * Jj ≤ r + 17 := h.trans (le_add_of_nonneg_right (by norm_num))
  have hj : 0 < Jj := Nat.cast_pos.mpr (c_pos (by decide))
  refine ⟨tube_of_high (hx.high (mul_pos (by norm_num) hj)),
    _, hq, add_lt_add_right (by norm_num) _, ?_, fun t ht => hh t ht x r h hr⟩
  rintro y ⟨_, hy, hp⟩
  change Price _ (y - x) at hp
  exact hx.also (hp.ksp.mono (hq.trans hy.le))

/-- To check through the tube for a field supported in the cap, it is
enough to test at pure time motion in the cap, given the disc regularity. -/
theorem arc_tube_of_cap
    (supp : ∀ t ∈ delta, ∀ x ∈ kTube, m t x ≠ 0 → Price (3 * Jj) (ksp x))
    (hh : ∀ t ∈ delta, ∀ x r, 3 * Jj ≤ r → ExactPrice r (ksp x) →
      Hol (m t) (kBall (r+17) (center (f t) x)))
    (test : ∀ x, Price (3 * Jj) (ksp x) → Arc (fun t => m t (center (f t) x))) :
    ∀ x ∈ kTube, Arc (fun t => m t (turnT (f t) x)) := by
  intro x hx
  by_cases hp : Price (3 * Jj) (ksp x)
  · exact (hf.arc_center_cap_iff hh).mp test x hp
  apply (Arc.const 0).congr
  intro t ht
  symm
  by_contra h
  exact hp (((hf.ok ht).price_turnT_iff hx).mp
    (supp t ht _ ((hf.ok ht).turnT_maps hx) h))

end Walk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
