module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Geometry of scale matching

Part of the implementation of `HearTheory` for ADS qscreen. Also
useful directly for working with these profiles.

* Geometry of admissible domains, including through-widths.
* Reading out closed-domain properties and continuing from
  the closed shell to the two halos (via radial lines).
* Regularity and joint lifting of profiles.
* Comoving arcs. For a trip across parameter space along which
  we have comoving arc control on the spot, we retain arc control
  when making small displacements in space. Works in lab axes if
  their mismatch with the individual oblique axes changes little
  (`Trip.lab`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

namespace HearWork
open scoped ZoomCalc.KGrow

variable {R : Range} {j : ℝ} {m : K} {x : KV 4}

/-! ## Price estimates -/

theorem j_lt (hr : R.Valid j) : j < R.k := by
  zprice [hr.heat.2, hr.plan.lower]

theorem k_nonneg (hr : R.Valid j) : 0 ≤ R.k := by zprice [hr.plan.lower]
theorem p_nonneg (hr : R.Valid j) : 0 ≤ R.P.p := by zprice [hr.plan.tier.1]
theorem pw (hr : R.Valid j) : R.P.p ≤ R.w := by zprice [hr.plan.tier.2, hr.width_lo]
theorem w_nonneg (hr : R.Valid j) : 0 ≤ R.w := (p_nonneg hr).trans (pw hr)

theorem kw (hr : R.Valid j) : 2 * R.k ≤ R.w + life := by
  zprice [hr.ceiling, w_nonneg hr]

theorem hot_valid (hr : R.Valid j) : (hot R.P j).Valid R.k :=
  { hr.plan with
    heat := fun j' h => Option.some.inj h ▸
      ⟨show R.P.p ≤ j by zprice [hr.plan.tier.2, hr.heat.1], hr.heat.2⟩ }

theorem t_pos (hr : R.Valid j) : 0 < R.T := zero_lt_one.trans_le hr.buffer

theorem b_pos (hr : R.Valid j) (t) : 0 < b R.P.s j t :=
  mul_pos (mon_pos _) (hr.plan.strip.pos t)

theorem inv_b (hr : R.Valid j) (t) : Price (-j - R.k) (b R.P.s j t)⁻¹ := by
  unfold b
  zprice [hr.plan.strip.floor t]

theorem high_L (hr : R.Valid j) (t) : High 0 (R.P.s.L t) := by
  have h := hr.plan.strip.bound t
  unfold Box.cap at h
  kgrow [hr.plan.strip.pos t, h]

theorem high_b (hr : R.Valid j) (t) : High 0 (b R.P.s j t) := by
  unfold b
  zprice [high_L hr t, hr.heat.1]

theorem mass_nonneg (hm : Mass m) : 0 ≤ m :=
  hm.elim (fun h => h ▸ (mon_pos _).le) (fun h => h ▸ le_rfl)

theorem mass_price (hm : Mass m) : Price life m := by
  rcases hm with rfl | rfl <;> zprice []

theorem gap (hr : R.Valid j) (hm : Mass m) (t) :
    Neck.Gap (gapScale R.P.s m R.T j t) := by
  refine ⟨div_nonneg (mul_nonneg (mass_nonneg hm) (t_pos hr).le) (b_pos hr t).le, ?_⟩
  unfold gapScale
  zprice [mass_price hm, hr.buffer_price, inv_b hr t, j_lt hr, hr.ceiling]

/-! ## Radius -/

theorem spatial (t) (y : KV 3) : space (ktx t y) = y := by
  ext i
  rfl

theorem temporal (t) (y : KV 3) : ktx t y 0 = t := rfl

theorem parts (x : KV 4) : ktx (x 0) (space x) = x := by
  ext i
  cases i using Fin.cases <;> rfl

theorem rho_time (t) (x : KV 4) : rhoDisk (ktx t (space x)) = rhoDisk x := by
  rw [rhoDisk, spatial]
  rfl

theorem tube_iff : x ∈ kTube ↔ krad (space x) ≤ 1 := by
  change space x ⬝ᵥ space x ≤ 1 ↔ _
  simpa only [one_pow, krad_sq] using sq_le_sq₀ (krad_nonneg (space x)) zero_le_one

theorem rho_nonneg (x : KV 4) : 0 ≤ rhoDisk x :=
  mul_nonneg (by norm_num) (krad_nonneg _)

theorem tube_high (hx : High 0 (rhoDisk x)) : x ∈ kTube := by
  rw [tube_iff]
  unfold rhoDisk at hx
  kgrow [hx]

theorem field_ftn : fieldSet ftn = shell gate 1 := by
  ext x
  have h : 0 < ftn := mon_pos _
  change 0 < rhoDisk x ∧ 3 * ftn ≤ rhoDisk x ∧ x ∈ kTube ↔
    3 / 2 * ftn ≤ krad (space x) ∧ krad (space x) ≤ 1
  rw [tube_iff, rhoDisk]
  constructor
  · exact fun hx => ⟨by linarith only [hx.2.1], hx.2.2⟩
  · exact fun hx => ⟨by linarith only [hx.1, h], by linarith only [hx.1], hx.2⟩

theorem spot_high (hr : R.Valid j) (hx : Price 0 (xRat R.P.s j x)) :
    High 0 (rhoDisk x) := by
  unfold xRat at hx
  zprice [b_pos hr (x 0), high_b hr (x 0), hx]

theorem spot_tube (hr : R.Valid j) (m) : R.spot m j ⊆ kTube :=
  fun _ hx => tube_high (spot_high hr hx.2)

theorem field_thru (R : Range) (m) : fieldSet m ⊆ R.thru m :=
  fun x hx => ⟨⟨hx.1, .inl hx.2.1⟩, x, hx.2.2, by
    change High _ (x - x)
    rw [sub_self]
    exact High.zero⟩

theorem spot_thru (hr : R.Valid j) (m) : R.spot m j ⊆ R.thru m :=
  fun x hx => ⟨hx.1, x, spot_tube hr m hx, by
    change High _ (x - x)
    rw [sub_self]
    exact High.zero⟩

theorem radius_val (x : KV 4) : valZ (rhoDisk x) = valZ (space x) := by
  have h : valZ (krad (space x)) = valZ (space x) :=
    valZ_eq_valZ.mpr fun _ => price_krad_iff
  unfold rhoDisk
  zprice [h]

theorem radius_diff (x y : KV 4) :
    valZ (space x - space y) ≤ valZ (rhoDisk x - rhoDisk y) :=
  valZ_le_valZ.mpr fun p h => by
    rw [rhoDisk, rhoDisk, ← mul_sub]
    zprice [h.krad_sub]

/-! ## Stability under local variations -/

variable {t t' : K}

theorem L_lip {s : Strip} {k : ℝ} (hs : s.OK k) (t t' : K) :
    valZ (t - t') ≤ valZ (s.L t - s.L t') :=
  valZ_le_valZ.mpr fun p h => by
    kgrow [hs.lip t t', h, K.abs_sin_le_abs (t - t')]

theorem L_same (hr : R.Valid j) (ht : t' ∈ timeDisc R.P t) :
    valZ (R.P.s.L t') = valZ (R.P.s.L t) := by
  change High R.P.p ((t' - t) / R.P.s.L t) at ht
  zprice [ht, hr.plan.strip.pos t, p_nonneg hr, L_lip hr.plan.strip t' t]

theorem b_same (hr : R.Valid j) (ht : t' ∈ timeDisc R.P t) :
    valZ (b R.P.s j t') = valZ (b R.P.s j t) := by
  unfold b
  zprice [L_same hr ht]

variable {y : KV 4}

theorem pos_move (hx : 0 < rhoDisk x)
    (hr : valZ (rhoDisk y) = valZ (rhoDisk x)) : 0 < rhoDisk y :=
  (rho_nonneg y).lt_of_ne (Ne.symm (by zprice [hr, hx]))

theorem x_move (hs : Price 0 (xRat R.P.s j x))
    (hr : valZ (rhoDisk y) = valZ (rhoDisk x))
    (hb : valZ (b R.P.s j (y 0)) = valZ (b R.P.s j (x 0))) :
    Price 0 (xRat R.P.s j y) := by
  unfold xRat at *
  zprice [hs, hr, hb]

theorem y_move (hs : High 0 (yRat m R.T x))
    (hr : valZ (rhoDisk y) = valZ (rhoDisk x)) : High 0 (yRat m R.T y) := by
  unfold yRat at *
  zprice [hs, hr]

theorem far (hr : R.Valid j) (hx : 0 < rhoDisk x) (hy : High 0 (yRat m R.T x)) :
    3 * m < rhoDisk x := by
  unfold yRat at hy
  kgrow [hx, hy, hr.buffer]

theorem past_move (hs : x ∈ R.pastScreen m)
    (hr : valZ (rhoDisk y) = valZ (rhoDisk x))
    (hd : High R.w ((rhoDisk y - rhoDisk x) / rhoDisk x)) :
    y ∈ R.pastScreen m := by
  refine ⟨pos_move hs.1 hr, ?_⟩
  rcases hs.2 with h|h
  · refine or_iff_not_imp_left.mpr fun h' => ?_
    have g : |rhoDisk y - 3 * m| ≤ |rhoDisk y - rhoDisk x| :=
      by
        rw [abs_of_neg (sub_neg.mpr (not_le.mp h'))]
        exact (neg_le_neg (sub_le_sub_left h _)).trans (neg_le_abs _)
    zprice +sign [hr, hd, g]
  · right
    zprice [hr, h, hd, sub_add_sub_cancel (rhoDisk y) (rhoDisk x) (3 * m)]

theorem radius_near {w : ℝ} (hw : 0 ≤ w) (hx : 0 < rhoDisk x)
    (hd : High w ((rhoDisk y - rhoDisk x) / rhoDisk x)) :
    valZ (rhoDisk y) = valZ (rhoDisk x) := by zprice [hw, hx, hd]

theorem spot_move (hr : R.Valid j) (hs : x ∈ R.spot m j)
    (hd : High R.w ((rhoDisk y - rhoDisk x) / rhoDisk x))
    (hb : valZ (b R.P.s j (y 0)) = valZ (b R.P.s j (x 0))) :
    y ∈ R.spot m j :=
  let he := radius_near (w_nonneg hr) hs.1.1 hd
  ⟨past_move hs.1 he hd, x_move hs.2 he hb⟩

theorem spot_radius (hs : x ∈ R.spot m j) (he : rhoDisk y = rhoDisk x)
    (hb : valZ (b R.P.s j (y 0)) = valZ (b R.P.s j (x 0))) :
    y ∈ R.spot m j :=
  ⟨past_move hs.1 (congrArg _ he) (by rw [he, sub_self, zero_div]; exact High.zero),
    x_move hs.2 (congrArg _ he) hb⟩

theorem spot_time (hr : R.Valid j) (hs : x ∈ R.spot m j)
    (ht : t ∈ timeDisc R.P (x 0)) : ktx t (space x) ∈ R.spot m j :=
  spot_radius hs (rho_time t x) (b_same hr ht)

theorem radius_close {p : ℝ} (hy : space y ∈ earDisc p x) :
    High p ((rhoDisk y - rhoDisk x) / rhoDisk x) := by
  change High p ((rhoDisk x)⁻¹ • (space y - space x)) at hy
  zprice [hy, radius_diff y x]

theorem spot_wide (hr : R.Valid j) (hs : x ∈ R.spot m j) (hy : High 0 (yRat m R.T x))
    (he : valZ (rhoDisk y) = valZ (rhoDisk x))
    (hb : valZ (b R.P.s j (y 0)) = valZ (b R.P.s j (x 0))) :
    y ∈ R.spot m j ∧ High 0 (yRat m R.T y) := by
  have hp := pos_move hs.1.1 he
  have hy' := y_move hy he
  exact ⟨⟨⟨hp, .inl (far hr hp hy').le⟩, x_move hs.2 he hb⟩, hy'⟩

theorem inv_past (hr : R.Valid j) (hx : x ∈ R.pastScreen ftn) :
    Price (-life) (rhoDisk x)⁻¹ := by
  rcases hx.2 with h|h
  · kgrow [h]
  · zprice [h, hx.1, w_nonneg hr]

/-! ## Absolute widths -/

theorem space_high {d : ℝ} (hy : High d (y - x)) : High d (space y - space x) :=
  hy.imp (fun _ ⟨hd, h⟩ => ⟨hd, fun i => h i.succ⟩)

theorem deep_time (hr : R.Valid j) (hy : High (2 * R.k) (y - x)) :
    y 0 ∈ timeDisc R.P (x 0) := by
  have : High (2 * R.k) (y 0 - x 0) := hy.imp (fun _ ⟨hd, h⟩ => ⟨hd, h 0⟩)
  change High _ _
  zprice [this, hr.plan.strip.floor (x 0), hr.plan.tier.2, hr.plan.lower]

theorem via_thick {d : ℝ} (hr : R.Valid j) (hx : x ∈ R.pastScreen m)
    (hd : 2 * R.k ≤ d) (hi : Price (R.w - d) (rhoDisk x)⁻¹)
    (hy : High d (y - x)) :
    y ∈ R.pastScreen m ∧ y 0 ∈ timeDisc R.P (x 0) ∧ space y ∈ earDisc R.w x := by
  have he : space y ∈ earDisc R.w x := by
    change High R.w _
    zprice [space_high hy, hi]
  have ht := deep_time hr (hy.mono hd)
  have hg := radius_close he
  exact ⟨past_move hx (radius_near (w_nonneg hr) hx.1 hg) hg, ht, he⟩

theorem thru_thick {d : ℝ} (hr : R.Valid j) (hx : x ∈ R.thru m)
    (hd : 2 * R.k ≤ d) (hi : Price (R.w - d) (rhoDisk x)⁻¹)
    (hy : High d (y - x)) : y ∈ R.thru m := by
  refine ⟨(via_thick hr hx.1 hd hi hy).1, ?_⟩
  rcases hx.2 with ⟨z, hz, h⟩
  change High _ (x - z) at h
  refine ⟨z, hz, ?_⟩
  change High _ (y - z)
  zprice [hy, h, hd, sub_add_sub_cancel y x z]

theorem thick_full (hr : R.Valid j) :
    kThick (R.w + life) (R.thru ftn) ⊆ R.thru ftn := by
  rintro y ⟨x, hx, hy⟩
  exact thru_thick hr hx (kw hr) (by zprice [inv_past hr hx.1]) hy

/-! ## Ray parametrization -/

def rayPt (s : Strip) (j : ℝ) (t : K) (n : KS2) (ξ : K) : KV 4 :=
  ktx t ((b s j t * ξ / 2) • n.1)

variable {ξ : K} (hr : R.Valid j)

include hr

theorem ray_radius (t) (n) (hξ : 0 < ξ) :
    rhoDisk (rayPt R.P.s j t n ξ) = b R.P.s j t * ξ := by
  have hb := b_pos hr t
  rw [rhoDisk, rayPt, spatial, krad_smul, KSph.krad_val, mul_one,
    abs_of_pos (div_pos (mul_pos hb hξ) two_pos)]
  ring

theorem ray_rat (t) (n) (hξ : 0 < ξ) :
    xRat R.P.s j (rayPt R.P.s j t n ξ) = ξ := by
  rw [xRat, ray_radius hr t n hξ]
  exact mul_div_cancel_left₀ _ (b_pos hr t).ne'

theorem ray_y (t) (n) (hξ : 0 < ξ) :
    yRat m R.T (rayPt R.P.s j t n ξ) = gapScale R.P.s m R.T j t / ξ := by
  rw [yRat, ray_radius hr t n hξ]
  rw [gapScale, ← div_div]

theorem ray_far (n) (hp : 0 < ξ) (hx : Price 0 ξ)
    (hy : High 0 (gapScale R.P.s m R.T j t / ξ)) :
    rayPt R.P.s j t n ξ ∈ R.spot m j ∩ fieldSet m := by
  have hp' := (ray_radius hr t n hp).symm ▸ mul_pos (b_pos hr t) hp
  have hf := (far hr hp' ((ray_y hr t n hp).symm ▸ hy)).le
  have hs : rayPt R.P.s j t n ξ ∈ R.spot m j :=
    ⟨⟨hp', .inl hf⟩, (ray_rat hr t n hp).symm ▸ hx⟩
  exact ⟨hs, hp', hf, spot_tube hr m hs⟩

theorem ray_mem (n) (hξ : ξ ∈ Neck.belt (gapScale R.P.s m R.T j t)) :
    rayPt R.P.s j t n ξ ∈ R.spot m j ∩ fieldSet m :=
  ray_far hr n hξ.1 hξ.2.1.price hξ.2.2

def rayDir (x : KV 4) : KS2 := KSph.toSph (space x)

theorem ray_self (x : KV 4) :
    rayPt R.P.s j (x 0) (rayDir x) (xRat R.P.s j x) = x := by
  rw [rayPt, xRat, mul_div_cancel₀ _ (b_pos hr _).ne', rhoDisk,
    mul_div_cancel_left₀ _ two_ne_zero, rayDir, KSph.krad_smul_toSph, parts]

omit hr

theorem makeAreas : HearAPI.Areas where
  fieldSet_ftn := field_ftn
  hot := hot_valid
  b_pos := b_pos
  inv_b := inv_b
  gap := gap
  field_subset := field_thru
  spot_subset := spot_thru
  spot_tube := spot_tube
  spot_time hr _ hs _ ht := spot_time hr hs ht
  spot_near hr _ x hs y h :=
    spot_move hr hs (radius_close (by rw [spatial]; exact h)) rfl
  spot_wide hr _ x hs hy y h :=
    spot_wide hr hs hy
      (radius_near (p_nonneg hr) hs.1.1 (radius_close (by rw [spatial]; exact h))) rfl
  thick := thick_full
  ray_mem hr _ _ n _ h := ray_mem hr n h

/-! ## Mask overlap -/

variable {s : Strip}

theorem mask_price (s : Strip) (j) (x) : Price 0 (mask s j x) :=
  .smoothTransition _

theorem mask_zero (h : High 0 (xRat s j x)) : mask s j x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by kgrow [h]))

theorem mask_one (h : 1 ≤ xRat s j x) : mask s j x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith only [h])

theorem x_nonneg (hr : R.Valid j) (x) : 0 ≤ xRat R.P.s j x :=
  div_nonneg (rho_nonneg x) (b_pos hr _).le

theorem x_le (hr : R.Valid j) (hx : x ∈ R.pastScreen m) (hn : x ∉ R.spot m j) :
    1 ≤ xRat R.P.s j x := by
  by_contra! h
  exact hn ⟨hx, Price.one.of_le (x_nonneg hr _) h.le⟩

theorem either (hr : R.Valid j) (hx : x ∈ R.pastScreen m) :
    x ∈ R.spot m j ∨ mask R.P.s j x = 1 :=
  or_iff_not_imp_left.mpr fun hn => mask_one (x_le hr hx hn)

/-- When mask is not certainly zero, past screen and in wide regime. -/
theorem lit (hr : R.Valid j) (hm : Mass m) (hx : ¬ High 0 (xRat R.P.s j x)) :
    High 0 (yRat m R.T x) ∧ 0 < rhoDisk x ∧ 3 * m < rhoDisk x := by
  unfold xRat at hx
  have hy : High 0 (yRat m R.T x) := by
    unfold yRat
    have hg := (gap hr hm (x 0)).2
    unfold gapScale at hg
    zprice [hx, hg]
  have hp : 0 < rhoDisk x := (rho_nonneg _).lt_of_ne (Ne.symm (by zprice [hx]))
  exact ⟨hy, hp, far hr hp hy⟩

theorem lit_field (hr : R.Valid j) (hm : Mass m) (hx : x ∈ kTube) :
    mask R.P.s j x = 0 ∨ x ∈ fieldSet m := by
  by_cases h : High 0 (xRat R.P.s j x)
  · exact .inl (mask_zero h)
  · have H := lit hr hm h
    exact .inr ⟨H.2.1, H.2.2.le, hx⟩

theorem lit_thru (hr : R.Valid j) (hm : Mass m) (hx : x ∈ kThick (2*R.k) kTube) :
    mask R.P.s j x = 0 ∨ x ∈ R.thru m := by
  by_cases h : High 0 (xRat R.P.s j x)
  · exact .inl (mask_zero h)
  · have H := lit hr hm h
    exact .inr ⟨⟨H.2.1, .inl H.2.2.le⟩, hx⟩

variable {n : K}

theorem L_period {k} (hs : s.OK k) (t) (hn : IntK n) :
    s.L (t + K.pi * n) = s.L t := by
  have h := hs.lip (t + K.pi * n) t
  rwa [add_sub_cancel_left, mul_comm K.pi n, K.sin_int_mul_pi hn, abs_zero, mul_zero,
    abs_nonpos_iff, sub_eq_zero, mul_comm n K.pi] at h

theorem b_period (hr : R.Valid j) (t) (hn : IntK n) :
    b R.P.s j (t + K.pi * n) = b R.P.s j t := by
  rw [b, b, L_period hr.plan.strip t hn]

theorem mask_period (hr : R.Valid j) (t) (z : KV 3) (hn : IntK n) :
    mask R.P.s j (ktx (t + K.pi * n) z) = mask R.P.s j (ktx t z) := by
  simp only [mask, xRat, rhoDisk, spatial, temporal, b_period hr t hn]

theorem mask_pi (hr : R.Valid j) (t) (z : KV 3) :
    mask R.P.s j (ktx (t + K.pi) z) = mask R.P.s j (ktx t z) := by
  simpa only [mul_one] using mask_period hr t z IntK.one

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {X RX : Type} [Reps X RX] {S : Scope X}
variable {v : ℝ} {u : TField A} {f : X → TField A}

/-! ## Reading off closed-domain properties -/

theorem crop_eq (u : TField A) (h : mask s j x = 1) (θ) :
    crop s j u θ x = u θ x := by rw [crop, h, one_smul]

theorem crop_price (hr : R.Valid j) (hm : Mass m)
    (hu : ∀ θ x, x ∈ fieldSet m → Price v (u θ x)) (θ) (hx : x ∈ kTube) :
    Price v (crop R.P.s j u θ x) := by
  rw [crop]
  rcases lit_field hr hm hx with h|h
  · rw [h, zero_smul]; exact Price.zero
  · zprice [mask_price R.P.s j x, hu θ x h]

theorem crop_deck (hr : R.Valid j) (hm : Mass m) (hu : DeckT u (fieldSet m)) :
    DeckT (crop R.P.s j u) kTube := by
  intro θ t z hz
  rw [crop, crop, mask_pi hr]
  rcases lit_field hr hm hz with h|h
  · rw [h, zero_smul, zero_smul]
  · rw [hu θ t z h]

theorem mantle_price (hu : R.Mantle m j v u) (θ) (hx : x ∈ R.spot m j) :
    Price v (u θ x) := hu.neutral x hx θ ▸ hu.price x hx

theorem mantle_period (hr : R.Valid j) (hu : R.Mantle m j v u) (θ φ t z)
    (hx : ktx t z ∈ R.spot m j) (hn : IntK n) :
    u φ (ktx (t + K.pi * n) z) = u θ (ktx t z) := by
  have h' : ktx (t + K.pi * n) z ∈ R.spot m j :=
    spot_radius hx (by simp only [rhoDisk, spatial]) (congrArg _ (b_period hr t hn))
  rw [hu.neutral _ h' φ, hu.neutral _ hx θ, hu.period t z hx _ hn]

theorem deck_glue (hr : R.Valid j) (hu : R.Mantle m j v u)
    (hd : DeckT (crop R.P.s j u) kTube) : DeckT u (fieldSet m) := by
  intro θ t z hx
  rcases either hr (field_thru R m hx).1 with h|h
  · simpa only [mul_one] using mantle_period hr hu θ (θ + _) t z h IntK.one
  · have h' := hd θ t z hx.2.2
    rwa [crop_eq _ ((mask_pi hr t z).trans h), crop_eq _ h] at h'

theorem closed_per (hr : R.Valid j) (hu : R.FieldOK m j v u) :
    PerT u (fieldSet m) where
  phase x hx θ φ hφ := by
    rcases either hr (field_thru R m hx).1 with h|h
    · exact (hu.mantle.neutral x h _).trans (hu.mantle.neutral x h _).symm
    · simpa only [crop_eq _ h] using hu.bulk.perT.phase x hx.2.2 θ φ hφ
  time θ t z hx n hn := by
    have h2 : 2 * K.pi * n = K.pi * (n + n) := by ring
    rcases either hr (field_thru R m hx).1 with h|h
    · rw [h2]
      exact mantle_period hr hu.mantle θ θ t z h (hn.add hn)
    · have h' : mask R.P.s j (ktx (t + 2 * K.pi * n) z) = 1 := by
        rw [h2, mask_period hr t z (hn.add hn), h]
      simpa only [crop_eq _ h', crop_eq _ h] using hu.bulk.perT.time θ t z hx.2.2 n hn

theorem eval (hu : S.FieldOK m j v f) (hs : S.Valid j) (a) (ha : a ∈ S.F.dom) :
    (S.range a).FieldOK m j v (f a) where
  mantle := hu.mantle.mantle a ha
  bulk := hu.crop.bulk.bulk a ha
  deck := deck_glue (hs.range a ha) (hu.mantle.mantle a ha) (hu.crop.deck a ha)
  price θ x hx := by
    rcases either (hs.range a ha) (field_thru (S.range a) m hx).1 with h|h
    · exact mantle_price (hu.mantle.mantle a ha) θ h
    · rw [← crop_eq (f a) h]
      exact hu.crop.bulk.price a ha θ x hx.2.2

theorem spot_sync {a b r} (h : S.Match a b r) :
    (S.range a).spot m j = (S.range b).spot m j := by
  simp only [Range.spot, Range.pastScreen, Scope.range, h.strip]

theorem mantle_sync (hu : S.Mantle m j v f) (hs : S.Valid j)
    {a b r} (h : S.sync a b r) (θ φ) (hx : x ∈ (S.range a).spot m j) :
    f a θ x = f b φ x := by
  have h' := hs.sync h
  rw [(hu.mantle a h'.left).neutral x hx, hu.agree h hx]
  exact ((hu.mantle b h'.right).neutral x ((spot_sync h') ▸ hx) _).symm

theorem agree_closed (hu : S.FieldOK m j v f) (hs : S.Valid j)
    {a b r} (h : S.sync a b r) : AgreeT r (f a) (f b) (fieldSet m) := by
  intro θ φ hθ x hx
  have h' := hs.sync h
  rcases either (hs.range a h'.left) (field_thru (S.range a) m hx).1 with hm|hm
  · exact mantle_sync hu.mantle hs h _ _ hm
  · change mask (S.F.plan a).s _ _ = _ at hm
    have e := hu.crop.agree h hθ hx.2.2
    rwa [crop_eq _ hm, ← h'.strip, crop_eq _ hm] at e

/-! ## Singleton families and settings -/

theorem valid_heat {j'} (hs : S.Valid j) (hj : Heat j') : S.Valid j' :=
  { hs with
    heat := hj
    range := fun a ha => { hs.range a ha with heat := hj } }

theorem hot_scope (hs : S.Valid j) : (S.hot j).Valid :=
  { hs.family with
    plan := fun a ha => hot_valid (hs.range a ha) }

theorem axes_price (hr : R.Valid j) : Price 0 R.Q := by zprice [hr.upright]

theorem valid_single {σ : Speed} (hr : R.Valid j) (hσ : Price 0 σ) :
    (R.single σ).Valid j :=
  ⟨Family.valid_singleton.mpr hr.plan, fun _ _ => hr,
   Family.item_singleton.mpr (axes_price hr), Family.item_singleton.mpr hσ,
   fun h => h.elim, hr.ceiling, hr.width_lo, hr.width_hi,
   hr.buffer, hr.buffer_price, hr.heat⟩

theorem knows_single {u} (hu : R.Knows v u) (σ) : (R.single σ).Knows v (fun _ => u) :=
  ⟨fun _ _ => hu, hu.lifts.comp (.snd .id) (fun _ _ => trivial), fun h => h.elim, fun _ => rfl⟩

theorem mantle_single (hu : R.Mantle m j v u) (σ) : (R.single σ).Mantle m j v (fun _ => u) :=
  ⟨fun _ _ => hu, hu.lifts.comp (.snd .id) (fun _ h => h.2), fun h => h.elim, fun _ _ _ => rfl⟩

theorem field_single (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m) (σ) :
    (R.single σ).FieldOK m j v (fun _ => u) :=
  ⟨mantle_single hu.mantle σ, Family.bulk_singleton.mpr ⟨hu.bulk, fun θ _ hx =>
     crop_price hr hm hu.price θ hx⟩, fun _ _ => crop_deck hr hm hu.deck, fun h => h.elim⟩

theorem makeSettings : HearAPI.Settings :=
  ⟨valid_heat, hot_scope, valid_single, knows_single, mantle_single, field_single⟩

/-! ## Joint widths -/

def Focus (R : Range) (m : K) (x : KV 4) (r : ℝ) : Prop :=
  r = R.w ∨ (r = R.P.p ∧ High 0 (yRat m R.T x))

variable {r : ℝ}

theorem focus_nonneg (hr : R.Valid j) (hf : Focus R m x r) : 0 ≤ r := by
  rcases hf with rfl | ⟨rfl, _⟩
  · exact w_nonneg hr
  · exact p_nonneg hr

def patch (P : Plan) (x : KV 4) (r : ℝ) : Set (KV 4) :=
  {y | y 0 ∈ timeDisc P (x 0) ∧ space y ∈ earDisc r x}

theorem time_self (P) (t) : t ∈ timeDisc P t := by
  change High _ _
  rw [sub_self, zero_div]
  exact High.zero

theorem ear_self (r) (x) : space x ∈ earDisc r x := by
  change High _ _
  rw [sub_self, smul_zero]
  exact High.zero

theorem patch_spot (hr : R.Valid j) (hx : x ∈ R.spot m j) (hf : Focus R m x r)
    (hy : y ∈ patch R.P x r) :
    y ∈ R.spot m j ∧ Focus R m y r := by
  have hb := b_same hr hy.1
  have hd := radius_close hy.2
  rcases hf with rfl | ⟨rfl, hi⟩
  · exact ⟨spot_move hr hx hd hb, .inl rfl⟩
  · have h := spot_wide hr hx hi (radius_near (p_nonneg hr) hx.1.1 hd) hb
    exact ⟨h.1, .inr ⟨rfl, h.2⟩⟩

theorem patch_point {z : KV 3} (ht : t ∈ timeDisc R.P (x 0)) (hz : z ∈ earDisc r x) :
    ktx t z ∈ patch R.P x r :=
  ⟨ht, by rw [spatial]; exact hz⟩

theorem arc_space {f : K → KV 4} (hf : Arc f) : Arc (fun z => space (f z)) :=
  fun i => hf.apply i.succ

theorem arc_point {t : K → K} {f : K → KV 3} (ht : Arc t) (hf : Arc f) :
    Arc (fun z => ktx (t z) (f z)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact hf.apply i

theorem patch_space (hu : R.Mantle m j v u) (hx : x ∈ R.spot m j) (hf : Focus R m x r) :
    Hol (fun z => u 0 (ktx (x 0) z)) (earDisc r x) := by
  rcases hf with rfl | ⟨rfl, hi⟩
  · exact hu.annulus x hx
  · exact hu.wide x hx hi

theorem ear_time (t) (x : KV 4) :
    earDisc r (ktx t (space x)) = earDisc r x := by
  simp only [earDisc, rho_time, spatial]

theorem patch_hol [ArcTheory] (hu : R.Mantle m j v u) (hr : R.Valid j)
    (hx : x ∈ R.spot m j) (hf : Focus R m x r) : Hol (u 0) (patch R.P x r) := by
  intro f ha hm
  let g (z w : K) := u 0 (ktx (f z 0) (space (f w)))
  have h₁ (z) (hz : z ∈ delta) : Arc (g z) := by
    have hy := patch_spot hr hx hf (patch_point (hm hz).1 (ear_self _ _))
    have hh := patch_space hu hy.1 hy.2
    rw [ear_time, temporal] at hh
    exact hh (arc_space ha) (fun _ hw => (hm hw).2)
  have h₂ (w) (hw : w ∈ delta) : Arc (fun z => g z w) := by
    have hy := patch_spot hr hx hf (patch_point (time_self _ _) (hm hw).2)
    have hh := hu.time _ hy.1
    rw [spatial, temporal] at hh
    exact hh (ha.apply 0) (fun _ hz => (hm hz).1)
  simpa only [g, parts] using arc_diag g h₁ h₂

theorem patch_arc [ArcTheory] (hu : R.Mantle m j v u) (hr : R.Valid j)
    (hx : x ∈ R.spot m j) (hf : Focus R m x r) {f : K → KV 4}
    (ha : Arc f) (hm : Set.MapsTo f delta (patch R.P x r)) (φ : K → Phase) :
    Arc (fun z => u (φ z) (f z)) :=
  (patch_hol hu hr hx hf ha hm).congr fun _ hz =>
    (hu.neutral _ (patch_spot hr hx hf (hm hz)).1 _).symm

/-! ## Germs on absolute widths -/

theorem deep_x (hr : R.Valid j) (hx : Price 0 (xRat R.P.s j x))
    (hy : High (2 * R.k) (y - x)) : Price 0 (xRat R.P.s j y) := by
  unfold xRat at *
  zprice [hx, radius_diff y x, space_high hy, b_same hr (deep_time hr hy),
    inv_b hr (x 0), j_lt hr]

theorem outer_mask (hr : R.Valid j) (hx : ¬ Price 0 (xRat R.P.s j x))
    (hy : High (2 * R.k) (y - x)) : mask R.P.s j y = 1 := by
  apply mask_one
  by_contra! h
  exact hx (deep_x hr (Price.one.of_le (x_nonneg hr _) h.le) (by zprice [hy]))

theorem outer_germ (hr : R.Valid j) (hu : R.FieldOK m j v u)
    (hx : x ∈ kThick (2 * R.k) kTube) (hn : ¬ Price 0 (xRat R.P.s j x)) (θ) :
    Hol (Function.uncurry u) (disc (2 * R.k) θ ×ˢ disc (2 * R.k) x) := by
  have hxt : (θ, x) ∈ kThick (2 * R.k) (Set.univ ×ˢ kTube) := by
    rcases hx with ⟨z, hz, h⟩
    refine ⟨(θ, z), ⟨trivial, hz⟩, ?_⟩
    rw [kBall_prod]
    refine ⟨?_, h⟩
    change High _ (θ - θ)
    rw [sub_self]
    exact High.zero
  have hh := hu.bulk.regularZ.thick.hol _ hxt
  rw [kBall_prod] at hh
  exact hh.congr (fun ⟨_, _⟩ h => crop_eq _ (outer_mask hr hn h.2) _)

variable {d : ℝ}

theorem germ [ArcTheory] (hr : R.Valid j) (hu : R.FieldOK m j v u) (hx : x ∈ R.thru m)
    (hd : 2 * R.k ≤ d) (hi : Price (R.w - d) (rhoDisk x)⁻¹) (θ) :
    Hol (Function.uncurry u) (disc d θ ×ˢ disc d x) := by
  by_cases h : Price 0 (xRat R.P.s j x)
  · exact fun f ha hm => patch_arc hu.mantle hr ⟨hx.1, h⟩ (.inl rfl) ha.snd
      (fun _ hz => (via_thick hr hx.1 hd hi (hm hz).2).2) _
  · exact (outer_germ hr hu hx.2 h _).mono
      (fun _ p => ⟨High.mono p.1 hd, High.mono p.2 hd⟩)

theorem exists_size (R : Range) (x : KV 4) :
    ∃ d, 2 * R.k ≤ d ∧ Price (R.w - d) (rhoDisk x)⁻¹ := by
  rcases exists_price (rhoDisk x)⁻¹ with ⟨p, hp⟩
  exact ⟨max (2 * R.k) (R.w - p), le_max_left _ _, hp.mono
    (sub_le_comm.mp (le_max_right _ _))⟩

theorem full_germ [ArcTheory] (hr : R.Valid j) (hu : R.Full j v u)
    (hx : x ∈ R.thru ftn) (θ) :
    Hol (Function.uncurry u) (disc (R.w + life) θ ×ˢ disc (R.w + life) x) :=
  germ hr hu hx (kw hr) (by zprice [inv_past hr hx.1]) θ

/-! ## Continuation

Through conditions on radial lines: extrapolate from the closed part
to both halos using the zoom continuation on an interval.
-/

def line (t : K) (n : KS2) (r : K) : KV 4 :=
  ktx t ((r / 2) • n.1)

theorem arc_line {s : K → K} (hs : Arc s) (t) (n) : Arc (fun z => line t n (s z)) :=
  arc_point (.const _) ((show Arc (fun z => s z / 2) by
    simp only [div_eq_mul_inv]
    exact hs.mul (.const _)).smul (.const _))

theorem line_radius (t n) (hp : 0 < ξ) : rhoDisk (line t n ξ) = ξ := by
  rw [line, rhoDisk, spatial, krad_smul, KSph.krad_val, mul_one,
    abs_of_pos (div_pos hp two_pos)]
  ring

theorem line_self (x : KV 4) : line (x 0) (rayDir x) (rhoDisk x) = x := by
  rw [line, rhoDisk, mul_div_cancel_left₀ _ two_ne_zero, rayDir,
    KSph.krad_smul_toSph, parts]

theorem line_disc {a : K} (t) (n) (hs : ξ ∈ disc d a) :
    line t n ξ ∈ disc d (line t n a) := by
  have h : High d ((ξ / 2) • n.1 - (a / 2) • n.1) := by
    rw [← sub_smul, ← sub_div]
    zprice [hs, n.exactPrice_val]
  rcases h with ⟨d', h', hh⟩
  refine ⟨d', h', fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    change Price d' (t - t)
    rw [sub_self]
    exact Price.zero
  | succ i => exact hh i

theorem tube_radius : x ∈ kTube ↔ rhoDisk x ≤ 2 := by
  rw [tube_iff, rhoDisk]
  constructor <;> intro h <;> linarith only [h]

theorem line_field (t n) (hp : 0 < ξ) (hi : ξ ∈ Set.Icc (3 * m) 2) :
    line t n ξ ∈ fieldSet m :=
  ⟨(line_radius t n hp).symm ▸ hp, by rw [line_radius t n hp]; exact hi.1, by
    rw [tube_radius, line_radius t n hp]
    exact hi.2⟩

theorem ends_le (hm : Mass m) : 3 * m ≤ 2 := by
  kgrow [mass_price hm]

/-- An active endpoint with its width exponent. -/
def Edge (k w : ℝ) (m a : K) (d : ℝ) : Prop :=
  a = 2 ∧ d = 2 * k ∨ a = 3 * ftn ∧ d = w + life ∧ m = ftn

variable {a : K}

theorem edge_cases (hr : R.Valid j) (hm : Mass m) (hx : x ∈ R.thru m) :
    x ∈ fieldSet m ∨ ∃ a d, Edge R.k R.w m a d ∧ rhoDisk x ∈ disc d a := by
  by_cases ht : x ∈ kTube
  · by_cases hm' : 3 * m ≤ rhoDisk x
    · exact .inl ⟨hx.1.1, hm', ht⟩
    · rcases hm with rfl | rfl
      · refine .inr ⟨_, _, .inr ⟨rfl, rfl, rfl⟩, ?_⟩
        zprice [hx.1.1, hx.1.2.resolve_left hm', w_nonneg hr]
      · exact (hm' (by rw [mul_zero]; exact hx.1.1.le)).elim
  · refine .inr ⟨_, _, .inl ⟨rfl, rfl⟩, ?_⟩
    rcases hx.2 with ⟨y, hy, h⟩
    rw [tube_radius] at ht hy
    have : High (2 * R.k) (rhoDisk x - rhoDisk y) := by
      zprice [space_high h, radius_diff x y]
    have hle : rhoDisk x - 2 ≤ rhoDisk x - rhoDisk y := sub_le_sub_left hy _
    zprice +sign [this, hle, sub_pos.mpr (not_le.mp ht)]

theorem edge_inside (hr : R.Valid j) (hm : Mass m) (he : Edge R.k R.w m a d) :
    0 ≤ d ∧ a ∈ Set.Icc (3 * m) 2 := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by zprice [k_nonneg hr], ends_le hm, le_rfl⟩
  · exact ⟨by zprice [w_nonneg hr], le_rfl, ends_le hm⟩

theorem edge_pos (hr : R.Valid j) (he : Edge R.k R.w m a d) (hp : ξ ∈ disc d a) :
    0 < ξ := by
  change High _ _ at hp
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · kgrow [hp, k_nonneg hr]
  · kgrow [hp, w_nonneg hr]

theorem edge_hol [ArcTheory] (hr : R.Valid j) (hm : Mass m) (hu : R.FieldOK m j v u)
    (he : Edge R.k R.w m a d) (θ t n) :
    Hol (fun r => u θ (line t n r)) (disc d a) := by
  have ha := line_field t n (edge_pos hr he (by zprice [] : a ∈ disc d a))
    (edge_inside hr hm he).2
  have hx := field_thru R m ha
  have hh : Hol (Function.uncurry u) (disc d θ ×ˢ disc d (line t n a)) := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact outer_germ hr hu hx.2 (fun h => by
        have p := spot_high hr h
        rw [line_radius t n two_pos] at p
        zprice [p]) θ
    · exact full_germ hr hu hx θ
  intro f hf hm
  exact hh ((Arc.const θ).pair (arc_line hf t n))
    fun _ hz => ⟨by change θ ∈ disc _ θ; zprice [], line_disc t n (hm hz)⟩

section
variable [ArcTheory] [KmanTheory]

theorem edge_through (hr : R.Valid j) (hm : Mass m) (he : Edge R.k R.w m a d) :
    Seeley.Through (Seeley.inwardIcc (3 * m) 2) (disc d a) (Set.Icc (3 * m) 2) :=
  let hp := edge_inside hr hm he
  (throughSet_Icc (ends_le hm) (by zprice [hp.1, mass_price hm])).through a hp.2

theorem extrap_price (hr : R.Valid j) (hm : Mass m) (hu : R.FieldOK m j v u)
    (θ) {q} (hp : ∀ x ∈ fieldSet m, Price q (u θ x))
    (hx : x ∈ R.thru m) : Price q (u θ x) := by
  rcases edge_cases hr hm hx with h|⟨a, d, he, h⟩
  · exact hp x h
  · rw [← line_self x]
    exact (edge_through hr hm he).price_of (edge_hol hr hm hu he θ _ _)
      (fun _ g => hp _ (line_field _ _ (edge_pos hr he g.1) g.2)) _ h

theorem extrap_eq (hr : R.Valid j) (hm : Mass m) {g h : KV 4 → A}
    (hg : ∀ a d, Edge R.k R.w m a d → ∀ t n, Hol (fun r => g (line t n r)) (disc d a))
    (hh : ∀ a d, Edge R.k R.w m a d → ∀ t n, Hol (fun r => h (line t n r)) (disc d a))
    (heq : Set.EqOn g h (fieldSet m)) : Set.EqOn g h (R.thru m) := by
  intro x hx
  rcases edge_cases hr hm hx with h|⟨a, d, he, h⟩
  · exact heq h
  · rw [← line_self x]
    exact (edge_through hr hm he).unique (hg a d he _ _) (hh a d he _ _)
      (fun _ p => heq (line_field _ _ (edge_pos hr he p.1) p.2)) h

theorem extrap_shift (hr : R.Valid j) (hm : Mass m) (hu : R.FieldOK m j v u)
    {θ φ : Phase} (τ : K)
    (heq : ∀ t z, ktx t z ∈ fieldSet m → u φ (ktx (t + τ) z) = u θ (ktx t z))
    (t z) (hx : ktx t z ∈ R.thru m) :
    u φ (ktx (t + τ) z) = u θ (ktx t z) := by
  have h : Set.EqOn (fun x => u φ (ktx (x 0 + τ) (space x))) (u θ) (R.thru m) := by
    refine extrap_eq hr hm ?_ (fun _ _ he => edge_hol hr hm hu he θ) ?_
    · intro a d he t n
      simp only [line, spatial, temporal]
      exact edge_hol hr hm hu he φ (t + τ) n
    · intro x hx
      simpa only [parts] using heq (x 0) (space x) (by rwa [parts])
  simpa only [spatial, temporal] using h hx

theorem deck_thru (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m) :
    DeckT u (R.thru m) :=
  fun θ => extrap_shift hr hm hu _ (hu.deck θ)

theorem per_thru (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m) :
    PerT u (R.thru m) where
  phase _ hx θ φ hφ :=
    extrap_eq hr hm (fun _ _ he => edge_hol hr hm hu he _)
      (fun _ _ he => edge_hol hr hm hu he _)
      (fun x hx => (closed_per hr hu).phase x hx θ φ hφ) hx
  time θ t z hx n hn :=
    extrap_shift hr hm hu _ (fun t z h => (closed_per hr hu).time θ t z h n hn) t z hx

theorem sync_thru (hu : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m)
    {a b r} (h : S.sync a b r) : AgreeT r (f a) (f b) (S.thru m) := by
  intro θ φ hθ
  have ha := (hs.sync h).left
  have hb := (hs.sync h).right
  exact extrap_eq (hs.range a ha) hm
    (fun _ _ he => edge_hol (hs.range a ha) hm (eval hu hs a ha) he θ)
    (fun _ _ he => edge_hol (hs.range b hb) hm (eval hu hs b hb) he φ)
    (agree_closed hu hs h hθ)

theorem extrap_arc (hr : R.Valid j) (hm : Mass m) {g : K → KV 4 → A}
    (hg : ∀ z ∈ delta, ∀ a d, Edge R.k R.w m a d →
      ∀ t n, Hol (fun r => g z (line t n r)) (disc d a))
    (ha : ∀ x ∈ fieldSet m, Arc (fun z => g z x)) (hx : x ∈ R.thru m) :
    Arc (fun z => g z x) := by
  rcases edge_cases hr hm hx with h|⟨a, d, he, h⟩
  · exact ha x h
  · rw [← line_self x]
    exact (edge_through hr hm he).arc_of (fun z hz => hg z hz a d he _ _)
      (fun _ p => ha _ (line_field _ _ (edge_pos hr he p.1) p.2)) _ h

theorem arc_thru (hr : R.Valid j) (hm : Mass m) {u : K → TField A}
    (hu : ∀ z ∈ delta, R.FieldOK m j v (u z))
    (ha : ∀ θ x, x ∈ fieldSet m → Arc (fun z => u z θ x))
    (θ x) (hx : x ∈ R.thru m) : Arc (fun z => u z θ x) :=
  extrap_arc hr hm (fun z hz _ _ he => edge_hol hr hm (hu z hz) he θ) (ha θ) hx

theorem reprice (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m)
    {q} (hp : ∀ θ x, x ∈ fieldSet m → Price q (u θ x)) : R.FieldOK m j q u :=
  { hu with
    price := hp
    mantle := { hu.mantle with
      price := fun _ hx => extrap_price hr hm hu 0 (hp 0) (spot_thru hr m hx) } }

theorem reprice_scope (hu : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m)
    {q} (hp : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price q (f a θ x)) :
    S.FieldOK m j q f :=
  ⟨{ hu.mantle with mantle := fun a ha =>
      (reprice (eval hu hs a ha) (hs.range a ha) hm (hp a ha)).mantle },
    { hu.crop with bulk := hu.crop.bulk.reprice (fun a ha θ _ =>
        crop_price (hs.range a ha) hm (hp a ha) θ) }⟩

end

/-! ## Joint lifting -/

variable {Z RZ : Type} [Reps Z RZ] {U : Set Z}

theorem lifts_point {t : Z → K} {x : Z → KV 3} (ht : LiftsOn t U) (hx : LiftsOn x U) :
    LiftsOn (fun a => ktx (t a) (x a)) U := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact hx.apply i

theorem lifts_space {x : Z → KV 4} (hx : LiftsOn x U) :
    LiftsOn (fun a => space (x a)) U :=
  .pi fun i => hx.apply i.succ

theorem lifts_krad {x : Z → KV 3} (hx : LiftsOn x U) :
    LiftsOn (fun a => krad (x a)) U := by
  simp only [krad_def, dotProduct]
  exact .sqrt (.sum fun i _ => (hx.apply i).mul (hx.apply i))

theorem lifts_radius {x : Z → KV 4} (hx : LiftsOn x U) :
    LiftsOn (fun a => rhoDisk (x a)) U :=
  .mul (.const _) (lifts_krad (lifts_space hx))

theorem lifts_b (hs : S.Valid j) {a : Z → X} {t : Z → K}
    (ha : LiftsOn a U) (hd : Set.MapsTo a U S.F.dom) (ht : LiftsOn t U) :
    LiftsOn (fun z => b (S.F.plan (a z)).s j (t z)) U :=
  .mul (.const _) (hs.family.joint.L.comp (ha.pair ht) hd)

theorem lifts_xRat (hs : S.Valid j) {a : Z → X} {x : Z → KV 4}
    (ha : LiftsOn a U) (hd : Set.MapsTo a U S.F.dom) (hx : LiftsOn x U) :
    LiftsOn (fun z => xRat (S.F.plan (a z)).s j (x z)) U :=
  (lifts_radius hx).div (lifts_b hs ha hd (hx.apply 0))
    fun _ hz => (b_pos (hs.range _ (hd hz)) _).ne'

section
variable [KmanTheory] [GenericTheory]

theorem bulk_joint_thick {F : Family X} (hk : 0 ≤ F.k) (hu : F.Bulk v f) :
    JointT f F.dom (kThick (2 * F.k) kTube) := by
  let g (p : (X × Phase) × KV 4) := f p.1.1 p.1.2 p.2
  have hg : LiftsOn g ((F.dom ×ˢ Set.univ) ×ˢ kThick (2 * F.k) kTube) := by
    refine (throughSet_tube (by zprice [hk])).liftsOn_param_of ?_ ?_
    · exact hu.joint.comp
        (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd))
        (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    · rintro ⟨a, θ⟩ ha x hx
      have h := (hu.bulk a ha.1).regularZ.hol (θ, x) ⟨trivial, hx⟩
      rw [kBall_prod] at h
      intro f hf hm
      exact h ((Arc.const θ).pair hf)
        fun _ hz => ⟨by change High _ (θ - θ); zprice [], hm hz⟩
  exact hg.comp (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) LiftsOn.id.snd.snd)
    (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem joint (hu : S.FieldOK m j v f) (hs : S.Valid j) :
    JointT f S.F.dom (S.thru m) := by
  let U : Set (X × Phase × KV 4) := S.F.dom ×ˢ (Set.univ ×ˢ S.thru m)
  have hx : LiftsOn (fun p => xRat (S.F.plan p.1).s j p.2.2) U :=
    lifts_xRat hs LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd.snd
  refine LiftsOn.glue₂ (.lt hx (.const 2)) (.lt (.const 1) hx)
    (fun _ _ => or_iff_not_imp_left.mpr fun h => lt_of_lt_of_le (by norm_num) (not_lt.mp h)) ?_ ?_
  · have hy {p} (hp : p ∈ U) (hq : xRat (S.F.plan p.1).s j p.2.2 < 2) :
        p.2.2 ∈ (S.range p.1).spot m j :=
      ⟨hp.2.2.1, (by zprice [] : Price 0 (2:K)).of_le (x_nonneg (hs.range _ hp.1) _) hq.le⟩
    refine (hu.mantle.joint.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.snd)
      (fun _ h => ⟨h.1.1, hy h.1 h.2⟩)).congr ?_
    exact fun _ h => ((hu.mantle.mantle _ h.1.1).neutral _ (hy h.1 h.2) _).symm
  · have hk : 0 ≤ S.F.k := by zprice [hs.family.lower]
    have hb := bulk_joint_thick (F := S.hot j) hk hu.crop.bulk
    refine (LiftsOn.mono hb (fun _ h => ⟨h.1.1, trivial, h.1.2.2.2⟩)).congr ?_
    exact fun _ h => crop_eq _ (mask_one h.2.le) _

theorem lifts (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m) :
    LiftsOn (Function.uncurry u) (Set.univ ×ˢ R.thru m) := by
  have h := joint (field_single hu hr hm 0) (valid_single hr Price.zero)
  exact h.comp (.pair (.const ()) .id) (fun _ hp => ⟨trivial, hp⟩)

theorem regularZ [ArcTheory] (hu : R.Full j v u) (hr : R.Valid j) :
    RegularZ (R.w + life) (Function.uncurry u) (Set.univ ×ˢ R.thru ftn) where
  lifts := by
    rw [kThick_prod]
    exact (lifts hu hr (.inl rfl)).mono (fun _ h => ⟨trivial, thick_full hr h.2⟩)
  hol p hp := by
    rw [kBall_prod]
    exact full_germ hr hu hp.2 p.1

end

/-! ## Comoving geometry

Under motions of the palette parameters, in the central spot we
follow the motion in time and also keep space points fixed in
the moving axes. One also gets arc dependence for small perturbations
of the space point, by the joint patch estimate.
-/

section

variable {Q : KMat 3 3}

theorem krad_rot (hQ : Qᵀ * Q = 1) (z) : krad (Q *ᵥ z) = krad z := by
  have h : ∀ v, Q *ᵥ z ⬝ᵥ v = z ⬝ᵥ Qᵀ *ᵥ v :=
    fun v => by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [krad_def, krad_def, h, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

theorem orth_t (hQ : Qᵀ * Q = 1) : Qᵀᵀ * Qᵀ = 1 := by
  rw [Matrix.transpose_transpose, mul_eq_one_comm]
  exact hQ

theorem invAction (hQ : Qᵀ * Q = 1) (z) : Q *ᵥ Qᵀ *ᵥ z = z := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hQ, Matrix.one_mulVec]

theorem radius_rot (hQ : Qᵀ * Q = 1) (t t') (z) :
    rhoDisk (ktx t' (Q *ᵥ z)) = rhoDisk (ktx t z) := by
  simp only [rhoDisk, spatial, krad_rot hQ]

theorem arc_tr {q : K → KMat 3 3} (hq : Arc q) : Arc (fun w => (q w)ᵀ) :=
  fun i j => hq j i

theorem arc_rot {q : K → KMat 3 3} (hq : Arc q) {z : K → KV 3} (hz : Arc z) :
    Arc (fun w => q w *ᵥ z w) := fun i =>
  Arc.sum (s := Finset.univ) (f := fun w j => q w i j * z w j) fun j _ => (hq i j).mul (hz j)

theorem spot_rot (hQ : Qᵀ * Q = 1) {z} (hx : ktx t z ∈ R.spot m j) :
    ktx t (Q *ᵥ z) ∈ R.spot m j :=
  spot_radius hx (radius_rot hQ t t z) rfl

end

structure Trip (S : Scope X) (j : ℝ) (a : K → X) (g : K → K → K) : Prop where
  valid : S.Valid j
  path : S.F.paths a g

namespace Trip

variable {i : K → X} {g : K → K → K} {z : K}

theorem mem (p : Trip S j i g) (hz : z ∈ delta) : i z ∈ S.F.dom :=
  p.valid.family.mapsTo p.path hz

theorem slide (p : Trip S j i g) : Strip.Slide (fun z => (S.F.plan (i z)).s) S.F.k g :=
  p.valid.family.slide p.path

theorem good (p : Trip S j i g) (hz : z ∈ delta) : (S.range (i z)).Valid j :=
  p.valid.range _ (p.mem hz)

theorem orth (p : Trip S j i g) (hz : z ∈ delta) : (S.Q (i z))ᵀ * S.Q (i z) = 1 :=
  (p.good hz).axes.1

theorem Q_price (p : Trip S j i g) (hz : z ∈ delta) : Price 0 (S.Q (i z)) :=
  axes_price (p.good hz)

theorem L_same (p : Trip S j i g) (hz : z ∈ delta) (t) :
    valZ ((S.F.plan (i z)).s.L (g z t)) = valZ ((S.F.plan (i 0)).s.L t) := by
  have h : Price 20 ((S.F.plan (i z)).s.L (g z t) / (S.F.plan (i 0)).s.L t - 1) :=
    p.slide.width t hz
  zprice [h]

theorem b_same (p : Trip S j i g) (hz : z ∈ delta) (t) :
    valZ (b (S.F.plan (i z)).s j (g z t)) = valZ (b (S.F.plan (i 0)).s j t) := by
  unfold b
  zprice [p.L_same hz t]

theorem x_same (p : Trip S j i g) (hz : z ∈ delta) (t) (y : KV 3) :
    valZ (xRat (S.F.plan (i z)).s j (ktx (g z t) y)) =
      valZ (xRat (S.F.plan (i 0)).s j (ktx t y)) := by
  simp only [xRat, rhoDisk, spatial, temporal]
  zprice [p.b_same hz t]

theorem spot (p : Trip S j i g) (hz : z ∈ delta) {y} (hx : ktx t y ∈ (S.range (i 0)).spot m j) :
    ktx (g z t) y ∈ (S.range (i z)).spot m j := by
  refine ⟨?_, (valZ_eq_valZ.mp (p.x_same hz t y) 0).mpr hx.2⟩
  simpa only [Range.pastScreen, Scope.range, Set.mem_ofPred, rhoDisk, spatial] using hx.1

/-- Compare a fixed exponent with the spatial resolution along the trip.
A simple common exponent 2 works in the wide case. -/
theorem focus (p : Trip S j i g) (hz : z ∈ delta) {x : KV 4}
    (hr : S.w ≤ r ∨ (2 ≤ r ∧ High 0 (yRat m S.T x))) :
    ∃ r' ≤ r, Focus (S.range (i z)) m x r' := by
  rcases hr with h|⟨h, hi⟩
  · exact ⟨_, h, .inl rfl⟩
  · have hp : (S.range (i z)).P.p ≤ 2 :=
      le_trans (p.good hz).plan.tier.2 (by norm_num)
    exact ⟨_, hp.trans h, .inr ⟨rfl, hi⟩⟩

theorem ear_turn (p : Trip S j i g) (hz : z ∈ delta) {y Y}
    (hy : Y ∈ earDisc r (ktx t y)) :
    S.Q (i z) *ᵥ Y ∈ earDisc r (ktx (g z t) (S.Q (i z) *ᵥ y)) := by
  change High _ _ at hy ⊢
  rw [spatial] at hy
  rw [radius_rot (p.orth hz) t, spatial, ← Matrix.mulVec_sub]
  zprice [hy, p.Q_price hz]

theorem arc_space [ArcTheory] (p : Trip S j i g) (hu : S.Mantle m j v f)
    {y} (hy : ktx t y ∈ (S.range (i 0)).spot m j)
    (hr : S.w ≤ r ∨ (2 ≤ r ∧ High 0 (yRat m S.T (ktx t y))))
    {Y : K → KV 3} (ha : Arc Y) (hm : Set.MapsTo Y delta (earDisc r (ktx t y))) :
    Arc (fun z => f (i z) 0 (ktx (g z t) (S.Q (i z) *ᵥ Y z))) := by
  refine arc_diag (fun z w => f (i z) 0 (ktx (g z t) (S.Q (i z) *ᵥ Y w))) ?_ ?_
  · intro z hz
    let x := ktx (g z t) (S.Q (i z) *ᵥ y)
    have hx := spot_rot (p.orth hz) (p.spot hz hy)
    have hr' : S.w ≤ r ∨ (2 ≤ r ∧ High 0 (yRat m S.T x)) := by
      unfold x
      rw [yRat, radius_rot (p.orth hz) t]
      exact hr
    obtain ⟨r', h, hf⟩ := p.focus hz hr'
    have hh := patch_space (hu.mantle _ (p.mem hz)) hx hf
    exact hh (arc_rot (.const _) ha) (fun _ hw => High.mono (p.ear_turn hz (hm hw)) h)
  · intro w hw
    apply hu.arc p.path t (Y w)
    obtain ⟨r', h, hf⟩ := p.focus zero_mem_delta hr
    exact (patch_spot (p.good zero_mem_delta) hy hf
      (patch_point (time_self _ _) (High.mono (hm hw) h))).1

theorem Q_near (p : Trip S j i g) (hz : z ∈ delta) :
    High 2 (S.Q (i z) - S.Q (i 0)) := by
  have h (w) (hw : w ∈ delta) : Price 20 (S.Q (i w) - 1) := (p.good hw).upright
  rw [← sub_sub_sub_cancel_right (S.Q (i z)) (S.Q (i 0)) 1]
  zprice [h z hz, h 0 zero_mem_delta]

theorem lab [ArcTheory] (p : Trip S j i g) (hu : S.Mantle m j v f)
    {y} (hy : ktx t y ∈ (S.range (i 0)).spot m j)
    (hw : High 0 (yRat m S.T (ktx t y)) ∨
      ∀ z ∈ delta, High S.w (S.Q (i z) - S.Q (i 0))) :
    Arc (fun z => f (i z) 0 (ktx (g z t) y)) := by
  let Y (z) := (S.Q (i z))ᵀ *ᵥ y
  have ha : Arc Y :=
    arc_rot (arc_tr (p.valid.axes.arc p.path)) (.const _)
  have hy' : ktx t (Y 0) ∈ (S.range (i 0)).spot m j :=
    spot_rot (orth_t (p.orth zero_mem_delta)) hy
  have e : rhoDisk (ktx t (Y 0)) = rhoDisk (ktx t y) :=
    radius_rot (orth_t (p.orth zero_mem_delta)) _ _ _
  obtain ⟨r, hr, hc⟩ : ∃ r, (S.w ≤ r ∨ 2 ≤ r ∧ High 0 (yRat m S.T (ktx t (Y 0)))) ∧
      ∀ z ∈ delta, High r (S.Q (i z) - S.Q (i 0)) := by
    rcases hw with h|h
    · exact ⟨2, .inr ⟨le_rfl, by rw [yRat, e]; exact h⟩, fun _ hz => p.Q_near hz⟩
    · exact ⟨_, .inl le_rfl, h⟩
  have hm : Set.MapsTo Y delta (earDisc r (ktx t (Y 0))) := by
    intro z hz
    change High _ _
    rw [e, spatial]
    have hr := radius_val (ktx t y)
    rw [spatial] at hr
    unfold Y
    rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    zprice [hc z hz, hr, hy.1.1]
  refine (p.arc_space hu hy' hr ha hm).congr fun z hz => ?_
  unfold Y
  dsimp only
  rw [invAction (p.orth hz)]

end Trip

/-- Ordinary pointwise arcs. Key case when varying parameters
but *not* rephasing. -/
theorem arc [ArcTheory] [KmanTheory]
    (hid : ∀ x ∈ kTube, Box.turnT id x = x)
    (hu : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m)
    {a} (hp : S.F.paths a (fun _ => id))
    (hw : m ≠ 0 → ∀ z ∈ delta, High S.w (S.Q (a z) - S.Q (a 0)))
    (θ x) (hx : x ∈ S.thru m) : Arc (fun z => f (a z) θ x) := by
  have p : Trip S j a (fun _ => id) := ⟨hs, hp⟩
  refine extrap_arc (R := S.range (a 0)) (p.good zero_mem_delta) hm
    (fun z hz _ _ he =>
      edge_hol (p.good hz) hm (eval hu hs _ (p.mem hz)) he θ) ?_ hx
  intro x hx
  obtain ⟨t, y, rfl⟩ : ∃ t y, x = ktx t y := ⟨_, _, (parts x).symm⟩
  by_cases h : ktx t y ∈ (S.range (a 0)).spot m j
  · have hi : High 0 (yRat m S.T (ktx t y)) ∨
        ∀ z ∈ delta, High S.w (S.Q (a z) - S.Q (a 0)) := by
      by_cases hz : m = 0
      · left; rw [hz, yRat, zero_mul, zero_div]; exact High.zero
      · exact .inr (hw hz)
    exact (p.lab hu.mantle h hi).congr fun z hz =>
      ((hu.mantle.mantle _ (p.mem hz)).neutral _ (p.spot hz h) _).symm
  · refine (hu.crop.bulk.arc (μ := a) (f := fun _ => id) hp θ _ hx.2.2).congr ?_
    intro z hz
    dsimp only
    rw [hid _ hx.2.2]
    exact crop_eq _ (mask_one (x_le (p.good hz) (field_thru _ _ hx).1
      (fun h' => h ⟨h'.1, (valZ_eq_valZ.mp (p.x_same hz t y) 0).mp h'.2⟩))) _

/-- On each annulus with positive inner radius there is a common
smoothness width, even though this need not stay bounded as
the radius goes to zero. -/
theorem front_soft [ArcTheory] [KmanTheory] [GenericTheory]
    (hu : R.Front j v u) (hr : R.Valid j) {b : K} (hb : 0 < b) :
    SmoothZ (Function.uncurry u) (Set.univ ×ˢ shell b 1) := by
  rcases exists_price b⁻¹ with ⟨p, hp⟩
  let d := max (2 * R.k) (R.w - p)
  have hd : 2 * R.k ≤ d := le_max_left _ _
  have hx : shell b 1 ⊆ R.thru 0 := by
    intro x h
    apply field_thru
    have hpos : 0 < rhoDisk x := mul_pos two_pos (hb.trans_le h.1)
    exact ⟨hpos, by rw [mul_zero]; exact hpos.le, tube_iff.mpr h.2⟩
  have hi : ∀ x ∈ shell b 1, Price (R.w - d) (rhoDisk x)⁻¹ := by
    intro x h
    unfold rhoDisk d
    kgrow [hb, hp, h.1]
  refine ⟨d, ?_, fun P h => ?_⟩
  · rw [kThick_prod]
    refine (lifts hu hr (.inr rfl)).mono ?_
    rintro _ ⟨_, x, h, hx'⟩
    exact ⟨trivial, thru_thick hr (hx h) hd (hi x h) hx'⟩
  · rw [kBall_prod]
    exact germ hr hu (hx h.2) hd (hi _ h.2) _

end HearWork

namespace Range.FieldOK

export HearWork (front_soft)

end Range.FieldOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
