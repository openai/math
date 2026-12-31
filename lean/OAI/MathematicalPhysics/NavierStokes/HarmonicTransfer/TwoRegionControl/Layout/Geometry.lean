module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TwoRegionControl.Layout

open Analysis.AsymptoticField Set Metric Return
open scoped FastCol

variable [Scale] [p : Params]

/-! ### Target -/

/-- The motors, with a stretching schedule. -/
structure Plan where
  unpack : Wind
  load : Wind
  approach : Wind
  depart : Wind
  pack : Wind
  step : 𝓡 → 𝓡

abbrev I : Set 𝓡 := Icc 0 1
abbrev price := fee 250

/-- A compact maneuver. -/
structure Maneuver (v : Wind) (L : ℝ) : Prop where
  motor : Motor v L L
  supp {t x} : v t x ≠ 0 → ‖x‖ ≤ wi 0.92

/-- Motion of the slabs for one maneuver. -/
structure Moves (v : Wind) (F : Fin 3 → Wind) : Prop where
  ni (i) : NearlyInternalOn (Function.uncurry (F i)) (I ×ˢ slab i)
  reg (i) (t) (ht : t ∈ I) : RegularOn (F i t) (slab i)
  traj (i) (s) (hs : s ∈ slab i) : CTraj v (fun t => F i t s) I
  loc (t) (ht : t ∈ I) (i) (s) (hs : s ∈ slab i) : ‖F i t s‖ ≤ wi 0.5

/-- Loading, from squeezed rooms to full stretch. -/
structure Loads (q : 𝓡) (v : Wind) (F : Fin 3 → Wind) : Prop extends Moves v F where
  start (i) (s) (hs : s ∈ slab i) : F i 0 s = loadAt (q ^ 4) i s
  finish (i) (s) (hs : s ∈ slab i) : F i 1 s = fullStretch (q ^ 4) s
  res (t) (ht : t ∈ I) : Resolution (q ^ 4) price 1 False (fun i => F i t)

/-- Packing before alignment. -/
structure Packs (q : 𝓡) (v : Wind) (F : Fin 3 → Wind) : Prop extends Moves v F where
  start (i) (s) (hs : s ∈ slab i) : F i 0 s = fullStretch (q ^ 4) s
  finish (i) (s) (hs : s ∈ slab i) : F i 1 s = seat q s
  res (t) (ht : t ∈ I) : ∃ δ,
    Resolution (q ^ 4) price δ False (fun i => F i t) ∧
    (t = 0 → δ = 1) ∧ (t = 1 → δ = ‖q‖⁻¹)

/-- Restore upon arrival, after alignment. -/
structure Unpacks (q : 𝓡) (v : Wind) (F : Fin 3 → Wind) : Prop extends Moves v F where
  start (i) (s) (hs : s ∈ slab i) : F i 0 s = Nscl • seat q s
  finish (i) (s) (hs : s ∈ slab i) : F i 1 s = unpackAt (q ^ 4) i s
  res (t) (ht : t ∈ I) : ∃ δ,
    Resolution (q ^ 4) price δ False (fun i => F i t) ∧ (t = 1 → δ = 1)

/-- Our local goal is to design a correct plan. -/
structure Correct (q : 𝓡) (p : Plan) : Prop where
  load : Maneuver p.load (e 183)
  unpack : Maneuver p.unpack (e 183)
  approach : Maneuver p.approach (e 211)
  depart : Maneuver p.depart (e 211)
  pack : Maneuver p.pack (e 183)
  depart_noncompression (t) (ht : t ∈ I) (x : AsymptoticVector3) :
    -((x 2) ^ 2) / 8 ≤ x 2 * p.depart t x 2
  pack_thin {t x} : p.pack t x ≠ 0 → ‖x 2‖ ≤ (e 194.5)⁻¹
  step_ni : NearlyInternalOn p.step I
  step_mono : MonotoneOn p.step I
  step_zero : p.step 0 = 1
  step_one : p.step 1 = q ^ 4
  approaches (x) (hx : x ∈ aperture (q ^ 4)) :
    CTraj p.approach (fun t => stretch (p.step (1 - t)) x) I
  departs (x) (hx : x ∈ aperture (q ^ 4)) :
    CTraj p.depart (fun t => stretch (p.step t) x) I
  loads : ∃ F, Loads q p.load F
  packs : ∃ F, Packs q p.pack F
  unpacks : ∃ F, Unpacks q p.unpack F

/-! ### Lanes

Ordered ranges in Y, staying in these lanes for the room shifts.
They will enable localization and slab gap estimates. -/

abbrev gateHi := depth 100.25
abbrev gateLo := depth 100.75

def lane (i : Fin 3) : Set 𝓡 :=
  ![Ici gateHi, Iic (-gateHi), Icc (-gateLo) gateLo] i

section

lemma convex_lane (i) : Convex 𝓡 (lane i) := by
  fin_cases i
  · exact convex_Ici _
  · exact convex_Iic _
  · exact convex_Icc _ _

lemma gateLo_pos : 0 < gateLo := cpowN_pos _

lemma gateHi_pos : 0 < gateHi := cpowN_pos _

lemma lane_rest_hi {i x} (hne : i ≠ 0) (hx : x ∈ lane i) : x ≤ gateLo := by
  fin_cases i
  · exact (hne rfl).elim
  · exact le_trans hx ((neg_lt_zero.mpr gateHi_pos).trans gateLo_pos).le
  · exact hx.2

lemma lane_rest_lo {i x} (hne : i ≠ 1) (hx : x ∈ lane i) : -gateLo ≤ x := by
  fin_cases i
  · exact ((neg_lt_zero.mpr gateLo_pos).trans gateHi_pos).le.trans hx
  · exact (hne rfl).elim
  · exact hx.1

variable [FarApart]

lemma gateLo_lt_gateHi : gateLo < gateHi :=
  col_lt gateHi_pos.le (by trop)

lemma axis_lane (i) : axis i 2 ∈ lane i := by
  have h : gateHi ≤ depth 0.05 :=
    (col_lt (cpowN_pos _).le (by trop)).le
  fin_cases i
  · exact h
  · exact neg_le_neg h
  · exact ⟨(neg_lt_zero.mpr gateLo_pos).le, gateLo_pos.le⟩

lemma slab_lane {i s} (h : s ∈ slab i) : s 2 ∈ lane i := by
  have hs := mem_slab.mp h
  fin_cases i
  · exact (col_lt (hs.pos rfl).le (by trop [hs.depth_ge (by decide)])).le
  · have hb : gateHi < -(s 2) :=
      col_lt (neg_nonneg.mpr (hs.neg rfl).le) (by trop [hs.depth_ge (by decide)])
    exact le_neg.mpr hb.le
  · exact abs_le.mp (col_abs_lt gateLo_pos.le (by trop [hs.backup rfl])).le

lemma lane_gap {i j x y} (hne : i ≠ j) (hx : x ∈ lane i) (hy : y ∈ lane j) :
    ‖gateHi‖ ≤ ‖x - y‖ := by
  have cost : ‖gateHi‖ ≤ ‖gateHi - gateLo‖ := by trop
  have upper {x j y} (hx : x ∈ lane 0) (hne : j ≠ 0) (hy : y ∈ lane j) :
      ‖gateHi‖ ≤ ‖x - y‖ :=
    cost.trans (norm_mono (sub_nonneg.mpr gateLo_lt_gateHi.le)
      (sub_le_sub hx (lane_rest_hi hne hy)))
  have lower {x j y} (hx : x ∈ lane 1) (hne : j ≠ 1) (hy : y ∈ lane j) :
      ‖gateHi‖ ≤ ‖y - x‖ := by
    refine cost.trans (norm_mono (sub_nonneg.mpr gateLo_lt_gateHi.le) ?_)
    rw [← neg_sub_neg]
    exact sub_le_sub (lane_rest_lo hne hy) hx
  fin_cases i
  · exact upper hx hne.symm hy
  · rw [norm_sub_rev]; exact lower hx hne.symm hy
  fin_cases j
  · rw [norm_sub_rev]; exact upper hy hne hx
  · exact lower hy hne hx
  · exact (hne rfl).elim

private lemma z_gap_left {j x y} (hne : j ≠ 2) (hx : x ∈ slab 2) (hy : y ∈ slab j) :
    wi 0.97 ≤ ‖x 1 - y 1‖ := by
  have h : axis j 1 = 0 := by fin_cases j <;> first | rfl | exact (hne rfl).elim
  have a : ‖x 1 - width 0.97‖ ≤ wi 0.998 := (mem_slab.mp hx).z
  have b := (mem_slab.mp hy).z
  rw [h, sub_zero] at b
  trop [a, b]

private lemma z_gap {i j x y} (hne : i ≠ j) (hx : x ∈ slab i) (hy : y ∈ slab j)
    (hb : i = 2 ∨ j = 2) : wi 0.97 ≤ ‖x 1 - y 1‖ := by
  rcases hb with rfl | rfl
  · exact z_gap_left hne.symm hx hy
  · rw [norm_sub_rev]; exact z_gap_left hne hy hx

end

/-! ### Individual-slab estimates from diagonal coefficients -/

private structure Diagonal (F : AsymptoticVector3 → AsymptoticVector3)
    (Q : 𝓡) (δ : ℝ) (d : AsymptoticVector3) : Prop where
  sub (x y j) : F x j - F y j = d j * (x j - y j)
  upper (j) : ‖d j‖ ≤ δ
  lower (j) : 1 ≤ ‖Q‖ * ‖d j‖

section

variable [FarApart] {F : AsymptoticVector3 → AsymptoticVector3}
  {Q : 𝓡} {δ : ℝ} {d : AsymptoticVector3}

private lemma Diagonal.co (h : Diagonal F Q δ d) (x y) :
    ‖x - y‖ ≤ price * ‖Q‖ * ‖F x - F y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by trop)]
  intro j
  have u := norm_le_pi_norm (F x - F y) j
  rw [Pi.sub_apply, h.sub] at u
  rw [Pi.sub_apply]
  trop [u, h.lower j]

private lemma Diagonal.jet (h : Diagonal F Q δ d) {i x} (hx : x ∈ slab i) :
    JetBound (closedBall 0 price⁻¹) (fun y => F y - F x) x (price * δ) := by
  have hx' : ‖x‖ ≤ 1 := (mem_slab.mp hx).norm.trans (by trop)
  have hv : JetBound (closedBall 0 price⁻¹) (fun y => y) x 1 := by
    apply JetBound.id hx'
    exact fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (by trop)
  refine JetBound.pi (by trop [h.upper 0]) ?_
  intro j
  simp only [Pi.sub_apply, h.sub]
  exact ((JetBound.const _).mul ((hv.apply j).sub (.const _))).mono
    (by trop [h.upper j, (norm_le_pi_norm x j).trans hx'])

private lemma Diagonal.y_gap (h : Diagonal F Q δ d)
    {i j x y} (hne : i ≠ j) (hx : x ∈ slab i) (hy : y ∈ slab j) :
    ‖d 2‖ ≤ price * ‖F x - F y‖ := by
  have u := norm_le_pi_norm (F x - F y) 2
  rw [Pi.sub_apply, h.sub] at u
  trop [u, lane_gap hne (slab_lane hx) (slab_lane hy)]

end

/-! ### Geometry during approach and departure -/

lemma stretch_res [FarApart] {Q k} (hk : k ∈ Icc 1 Q) :
    Resolution Q price 1 True (fun _ => stretch k ∘ aim Q) := by
  have h₁ := norm_mono zero_le_one hk.1
  have h₂ := norm_mono (zero_le_one.trans hk.1) hk.2
  have d : Diagonal (stretch k ∘ aim Q) Q 1
      ![k⁻¹, 1, k * Q⁻¹] := by
    constructor
    · intro x y j
      fin_cases j <;> simp [stretch, aim, mul_sub, mul_assoc]
    · intro j
      fin_cases j <;> simp <;> trop
    · intro j
      fin_cases j <;> simp <;> trop
  refine ⟨⟨by trop, le_rfl⟩, fun _ _ => d.jet, fun _ _ _ _ _ => d.co .., ?_, ?_⟩
  · intro i j hne x y hx hy
    exact le_trans (by trop [d.lower 2]) (d.y_gap hne hx hy)
  · intro i j hne x y hx hy hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ 1) (by trop))
    change 1 ≤ price * ‖x 1 - y 1‖
    trop [z_gap hne hx hy (hb trivial)]

/-! ### The squeeze motions

These go between a reference position and a seat, or between
a reference position and a room. The scale factor `a` allows the
same description for departure and arrival. -/

/-- Reference position: the full-stretch layout with X scaled
by the cube of the scale factor. -/
def base (q a : 𝓡) (s : AsymptoticVector3) : AsymptoticVector3 :=
  ![a ^ 3 / q ^ 4 * s 0, s 1, s 2]

/-- Saddle trajectory for the layout with pivot `c`.
`r` will go from one to some factor, or vice versa. -/
def orbit (q a : 𝓡) (c : AsymptoticVector3) (r : 𝓡) (s : AsymptoticVector3) : AsymptoticVector3 :=
  c + squeeze r (base q a s - c)

/-- Final ratio for the room maneuver (seat maneuver uses `q/a`). -/
abbrev finalRatio (a : 𝓡) : 𝓡 := Nscl ^ 3 / a

/-- Pivot to use for room maneuver. -/
def pivot (a : 𝓡) (i : Fin 3) : AsymptoticVector3 :=
  ![hub i 0 / (1 - finalRatio a ^ 2), axis i 1, axis i 2]

structure Mode (q a : 𝓡) : Prop where
  pull : Pull q
  lo : 1 ≤ a
  hi : a ≤ Nscl

omit p in
lemma base_one (q s) : base q 1 s = fullStretch (q ^ 4) s := by
  simp [base, fullStretch]

omit p in
lemma orbit_one (q a c s) : orbit q a c 1 s = base q a s := by
  ext i
  fin_cases i <;> simp [orbit, squeeze]

lemma room_lane [FarApart] {i s} (hs : s ∈ slab i) (q a) {r} (hr : 1 ≤ r) :
    orbit q a (pivot a i) r s 2 ∈ lane i := by
  change axis i 2 + r⁻¹ * (s 2 - axis i 2) ∈ lane i
  rw [show axis i 2 + r⁻¹ * (s 2 - axis i 2) =
    (1 - r⁻¹) * axis i 2 + r⁻¹ * s 2 by ring]
  exact convex_lane i (axis_lane i) (slab_lane hs)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr))
    (inv_nonneg.mpr (zero_le_one.trans hr))
    (sub_add_cancel ..)

lemma seat_small [FarApart] {q} (h : Pull q) {i s} (hs : s ∈ slab i) :
    ‖seat q s‖ ≤ (fee 319)⁻¹ := by
  have u (j) := (norm_le_pi_norm s j).trans (mem_slab.mp hs).norm
  apply norm_le_triplet
  · change ‖q ^ 2 * ((q ^ 4)⁻¹ * s 0)‖ ≤ _
    trop [u 0, h.big]
  · change ‖q⁻¹ * s 1‖ ≤ _
    trop [u 1, h.big]
  · change ‖q⁻¹ * s 2‖ ≤ _
    trop [u 2, h.big]

omit p in
private lemma one_le_Nscl : 1 ≤ Nscl :=
  (col_lt (cpowN_pos _).le (by trop)).le

lemma mode_depart {q} (h : Pull q) : Mode q 1 := ⟨h, le_rfl, one_le_Nscl⟩

lemma mode_arrive {q} (h : Pull q) : Mode q Nscl := ⟨h, one_le_Nscl, le_rfl⟩

namespace Mode

variable {q a : 𝓡} (h : Mode q a)
include h

lemma pos : 0 < a := zero_lt_one.trans_le h.lo

private lemma norm_a : 1 ≤ ‖a‖ ∧ ‖a‖ ≤ ‖Nscl‖ :=
  ⟨by simpa using norm_mono zero_le_one h.lo, norm_mono h.pos.le h.hi⟩

private lemma x_scale (x k : 𝓡) :
    (k * a⁻¹) ^ 2 * (a ^ 3 * x) = a * (k ^ 2 * x) := by
  have ha := h.pos.ne'
  field_simp

lemma seat_end (s) : orbit q a 0 (q / a) s = a • seat q s := by
  rw [orbit, sub_zero, zero_add]
  ext j
  fin_cases j <;> simp [squeeze, base, seat, fullStretch, div_eq_mul_inv, mul_assoc]
  exact h.x_scale ..

lemma le_room : 1 ≤ finalRatio a :=
  (le_div_iff₀ h.pos).mpr (by
    rw [one_mul]
    exact (col_lt (pow_nonneg (cpowN_pos _).le _) (by trop [h.norm_a])).le)

lemma denom_ne : 1 - finalRatio a ^ 2 ≠ 0 :=
  norm_pos_iff.mp (by trop [h.norm_a])

lemma room_end (i s) :
    orbit q a (pivot a i) (finalRatio a) s = hub i + a • content (q ^ 4) i s := by
  ext j
  have shift (x y : 𝓡) :
      x / (1 - finalRatio a ^ 2) +
        finalRatio a ^ 2 * (y - x / (1 - finalRatio a ^ 2)) =
      x + finalRatio a ^ 2 * y := by
    linear_combination div_mul_cancel₀ x h.denom_ne
  fin_cases j
  · simp [orbit, squeeze, base, pivot, content, axis_x, fullStretch, shift]
    simpa [finalRatio, div_eq_mul_inv, mul_assoc] using h.x_scale ((q ^ 4)⁻¹ * s 0) (Nscl ^ 3)
  all_goals simp [orbit, squeeze, base, pivot, content, hub, fullStretch,
    finalRatio, div_eq_mul_inv, mul_assoc]

variable [FarApart]

lemma room_le_seat : finalRatio a ≤ q / a :=
  div_le_div_of_nonneg_right
    (col_lt h.pull.pos.le (by trop [h.pull.big])).le h.pos.le

lemma le_seat : 1 ≤ q / a := h.le_room.trans h.room_le_seat

private lemma pivot_x (i) :
    ‖finalRatio a‖ ^ 2 * ‖pivot a i 0‖ ≤ wi 0.96 := by
  change _ * ‖hub i 0 / (1 - finalRatio a ^ 2)‖ ≤ _
  trop [(norm_le_pi_norm _ 0).trans (norm_hub i), h.norm_a]

lemma norm_pivot (i) : ‖pivot a i‖ ≤ wi 0.96 := by
  have b (j) : ‖axis i j‖ ≤ wi 0.96 :=
    (norm_le_pi_norm _ _).trans ((norm_axis i).trans (by trop))
  exact norm_le_triplet (by trop [h.pivot_x i, h.norm_a]) (b 1) (b 2)

variable {r : 𝓡}

private lemma coeff (hr : r ∈ Icc 1 (q / a)) :
    ‖r ^ 2 * (a ^ 3 / q ^ 4)‖ ≤ ‖r‖⁻¹ := by
  trop [norm_mono zero_le_one hr.1, norm_mono (zero_le_one.trans hr.1) hr.2, h.pull.big]

private lemma loc (hr : r ∈ Icc 1 (q / a)) {c} (hc : ‖c‖ ≤ wi 0.96)
    (hx : ‖r‖ ^ 2 * ‖c 0‖ ≤ wi 0.96) {i s} (hs : s ∈ slab i) :
    ‖orbit q a c r s‖ ≤ wi 0.96 := by
  have f (j) := (norm_le_pi_norm _ j).trans (mem_slab.mp hs).norm
  have g (j) := (norm_le_pi_norm _ j).trans hc
  have nr := norm_mono zero_le_one hr.1
  have last (j) : ‖c j + r⁻¹ * (s j - c j)‖ ≤ wi 0.96 := by trop [f j, g j, nr]
  refine norm_le_triplet ?_ (last 1) (last 2)
  change ‖c 0 + r ^ 2 * (a ^ 3 / q ^ 4 * s 0 - c 0)‖ ≤ _
  trop [h.coeff hr, f 0, g 0, hx, nr]

lemma seat_loc (hr : r ∈ Icc 1 (q / a)) {i s} (hs : s ∈ slab i) :
    ‖orbit q a 0 r s‖ ≤ wi 0.96 :=
  h.loc hr (by trop) (by rw [Pi.zero_apply]; trop) hs

lemma room_loc (hr : r ∈ Icc 1 (finalRatio a)) {i s} (hs : s ∈ slab i) :
    ‖orbit q a (pivot a i) r s‖ ≤ wi 0.96 := by
  refine h.loc ⟨hr.1, hr.2.trans h.room_le_seat⟩ (h.norm_pivot i) ?_ hs
  trop [h.pivot_x i, norm_mono (zero_le_one.trans hr.1) hr.2]

private lemma ratio (hr : r ∈ Icc 1 (q / a)) :
    ‖r‖⁻¹ ∈ Icc (‖q ^ 4‖⁻¹) 1 := by
  have lo := norm_mono zero_le_one hr.1
  exact ⟨by trop [lo, norm_mono (zero_le_one.trans hr.1) hr.2, h.pull.big, h.norm_a],
    by trop [lo]⟩

private lemma diagonal (hr : r ∈ Icc 1 (q / a)) (c) :
    Diagonal (orbit q a c r) (q ^ 4) ‖r‖⁻¹
      ![r ^ 2 * (a ^ 3 / q ^ 4), r⁻¹, r⁻¹] := by
  constructor
  · intro x y j
    fin_cases j <;> simp [orbit, squeeze, base, mul_sub, mul_assoc]
  · intro j
    fin_cases j
    · exact h.coeff hr
    · exact (norm_inv r).le
    · exact (norm_inv r).le
  · intro j
    have b : 1 ≤ ‖q ^ 4‖ * ‖r⁻¹‖ := by trop [(h.ratio hr).1, h.pull.big]
    fin_cases j
    · change 1 ≤ _ * ‖r ^ 2 * (a ^ 3 / q ^ 4)‖
      trop [norm_mono zero_le_one hr.1, h.norm_a, h.pull.big]
    · exact b
    · exact b

lemma seat_res (hr : r ∈ Icc 1 (q / a)) :
    Resolution (q ^ 4) price ‖r‖⁻¹ False (fun _ => orbit q a 0 r) := by
  have d := h.diagonal hr 0
  refine ⟨h.ratio hr, fun _ _ => d.jet, fun _ _ _ _ _ => d.co .., ?_, ?_⟩
  · intro i j hne x y hx hy
    exact (h.ratio hr).1.trans ((norm_inv r).ge.trans (d.y_gap hne hx hy))
  · intro i j hne x y hx hy _
    exact (norm_inv r).ge.trans (d.y_gap hne hx hy)

lemma room_res (hr : r ∈ Icc 1 (finalRatio a)) :
    Resolution (q ^ 4) price 1 False (fun i => orbit q a (pivot a i) r) := by
  have hr' : r ∈ Icc 1 (q / a) := ⟨hr.1, hr.2.trans h.room_le_seat⟩
  have d (i) := h.diagonal hr' (pivot a i)
  have gap {i j x y} (hne : i ≠ j) (hx : x ∈ slab i) (hy : y ∈ slab j) :
      1 ≤ price * ‖orbit q a (pivot a i) r x - orbit q a (pivot a j) r y‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ 2) (by trop))
    rw [Pi.sub_apply]
    trop [lane_gap hne (room_lane hx q a hr.1) (room_lane hy q a hr.1)]
  have u := h.ratio hr'
  exact ⟨⟨u.1.trans u.2, le_rfl⟩, fun i _ hx => ((d i).jet hx).mono (by trop [u.2]),
    fun i _ _ _ _ => (d i).co ..,
    fun hne _ _ hx hy => (u.1.trans u.2).trans (gap hne hx hy),
    fun hne _ _ hx hy _ => gap hne hx hy⟩

end Mode

lemma seat_y {i s} (hs : s ∈ slab i) (q a) {r} (hr : 1 ≤ r) :
    ‖orbit q a 0 r s 2‖ ≤ ‖depth 0.1‖ := by
  change ‖0 + r⁻¹ * (s 2 - 0)‖ ≤ _
  trop [(mem_slab.mp hs).depth_le, norm_mono zero_le_one hr]

end HarmonicTransfer.TwoRegionControl.Layout

end

end OAI.MathematicalPhysics.NavierStokes
