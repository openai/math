module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Longitude on the sphere over K

Reads/algebra/local coordinates and Price estimates, primarily near the
equator.

For qpackwall, qecho, etc.; `KS2.longitude φ z` uses the height z
(sine latitude), clamped into [−1,1], and equatorial angle φ. Its
local inverse for φ is `KS2.azimuth`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc
variable [Zoom]

namespace KS2
open scoped KArith

/-! ## Formulas -/

open ZoomCalc.K

private lemma lon_read {φ z : K} {x y : Hy ℝ} (hx : Reads φ x) (hy : Reads z y) :
    Reads (arr3 (K.sqrt (1-z^2) * K.cos φ) (K.sqrt (1-z^2) * K.sin φ)
      (min 1 (max (-1) z))) (S2.longitude x y).1 :=
  let h := (Reads.one.sub (hy.pow 2)).sqrt
  (h.mul hx.cos).arr3 (h.mul hx.sin) (Reads.one.min (Reads.one.neg.max hy))

lemma longitude_val' (φ z : K) :
    (longitude φ z).1 = arr3 (K.sqrt (1-z^2) * K.cos φ) (K.sqrt (1-z^2) * K.sin φ)
      (min 1 (max (-1) z)) :=
  (KSph.reads_val_of _).uniq (lon_read (.rep φ) (.rep z))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.longitude {φ z : K} {x y : Hy ℝ}
    (hx : Reads φ x) (hy : Reads z y) :
    Reads (longitude φ z) (S2.longitude x y) := by
  rw [KSph.reads_iff, longitude_val']
  exact lon_read hx hy

lemma longitude_val (φ z : K) (hz : |z| ≤ 1) :
    (longitude φ z).1 =
      arr3 (K.sqrt (1-z^2) * K.cos φ) (K.sqrt (1-z^2) * K.sin φ) z := by
  rw [longitude_val', max_eq_right (abs_le.mp hz).1, min_eq_right (abs_le.mp hz).2]

variable {φ θ z m : K}

lemma longitude_z (φ : K) (hz : |z| ≤ 1) : (longitude φ z).1 2 = z := by
  rw [longitude_val _ _ hz, arr3_2]

lemma longitude_int (φ z : K) (hm : IntK m) :
    longitude (φ + m*(2*pi)) z = longitude φ z :=
  Subtype.ext (by rw [longitude_val', longitude_val',
    cos_add_int_mul_two_pi _ hm, sin_add_int_mul_two_pi _ hm])

lemma longitude_neg (φ z : K) : longitude (φ+pi) (-z) = -longitude φ z := by
  apply Subtype.ext
  change _ = - (longitude φ z).1
  rw [longitude_val', longitude_val', cos_add_pi, sin_add_pi, neg_sq]
  ext i
  fin_cases i
  · exact mul_neg ..
  · exact mul_neg ..
  · change min 1 (max (-1) (-z)) = -min 1 (max (-1) z)
    rw [← max_neg_neg, ← min_neg_neg,neg_neg,min_max_distrib_left,min_eq_right (by karith)]

/-- Transverse coordinate toward φ. -/
@[expose] def fore (φ : K) (n : Fin 3 → K) : K :=
  n 0 * K.cos φ + n 1 * K.sin φ

/-- Transverse coordinate toward φ+π/2. -/
@[expose] def east (φ : K) (n : Fin 3 → K) : K :=
  n 1 * K.cos φ - n 0 * K.sin φ

lemma fore_longitude (φ θ z : K) :
    fore φ (longitude θ z).1 = K.sqrt (1-z^2) * K.cos (θ-φ) := by
  rw [fore,longitude_val',arr3_0,arr3_1,K.cos_sub]; karith

lemma east_longitude (φ θ z : K) :
    east φ (longitude θ z).1 = K.sqrt (1-z^2) * K.sin (θ-φ) := by
  rw [east,longitude_val',arr3_0,arr3_1,K.sin_sub]; karith

@[simp] lemma fore_lon (φ z : K) : fore φ (longitude φ z).1 = K.sqrt (1-z^2) := by
  rw [fore_longitude,sub_self,cos_zero,mul_one]

@[simp] lemma east_lon (φ z : K) : east φ (longitude φ z).1 = 0 := by
  rw [east_longitude,sub_self,sin_zero,mul_zero]

lemma fore_east_sq (φ : K) (n : KS2) :
    fore φ n.1 ^ 2 + east φ n.1 ^ 2 = 1-n.1 2 ^ 2 := by
  have h : n.1 ⬝ᵥ n.1 = 1 := n.2
  rw [dotProduct, Fin.sum_univ_three] at h
  rw [fore,east]
  karith [sin_sq_add_cos_sq φ * ((n.1 0)^2 + (n.1 1)^2), h]

lemma fore_cos_sub_east_sin (φ : K) (n : Fin 3 → K) :
    fore φ n * K.cos φ - east φ n * K.sin φ = n 0 := by
  rw [fore, east]
  karith [sin_sq_add_cos_sq φ * (n 0)]

lemma fore_sin_add_east_cos (φ : K) (n : Fin 3 → K) :
    fore φ n * K.sin φ + east φ n * K.cos φ = n 1 := by
  rw [fore, east]
  karith [sin_sq_add_cos_sq φ * (n 1)]

lemma ext_fore_east {n n' : KS2}
    (hx : fore φ n.1 = fore φ n'.1) (hy : east φ n.1 = east φ n'.1)
    (hz : n.1 2 = n'.1 2) : n = n' := by
  have h₀ : n.1 0 = n'.1 0 := by
    rw [← fore_cos_sub_east_sin φ n.1,hx,hy,fore_cos_sub_east_sin]
  have h₁ : n.1 1 = n'.1 1 := by
    rw [← fore_sin_add_east_cos φ n.1,hx,hy,fore_sin_add_east_cos]
  apply Subtype.ext; ext i; fin_cases i <;> assumption

lemma round_pos (hz : |z| < 1) : 0 < K.sqrt (1-z^2) :=
  K.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr hz))

lemma longitude_eq_iff (hz : |z| < 1) :
    longitude θ z = longitude φ z ↔ ∃ m, IntK m ∧ θ = φ + m*(2*pi) := by
  constructor
  · intro h
    have : K.cos (θ-φ) = 1 :=
      mul_left_cancel₀ (round_pos hz).ne' (by rw [← fore_longitude, h, fore_lon, mul_one])
    obtain ⟨m, hm, he⟩ := K.cos_eq_one_iff.mp this
    exact ⟨m,hm,by karith [he]⟩
  · rintro ⟨m,hm,rfl⟩; exact longitude_int _ _ hm

lemma eq_of_longitude_eq (hz : |z| < 1) (h : longitude θ z = longitude φ z)
    (hs : |θ-φ| ≤ pi) : θ = φ := by
  have hc : K.cos (θ-φ) = 1 :=
    mul_left_cancel₀ (round_pos hz).ne' (by rw [← fore_longitude,h,fore_lon,mul_one])
  have he : K.cos |θ-φ| = K.cos 0 := by
    rcases abs_choice (θ-φ) with ha | ha
    · rw [ha,hc,cos_zero]
    · rw [ha,K.cos_neg,hc,cos_zero]
  exact sub_eq_zero.mp (abs_eq_zero.mp (K.injOn_cos ⟨abs_nonneg _,hs⟩ zero_mem_Icc he))

/-! ## Local inverse -/

/-- Local azimuth, centered at φ. Intended where the input
vector faces forward. -/
@[expose] def azimuth (φ : K) (n : Fin 3 → K) : K :=
  φ + K.of (Real.arctan (rep (east φ n / fore φ n)))

omit [Zoom] in
private lemma atan_im (t : ℝ) :
    |Real.arctan t| ≤ Real.pi / 2 ∧
      Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) :=
  ⟨abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le,(Real.arctan_lt_pi_div_two t).le⟩,
    (div_eq_iff (Real.cos_arctan_pos t).ne').mp
      (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])⟩

private lemma azimuth_spec (φ : K) (n : Fin 3 → K) :
    |azimuth φ n - φ| ≤ pi/2 ∧ 0 ≤ K.cos (azimuth φ n - φ) ∧
      K.sin (azimuth φ n - φ) = east φ n / fore φ n * K.cos (azimuth φ n - φ) := by
  let t := east φ n / fore φ n
  have h : Moderate (Real.arctan (rep t)) :=
    (Moderate.const (Real.pi / 2)).of_bound (.of_abs_le
      (.of_forall ((atan_im _).1.trans (le_abs_self _))))
  rw [azimuth, add_sub_cancel_left]
  exact ⟨h.reads.abs.le (Reads.pi_const.div (.ofNat 2) two_ne_zero)
    (.of_forall (atan_im _).1),
    h.reads.cos.nonneg (.of_forall (Real.cos_arctan_pos _).le),
    h.reads.sin.eq ((Reads.rep t).mul h.reads.cos) (.of_forall (atan_im _).2)⟩

lemma abs_azimuth_sub_le (φ : K) (n : Fin 3 → K) :
    |azimuth φ n - φ| ≤ pi/2 := (azimuth_spec φ n).1

private lemma rescale_angle {r c s x y : K} (hr : 0 ≤ r)
    (hs : r^2 = x^2 + y^2) (hu : s^2+c^2=1) (hc : 0 ≤ c) (hx : 0 < x)
    (he : s = y/x*c) : r*c=x ∧ r*s=y := by
  have h : x*s=y*c := by rw [he,← mul_assoc,mul_div_cancel₀ _ hx.ne']
  have he₁ : r*c=x := (sq_eq_sq₀ (mul_nonneg hr hc) hx.le).mp (by
    karith [hs * (c^2), hu * (x^2), h * (x*s+y*c)])
  exact ⟨he₁, mul_left_cancel₀ hx.ne' (by karith [he₁ * y, h * r])⟩

lemma longitude_azimuth (n : KS2) (hn : 0 < fore φ n.1) :
    longitude (azimuth φ n.1) (n.1 2) = n := by
  have hz := KSph.abs_le_one n 2
  have hs : K.sqrt (1 - n.1 2 ^ 2) ^ 2 = _ :=
    (K.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hz))).trans
      (fore_east_sq φ n).symm
  obtain ⟨_,hc,he⟩ := azimuth_spec φ n.1
  obtain ⟨hx,hy⟩ := rescale_angle (K.sqrt_nonneg _) hs (sin_sq_add_cos_sq _) hc hn he
  exact ext_fore_east ((fore_longitude ..).trans hx) ((east_longitude ..).trans hy)
    (longitude_z _ hz)

lemma azimuth_longitude (hz : |z| < 1) (hs : |θ-φ| < pi/2) :
    azimuth φ (longitude θ z).1 = θ := by
  have hc : 0 < K.cos (θ-φ) := by
    have hh := abs_lt.mp hs
    rw [← sin_add_pi_div_two]
    exact sin_pos_of_pos_of_lt_pi (by karith [hh.1]) (by karith [hh.2])
  have hx : 0 < fore φ (longitude θ z).1 := by
    rw [fore_longitude]
    exact mul_pos (round_pos hz) hc
  have h := longitude_azimuth _ hx
  rw [longitude_z _ hz.le] at h
  refine eq_of_longitude_eq hz h ?_
  have ha := abs_le.mp (abs_azimuth_sub_le φ (longitude θ z).1)
  exact abs_le.mpr ⟨by karith [ha.1,(abs_lt.mp hs).2], by karith [ha.2,(abs_lt.mp hs).1]⟩

lemma exists_longitude (n : KS2) :
    ∃ φ : K, longitude φ (n.1 2) = n := by
  by_cases hn : ∃ φ, 0 < fore φ n.1
  · obtain ⟨φ,hφ⟩ := hn
    exact ⟨_, longitude_azimuth _ hφ⟩
  have hx : ∀ φ, fore φ n.1 = 0 := by
    push Not at hn
    intro φ
    have h := hn φ
    have h' := hn (φ+pi)
    unfold fore at *
    rw [cos_add_pi,sin_add_pi] at h'
    karith [h,h']
  have hy : east 0 n.1 = 0 := by
    have h := hx (0+pi/2)
    rw [fore,cos_add_pi_div_two,sin_add_pi_div_two] at h
    rw [east]; karith [h]

  refine ⟨0,ext_fore_east (φ := 0) ?_ ((east_lon ..).trans hy.symm)
    (longitude_z _ (KSph.abs_le_one n 2))⟩
  rw [fore_lon,hx,← fore_east_sq 0 n, hx, hy]
  exact K.sqrt_eq le_rfl (by karith)

/-! ## Lipschitz estimates around the equator -/

variable {y : K} {p : ℝ} {n n' : Fin 3 → K}

lemma equator_abs_lt_one (hz : High 0 z) : |z| < 1 :=
  (hz.abs_lt ExactPrice.one.low).trans_le abs_one.le

lemma round_inner_pos (hz : High 0 z) : 0 < 1-z^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (equator_abs_lt_one hz))

lemma exact_round_inner (hz : High 0 z) : ExactPrice 0 (1-z^2) := by
  rw [sub_eq_add_neg,sq]
  exact ExactPrice.one.add ((zero_add (0:ℝ) ▸ hz.mul_price hz.price : High 0 (z*z)).neg)

lemma exact_round (hz : High 0 z) : ExactPrice 0 (K.sqrt (1-z^2)) := by
  simpa only [zero_div] using (exact_round_inner hz).sqrt (round_inner_pos hz).le

lemma price_round_sub (hy : High 0 y) (hz : High 0 z) (h : Price p (y-z)) :
    Price p (K.sqrt (1-y^2) - K.sqrt (1-z^2)) := by
  have hl : Low 0 (K.sqrt (1-y^2) + K.sqrt (1-z^2)) :=
    (exact_round hy).low.of_abs_le (by
      rw [abs_of_nonneg (K.sqrt_nonneg _)]
      exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))
  have he : K.sqrt (1-y^2) - K.sqrt (1-z^2) =
      ((z-y)*(z+y)) / (K.sqrt (1-y^2) + K.sqrt (1-z^2)) :=
    (eq_div_iff hl.ne_zero).mpr (by
      karith [K.sq_sqrt (round_inner_pos hy).le, K.sq_sqrt (round_inner_pos hz).le])
  rw [he]
  exact ((h.sub_symm.mul (hz.price.add hy.price)).div hl).mono (by rw [add_zero,sub_zero])

lemma price_longitude_sub (hy : High 0 y) (hz : High 0 z)
    (dφ : Price p (θ-φ)) (dz : Price p (y-z)) :
    Price p ((longitude θ y).1 - (longitude φ z).1) := by
  have aux {c d : K} (hc : Price 0 c) (hd : Price p (c-d)) :
      Price p (K.sqrt (1-y^2) * c - K.sqrt (1-z^2) * d) := by
    apply Price.sub_trans (b := K.sqrt (1-z^2)*c)
    · rw [← sub_mul]
      exact add_zero p ▸ (price_round_sub hy hz dz).mul hc
    · rw [← mul_sub]
      exact zero_add p ▸ (exact_round hz).price.mul hd
  rw [longitude_val _ _ (equator_abs_lt_one hy).le, longitude_val _ _ (equator_abs_lt_one hz).le]
  intro i
  fin_cases i
  · exact aux (.cos _) (dφ.of_abs_le (abs_cos_sub_cos_le ..))
  · exact aux (.sin _) (dφ.of_abs_le (abs_sin_sub_sin_le ..))
  · exact dz

lemma high_longitude_sub (hy : High 0 y) (hz : High 0 z)
    (dφ : High p (θ-φ)) (dz : High p (y-z)) :
    High p ((longitude θ y).1 - (longitude φ z).1) :=
  let ⟨a,ha,h₁⟩ := dφ
  let ⟨b,hb,h₂⟩ := dz
  ⟨min a b,lt_min ha hb,price_longitude_sub hy hz (h₁.mono (min_le_left ..)) (h₂.mono (min_le_right ..))⟩

lemma price_fore_sub (φ : K) (h : Price p (n-n')) : Price p (fore φ n - fore φ n') := by
  have he : fore φ n - fore φ n' = (n 0-n' 0)*K.cos φ + (n 1-n' 1)*K.sin φ := by
    rw [fore,fore]; karith
  rw [he]
  exact add_zero p ▸ ((h.apply 0).mul (.cos _)).add ((h.apply 1).mul (.sin _))

lemma price_east_sub (φ : K) (h : Price p (n-n')) : Price p (east φ n - east φ n') := by
  have he : east φ n - east φ n' = (n 1-n' 1)*K.cos φ - (n 0-n' 0)*K.sin φ := by
    rw [east,east]; karith
  rw [he]
  exact add_zero p ▸ ((h.apply 1).mul (.cos _)).sub ((h.apply 0).mul (.sin _))

lemma price_east_lon (h : Price p (n - (longitude φ z).1)) : Price p (east φ n) := by
  simpa only [east_lon,sub_zero] using price_east_sub φ h

lemma high_fore_lon (h : High 0 (n - (longitude φ z).1)) :
    High 0 (fore φ n - K.sqrt (1-z^2)) := by
  rw [← fore_lon φ]
  exact let ⟨a,ha,g⟩ := h; ⟨a,ha,price_fore_sub φ g⟩

lemma exact_fore_lon (hz : High 0 z) (h : High 0 (n - (longitude φ z).1)) :
    ExactPrice 0 (fore φ n) := by
  simpa only [add_sub_cancel] using (exact_round hz).add (high_fore_lon h)

lemma fore_pos (hz : High 0 z) (h : High 0 (n - (longitude φ z).1)) : 0 < fore φ n := by
  have he := (high_fore_lon h).abs_lt (exact_round hz).low
  rw [abs_of_nonneg (K.sqrt_nonneg _)] at he
  karith [(abs_lt.mp he).1]

lemma price_azimuth_sub (hz : High 0 z) (hp : 0 < p) (h : Price p (n - (longitude φ z).1)) :
    Price p (azimuth φ n - φ) := by
  obtain ⟨ha,_,he⟩ := azimuth_spec φ n
  apply Price.of_sin ha
  rw [he]
  exact (((price_east_lon h).div (exact_fore_lon hz (h.high hp)).low).mul
    (.cos _)).mono (by rw [add_zero,sub_zero])

lemma high_azimuth_sub (hz : High 0 z) (hp : 0 ≤ p) (h : High p (n - (longitude φ z).1)) :
    High p (azimuth φ n - φ) :=
  let ⟨a,ha,g⟩ := h
  ⟨a,ha,price_azimuth_sub hz (hp.trans_lt ha) g⟩

lemma exists_longitude_price (hz : High 0 z) (hp : 0 < p)
    {x : KS2} (h : Price p (x.1 - (longitude φ z).1)) :
    ∃ θ, longitude θ (x.1 2) = x ∧ Price p (θ-φ) ∧ Price p (x.1 2-z) := by
  have hx : Price p (x.1 2 - (longitude φ z).1 2) := h.apply 2
  rw [longitude_z _ (equator_abs_lt_one hz).le] at hx
  exact ⟨_,longitude_azimuth _ (fore_pos hz (h.high hp)),price_azimuth_sub hz hp h,hx⟩

/-- If the point is near the equator, the height wasn't clamped. -/
lemma longitude_z_of_high (h : High 0 ((longitude φ z).1 2)) :
    (longitude φ z).1 2 = z := by
  have hh := equator_abs_lt_one h
  rw [longitude_val',arr3_2] at *
  have h₁ : max (-1) z < 1 := (min_lt_iff.mp (abs_lt.mp hh).2).resolve_left (lt_irrefl _)
  have h₂ : -1 < z := (lt_max_iff.mp ((abs_lt.mp hh).1.trans_le (min_le_right ..))).resolve_left
    (lt_irrefl _)
  rw [min_eq_right h₁.le, max_eq_right h₂.le]

lemma high_longitude_z_iff : High 0 ((longitude φ z).1 2) ↔ High 0 z := by
  constructor
  · intro h; rwa [longitude_z_of_high h] at h
  · intro h; rwa [longitude_z _ (equator_abs_lt_one h).le]

lemma price_of_longitude_sub (hz : High 0 z) (hp : 0 < p)
    (h : Price p ((longitude θ y).1 - (longitude φ z).1)) :
    Price p (y-z) ∧ ∃ m, IntK m ∧ Price p (θ-φ-m*(2*pi)) := by
  obtain ⟨θ',he,hθ,hz'⟩ := exists_longitude_price hz hp h
  have hy' : High 0 ((longitude θ y).1 2) := by
    simpa only [sub_add_cancel] using (hz'.high hp).add hz
  rw [longitude_z_of_high hy'] at hz' he
  obtain ⟨m,hm,he⟩ := (longitude_eq_iff (equator_abs_lt_one (high_longitude_z_iff.mp hy'))).mp he.symm
  exact ⟨hz',m,hm,(show θ'-φ = θ-φ-m*(2*pi) by karith [he]) ▸ hθ⟩

end KS2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
