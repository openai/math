module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Polar coordinate algebra over the Robinson field

Here we develop the algebraic/price (not smooth) properties of
`KS3.chi` and `KS3.polar`, for locating points and boxes on the
cylinder. In particular χ is Lipschitz, and sin χ measures proximity
to the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section

open Ultra ZoomCalc
variable [Zoom]

/-! ### Radius facts -/

section

variable {n : ℕ} {p q : ℝ} (x y : Fin n → K)

lemma krad_def : krad x = K.sqrt (x ⬝ᵥ x) :=
  (K.sqrt_eq (krad_nonneg _) (krad_sq _)).symm

lemma abs_le_krad (i : Fin n) : |x i| ≤ krad x :=
  (sq_le_sq₀ (abs_nonneg _) (krad_nonneg _)).mp (by
    rw [krad_sq,sq_abs,sq]
    exact Finset.single_le_sum (f := fun i => x i * x i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma krad_add_le : krad (x + y) ≤ krad x + krad y :=
  let hx := Reads.rep x
  let hy := Reads.rep y
  (hx.add hy).krad.le (hx.krad.add hy.krad) (.of_forall (rad_add_le ..))

@[simp] lemma krad_neg : krad (-x) = krad x := by
  rw [krad_def, neg_dotProduct, dotProduct_neg, neg_neg, krad_def]

lemma krad_sub_le : krad (x - y) ≤ krad x + krad y := by
  simpa only [krad_neg, sub_eq_add_neg] using krad_add_le x (-y)

lemma krad_sub_comm : krad (x - y) = krad (y - x) := by rw [← neg_sub, krad_neg]

lemma abs_krad_sub_krad_le : |krad x - krad y| ≤ krad (x - y) :=
  let hx := Reads.rep x
  let hy := Reads.rep y
  (hx.krad.sub hy.krad).abs.le (hx.sub hy).krad (.of_forall (abs_rad_sub_rad_le ..))

variable {x y}

lemma krad_smul (r : K) (x : Fin n → K) : krad (r • x) = |r| * krad x :=
  let hr := Reads.rep r
  let hx := Reads.rep x
  (hr.smul hx).krad.eq (hr.abs.mul hx.krad) (.of_forall (rad_smul ..))

@[simp] lemma krad_zero : krad (0 : Fin n → K) = 0 := by
  rw [krad_def,zero_dotProduct,K.sqrt_zero]

@[simp] lemma krad_eq_zero : krad x = 0 ↔ x = 0 :=
  ⟨fun h => funext fun i => abs_nonpos_iff.mp ((abs_le_krad x i).trans_eq h),
    by rintro rfl; exact krad_zero⟩

@[simp] lemma krad_pos_iff : 0 < krad x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (krad_nonneg x), ne_comm, Ne, krad_eq_zero]

lemma krad_eq_one : krad x = 1 ↔ x ⬝ᵥ x = 1 := by
  rw [← sq_eq_sq₀ (krad_nonneg x) zero_le_one, krad_sq, one_pow]

lemma ZoomCalc.Price.kdot (hx : Price p x) (hy : Price q y) : Price (p+q) (x ⬝ᵥ y) :=
  .sum fun i _ => (hx.apply i).mul (hy.apply i)

@[simp] lemma price_krad_iff : Price p (krad x) ↔ Price p x := by
  constructor
  · exact fun h i => h.of_abs_le ((abs_le_krad x i).trans (le_abs_self _))
  · intro h
    rw [krad_def]
    exact (h.kdot h).sqrt.mono (by rw [add_self_div_two])

@[simp] lemma high_krad_iff : High p (krad x) ↔ High p x := by simp only [High, price_krad_iff]

@[simp] lemma low_krad_iff : Low p (krad x) ↔ Low p x := not_congr high_krad_iff

@[simp] lemma exactPrice_krad_iff : ExactPrice p (krad x) ↔ ExactPrice p x :=
  ⟨fun h => ⟨price_krad_iff.mp h.price, low_krad_iff.mp h.low⟩,
   fun h => ⟨price_krad_iff.mpr h.price, low_krad_iff.mpr h.low⟩⟩

lemma ZoomCalc.Price.krad (h : Price p x) : Price p (krad x) := price_krad_iff.mpr h
lemma ZoomCalc.High.krad (h : High p x) : High p (krad x) := high_krad_iff.mpr h
lemma ZoomCalc.Low.krad (h : Low p x) : Low p (krad x) := low_krad_iff.mpr h
lemma ZoomCalc.ExactPrice.krad (h : ExactPrice p x) : ExactPrice p (krad x) := exactPrice_krad_iff.mpr h

lemma ZoomCalc.Price.krad_sub (h : Price p (x-y)) : Price p (ADS.krad x - ADS.krad y) :=
  h.krad.of_abs_le ((abs_krad_sub_krad_le x y).trans (le_abs_self _))

lemma KSph.exactPrice_val (q : KSph n) : ExactPrice 0 q.1 := by
  rw [← exactPrice_krad_iff, krad_val]
  exact .one

end

/-! ### More trig estimates -/

namespace ZoomCalc.K

variable {a b : K}

lemma chord_sq (a b : K) :
    (sin a - sin b)^2 + (cos a - cos b)^2 = 4 * sin ((a-b)/2)^2 := by
  have h := cos_two_mul' ((a-b)/2)
  rw [mul_comm, div_mul_cancel₀ _ two_ne_zero, cos_sub] at h
  linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b - 2*h

lemma sub_sq_le_of_mem (ha : a ∈ Set.Icc 0 pi) (hb : b ∈ Set.Icc 0 pi) :
    (a-b)^2 ≤ 4 * ((sin a - sin b)^2 + (cos a - cos b)^2) := by
  rw [chord_sq]
  have h : |a-b| ≤ pi := abs_le.mpr
    ⟨by simpa only [zero_sub] using sub_le_sub ha.1 hb.2,
     by simpa only [sub_zero] using sub_le_sub ha.2 hb.1⟩
  have hh : |(a-b)/2| ≤ pi/2 := by
    rw [abs_div, abs_of_pos (zero_lt_two' K)]
    exact div_le_div_of_nonneg_right h zero_le_two
  have he := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))).mpr
    (abs_le_two_abs_sin hh)
  rw [sq_abs,mul_pow,sq_abs] at he
  linear_combination 4 * he

lemma injOn_cos : Set.InjOn cos (Set.Icc 0 pi) := by
  intro a ha b hb h
  have hs : sin a = sin b := (sq_eq_sq₀
    (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2)
    (sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2)).mp (by
      apply add_right_cancel (b := cos b ^ 2)
      rw [sin_sq_add_cos_sq, ← h, sin_sq_add_cos_sq])
  have e := sub_sq_le_of_mem ha hb
  rw [h,hs,sub_self,sub_self,sq (0 : K),mul_zero,add_zero,mul_zero] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))

lemma strictAntiOn_cos : StrictAntiOn cos (Set.Icc 0 pi) := by
  have h (x : K) (hx : x ∈ Set.Icc 0 pi) :
      ∃ r : Hy ℝ, Reads x r ∧ Ev (r ∈ Set.Icc 0 Real.pi) := by
    have hr := ((Reads.rep x).max .zero).min .pi_const
    rw [max_eq_left hx.1, min_eq_left hx.2] at hr
    exact ⟨_,hr,.of_forall ⟨le_min (le_max_right ..) Real.pi_pos.le,min_le_right ..⟩⟩
  intro a ha b hb g
  obtain ⟨r,hr,hra⟩ := h a ha
  obtain ⟨s,hs,hsb⟩ := h b hb
  refine lt_of_le_of_ne (hs.cos.le hr.cos ?_) (mt (injOn_cos hb ha) g.ne')
  exact ((hra.and hsb).and (hr.ev_lt hs g)).mono fun e =>
    (Real.strictAntiOn_cos e.1.1 e.1.2 e.2).le

lemma zero_mem_Icc : (0 : K) ∈ Set.Icc 0 pi := ⟨le_rfl,pi_pos.le⟩
lemma pi_mem_Icc : pi ∈ Set.Icc 0 pi := ⟨pi_pos.le,le_rfl⟩
lemma pi_div_two_mem_Icc : pi/2 ∈ Set.Icc 0 pi := ⟨half_pos pi_pos |>.le,(half_lt_self pi_pos).le⟩

lemma sin_pos_of_pos_of_lt_pi (ha : 0 < a) (ha' : a < pi) : 0 < sin a := by
  have hm : a ∈ Set.Icc 0 pi := ⟨ha.le,ha'.le⟩
  refine lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2) fun he => ?_
  have h := abs_cos_of_sin_zero he.symm
  have h₀ := strictAntiOn_cos zero_mem_Icc hm ha
  have h₁ := strictAntiOn_cos hm pi_mem_Icc ha'
  rw [cos_zero] at h₀
  rw [cos_pi] at h₁
  exact (abs_lt.mpr ⟨h₁,h₀⟩).ne h

end ZoomCalc.K

/-! ### Reading the maps -/

open ZoomCalc.K

namespace KS3

private lemma read_chi {q : KS3} {x : Hy S3} (hx : Reads q x) :
    Reads (K.of (S3.chi x)) (S3.chi x) ∧
    K.of (S3.chi x) ∈ Set.Icc 0 pi ∧ K.cos (K.of (S3.chi x)) = z q := by
  have h : Moderate (S3.chi x) := (Moderate.const Real.pi).of_bound (.of_le
    (.of_forall (S3.chi_nonneg _)) (.of_forall (S3.chi_le_pi _)))
  exact ⟨h.reads,
    ⟨h.reads.nonneg (.of_forall (S3.chi_nonneg _)),
      h.reads.le .pi_const (.of_forall (S3.chi_le_pi _))⟩,
    h.reads.cos.eq hx.ks3_z (.of_forall (S3.cos_chi _))⟩

lemma chi_mem (q : KS3) : chi q ∈ Set.Icc 0 pi := (read_chi (.rep q)).2.1
lemma chi_nonneg (q : KS3) : 0 ≤ chi q := (chi_mem q).1
lemma chi_le_pi (q : KS3) : chi q ≤ pi := (chi_mem q).2
lemma cos_chi (q : KS3) : K.cos (chi q) = z q := (read_chi (.rep q)).2.2

lemma chi_eq {q : KS3} {x : K} (h : x ∈ Set.Icc 0 pi) (hz : z q = K.cos x) : chi q = x :=
  injOn_cos (chi_mem q) h ((cos_chi q).trans hz)

lemma price_chi (q : KS3) : Price 0 (chi q) := Price.pi_const.of_le (chi_nonneg q) (chi_le_pi q)

lemma val_polar (r : K) (u : KS2) :
    (polar r u).1 = packQ (K.sin r • u.1) (K.cos r) :=
  (KSph.reads_val_of _).uniq
    (((Reads.rep r).sin.smul (Reads.rep u).ksph_val).packQ (Reads.rep r).cos)

end KS3

namespace ZoomCalc.Reads

lemma chi {q : KS3} {x : Hy S3} (h : Reads q x) : Reads (KS3.chi q) (S3.chi x) := by
  obtain ⟨hr,hx,hz⟩ := KS3.read_chi h
  rwa [KS3.chi_eq hx hz.symm]

lemma kesu_chi {q : KESU} {x : Hy ESU} (h : Reads q x) : Reads (KESU.chi q) (ESU.chi x) :=
  h.snd.chi

lemma polar {r : K} {t : Hy ℝ} {u : KS2} {x : Hy S2} (hr : Reads r t) (hu : Reads u x) :
    Reads (KS3.polar r u) (S3.polar t x) := by
  rw [KSph.reads_iff, KS3.val_polar]
  exact (hr.sin.smul hu.ksph_val).packQ hr.cos

end ZoomCalc.Reads

/-! ### Polar algebra -/

lemma kdot_Q (p q : Fin 4 → K) :
    p ⬝ᵥ q = imQ p ⬝ᵥ imQ q + reQ p * reQ q := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  rfl

namespace ZoomCalc.Price

variable {p : ℝ} {u : Fin 3 → K} {z : K} {v : Fin 4 → K}

lemma imQ (h : Price p v) : Price p (imQ v) := fun i => h i.castSucc
lemma reQ (h : Price p v) : Price p (reQ v) := h 3

lemma of_imQ_reQ (hi : Price p (ADS.imQ v)) (hr : Price p (ADS.reQ v)) : Price p v := by
  intro i
  cases i using Fin.lastCases with
  | last => exact hr
  | cast i => exact hi.apply i

lemma packQ (hu : Price p u) (hz : Price p z) : Price p (packQ u z) :=
  of_imQ_reQ (by rwa [imQ_packQ]) hz

end ZoomCalc.Price

namespace KS3

lemma ext_xyz_z {p q : KS3} (hi : xyz p = xyz q) (hr : z p = z q) : p = q :=
  Subtype.ext (Qext hi hr)

lemma xyz_polar (r : K) (u : KS2) : xyz (polar r u) = K.sin r • u.1 := by
  rw [xyz,val_polar,imQ_packQ]
lemma z_polar (r : K) (u : KS2) : z (polar r u) = K.cos r := by
  rw [z,val_polar,reQ_packQ]

lemma chi_polar {r : K} (u : KS2) (h₀ : 0 ≤ r) (h : r ≤ pi) : chi (polar r u) = r :=
  chi_eq ⟨h₀,h⟩ (z_polar ..)

lemma sq_xyz_add_sq_z (q : KS3) : krad (xyz q)^2 + z q ^ 2 = 1 := by
  rw [krad_sq, sq, xyz, z, ← kdot_Q]
  exact q.2

lemma z_mem (q : KS3) : z q ∈ Set.Icc (-1) 1 := abs_le.mp (KSph.abs_le_one q 3)

lemma price_z (q : KS3) : Price 0 (z q) := (KSph.exactPrice_val q).price.reQ

lemma price_xyz (q : KS3) : Price 0 (xyz q) := (KSph.exactPrice_val q).price.imQ

lemma sin_chi (q : KS3) : K.sin (chi q) = krad (xyz q) :=
  let h := Reads.rep q
  h.chi.sin.eq h.xyz.krad (.of_forall (S3.sin_chi _))

lemma sin_chi_nonneg (q : KS3) : 0 ≤ K.sin (chi q) := sin_chi q ▸ krad_nonneg _

lemma polar_chi (q : KS3) : polar (chi q) (KSph.toSph (xyz q)) = q := by
  apply ext_xyz_z
  · rw [xyz_polar, sin_chi, KSph.krad_smul_toSph]
  · rw [z_polar, cos_chi]

lemma abs_chi_sub_chi_le (p q : KS3) : |chi p - chi q| ≤ 2 * krad (p.1 - q.1) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg zero_le_two (krad_nonneg _)), sq_abs]
  apply (sub_sq_le_of_mem (chi_mem p) (chi_mem q)).trans
  rw [cos_chi, cos_chi, sin_chi, sin_chi, mul_pow, show (2 : K)^2 = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [krad_sq, kdot_Q, ← krad_sq, ← sq]
  refine add_le_add ?_ le_rfl
  exact sq_le_sq.mpr ((abs_krad_sub_krad_le ..).trans (le_abs_self _))

end KS3

lemma ZoomCalc.Price.chi_sub {a : ℝ} {p q : KS3} (h : Price a (p.1 - q.1)) :
    Price a (KS3.chi p - KS3.chi q) :=
  (((Price.ofNat 2).mul h.krad).mono (zero_add _).ge).of_abs_le
    ((KS3.abs_chi_sub_chi_le p q).trans (le_abs_self _))

namespace KS3

lemma xyz_one : xyz 1 = 0 := imQ_packQ ..
lemma z_one : z 1 = 1 := rfl

lemma chi_one : chi 1 = 0 := chi_eq zero_mem_Icc (by rw [z_one,K.cos_zero])

lemma polar_zero (u : KS2) : polar 0 u = 1 := by
  apply ext_xyz_z
  · rw [xyz_polar,K.sin_zero,zero_smul,xyz_one]
  · rw [z_polar,K.cos_zero,z_one]

lemma xyz_equator (u : KS2) : xyz (equator u) = u.1 := imQ_packQ ..
lemma z_equator (u : KS2) : z (equator u) = 0 := rfl

lemma chi_equator (u : KS2) : chi (equator u) = pi/2 :=
  chi_eq pi_div_two_mem_Icc (by rw [z_equator,K.cos_pi_div_two])

lemma polar_pi_div_two (u : KS2) : polar (pi/2) u = equator u := by
  apply ext_xyz_z
  · rw [xyz_polar,K.sin_pi_div_two,one_smul,xyz_equator]
  · rw [z_polar,K.cos_pi_div_two,z_equator]

variable (q : KS3)

lemma xyz_neg : xyz (-q) = -xyz q := rfl
lemma z_neg : z (-q) = -z q := rfl

lemma xyz_inv : xyz q⁻¹ = -xyz q := imQ_packQ ..
lemma z_inv : z q⁻¹ = z q := rfl

lemma xyz_mirror : xyz (mirror q) = xyz q := by rw [mirror,xyz_neg,xyz_inv,neg_neg]
lemma z_mirror : z (mirror q) = -z q := rfl

lemma chi_neg : chi (-q) = pi - chi q :=
  chi_eq ⟨sub_nonneg.mpr (chi_le_pi q), sub_le_self _ (chi_nonneg q)⟩
    (by rw [z_neg,K.cos_pi_sub,cos_chi])

lemma chi_inv : chi q⁻¹ = chi q :=
  chi_eq (chi_mem q) (by rw [z_inv,cos_chi])

lemma chi_mirror : chi (mirror q) = pi - chi q := by rw [mirror,chi_neg,chi_inv]

lemma z_nonneg_iff : 0 ≤ z q ↔ chi q ≤ pi / 2 := by
  rw [← cos_chi, ← K.cos_pi_div_two]
  exact strictAntiOn_cos.le_iff_ge pi_div_two_mem_Icc (chi_mem _)

lemma z_pos_iff : 0 < z q ↔ chi q < pi / 2 := by
  rw [← cos_chi, ← K.cos_pi_div_two]
  exact strictAntiOn_cos.lt_iff_gt pi_div_two_mem_Icc (chi_mem _)

lemma z_eq_zero_iff : z q = 0 ↔ chi q = pi / 2 :=
  ⟨fun h => chi_eq pi_div_two_mem_Icc (by rw [h,K.cos_pi_div_two]),
   fun h => by rw [← cos_chi,h,K.cos_pi_div_two]⟩

lemma mirror_mirror : mirror (mirror q) = q := by
  apply ext_xyz_z
  · rw [xyz_mirror,xyz_mirror]
  · rw [z_mirror,z_mirror,neg_neg]

lemma mirror_equator (u : KS2) : mirror (equator u) = equator u :=
  ext_xyz_z (xyz_mirror _) (by rw [z_mirror,z_equator,neg_zero])

lemma mirror_polar (r : K) (u : KS2) : mirror (polar r u) = polar (pi-r) u := by
  apply ext_xyz_z
  · rw [xyz_mirror,xyz_polar,xyz_polar,K.sin_pi_sub]
  · rw [z_mirror,z_polar,z_polar,K.cos_pi_sub]

lemma polar_inv (r : K) (u : KS2) : (polar r u)⁻¹ = polar r (-u) := by
  apply ext_xyz_z
  · rw [xyz_inv,xyz_polar,xyz_polar,← smul_neg]
    rfl
  · rw [z_inv,z_polar,z_polar]

lemma polar_neg (r : K) (u : KS2) : polar (-r) u = polar r (-u) := by
  rw [← polar_inv]
  apply ext_xyz_z
  · rw [xyz_inv,xyz_polar,xyz_polar,K.sin_neg,neg_smul]
  · rw [z_inv,z_polar,z_polar,K.cos_neg]

end KS3

/-! ### Cross product and quaternion components -/

section
variable (u v w : Fin 3 → K)

lemma kcross3_swap : cross3 u v = -cross3 v u :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  (hu.cross3 hv).eq (hv.cross3 hu).neg (.of_forall (cross3_swap ..))

lemma kcross3_self : cross3 u u = 0 :=
  ((Reads.rep u).cross3 (Reads.rep u)).eq .zero (.of_forall (cross3_self ..))

lemma kcross3_add : cross3 u (v+w) = cross3 u v + cross3 u w :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hw := Reads.rep w
  (hu.cross3 (hv.add hw)).eq ((hu.cross3 hv).add (hu.cross3 hw)) (.of_forall (cross3_add ..))

lemma add_kcross3 : cross3 (u+v) w = cross3 u w + cross3 v w := by
  rw [kcross3_swap,kcross3_add,neg_add,← kcross3_swap,← kcross3_swap]

lemma kcross3_smul (r : K) : cross3 u (r • v) = r • cross3 u v :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hr := Reads.rep r
  (hu.cross3 (hr.smul hv)).eq (hr.smul (hu.cross3 hv)) (.of_forall (cross3_smul ..))

lemma smul_kcross3 (r : K) : cross3 (r • u) v = r • cross3 u v := by
  rw [kcross3_swap,kcross3_smul,← smul_neg,← kcross3_swap]

lemma kcross3_neg : cross3 u (-v) = -cross3 u v := by
  simpa only [neg_one_smul] using kcross3_smul u v (-1)

lemma neg_kcross3 : cross3 (-u) v = -cross3 u v := by
  simpa only [neg_one_smul] using smul_kcross3 u v (-1)

lemma kcross3_sub : cross3 u (v-w) = cross3 u v - cross3 u w := by
  rw [sub_eq_add_neg,kcross3_add,kcross3_neg,sub_eq_add_neg]

lemma sub_kcross3 : cross3 (u-v) w = cross3 u w - cross3 v w := by
  rw [sub_eq_add_neg,add_kcross3,neg_kcross3,sub_eq_add_neg]

lemma kcross3_zero : cross3 u 0 = 0 := by
  simpa only [zero_smul] using kcross3_smul u u 0

lemma zero_kcross3 : cross3 0 u = 0 := by rw [kcross3_swap,kcross3_zero,neg_zero]

lemma kcross3_cross3 : cross3 u (cross3 v w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hw := Reads.rep w
  (hu.cross3 (hv.cross3 hw)).eq
    (((hu.kdot hw).smul hv).sub ((hu.kdot hv).smul hw)) (.of_forall (cross3_cross3 ..))

lemma kcross3_cross3' : cross3 (cross3 u v) w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u := by
  rw [kcross3_swap,kcross3_cross3,neg_sub,dotProduct_comm w u,dotProduct_comm w v]

lemma kcross3_dot : cross3 u v ⬝ᵥ w = u ⬝ᵥ cross3 v w :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hw := Reads.rep w
  ((hu.cross3 hv).kdot hw).eq (hu.kdot (hv.cross3 hw)) (.of_forall (cross3_dot ..))

lemma dot_kcross3_left : u ⬝ᵥ cross3 u v = 0 := by
  rw [← kcross3_dot, kcross3_self, zero_dotProduct]

lemma kcross3_dot_left : cross3 u v ⬝ᵥ u = 0 := by
  rw [dotProduct_comm, dot_kcross3_left]

lemma kcross3_dot_right : cross3 u v ⬝ᵥ v = 0 := by
  rw [kcross3_dot, kcross3_self, dotProduct_zero]

lemma dot_kcross3_right : v ⬝ᵥ cross3 u v = 0 := by
  rw [dotProduct_comm, kcross3_dot_right]

lemma kcross3_dot_self :
    cross3 u v ⬝ᵥ cross3 u v = (u ⬝ᵥ u)*(v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  rw [kcross3_dot,kcross3_cross3,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,dotProduct_comm v u,mul_comm,sq]

lemma kcross3_krad_le : krad (cross3 u v) ≤ krad u * krad v := by
  rw [← sq_le_sq₀ (krad_nonneg _) (mul_nonneg (krad_nonneg _) (krad_nonneg _)),
      mul_pow, krad_sq, krad_sq, krad_sq, kcross3_dot_self]
  exact sub_le_self _ (sq_nonneg _)

lemma ZoomCalc.Price.kcross3 {p q : ℝ} {u v : Fin 3 → K}
    (hu : Price p u) (hv : Price q v) : Price (p+q) (cross3 u v) :=
  price_krad_iff.mp ((hu.krad.mul hv.krad).of_le (krad_nonneg _) (kcross3_krad_le ..))

variable (y z : Fin 4 → K)
lemma kimQ_add : imQ (y+z) = imQ y + imQ z := rfl
lemma kreQ_add : reQ (y+z) = reQ y + reQ z := rfl
lemma kimQ_neg : imQ (-y) = -imQ y := rfl
lemma kreQ_neg : reQ (-y) = -reQ y := rfl
lemma kimQ_sub : imQ (y-z) = imQ y - imQ z := rfl
lemma kreQ_sub : reQ (y-z) = reQ y - reQ z := rfl
lemma kimQ_smul (r : K) : imQ (r • y) = r • imQ y := rfl
lemma kreQ_smul (r : K) : reQ (r • y) = r * reQ y := rfl

lemma kimQ_zero : imQ (0 : Fin 4 → K) = 0 := rfl
lemma kreQ_zero : reQ (0 : Fin 4 → K) = 0 := rfl

lemma kpackQ_add (a b : K) : packQ (u+v) (a+b) = packQ u a + packQ v b := by
  funext i; fin_cases i <;> rfl
lemma kpackQ_smul (r a : K) : packQ (r • u) (r*a) = r • packQ u a := by
  funext i; fin_cases i <;> rfl
lemma kpackQ_neg (a : K) : packQ (-u) (-a) = -packQ u a := by
  funext i; fin_cases i <;> rfl
lemma kpackQ_sub (a b : K) : packQ (u-v) (a-b) = packQ u a - packQ v b := by
  funext i; fin_cases i <;> rfl
lemma kpackQ_zero : packQ 0 (0 : K) = 0 := by
  funext i; fin_cases i <;> rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
