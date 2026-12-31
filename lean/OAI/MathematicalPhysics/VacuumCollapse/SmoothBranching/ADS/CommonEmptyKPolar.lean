module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTransit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres

/-!
# Cylinder exponential coordinates in zoom calculus

* transfer for sphere exponential and log maps, another chart
  `kPolarToDisk`, and identities at the axis
* `KPolarAPI` gives their analytic regularity. In particular χ maps
  arcs to arcs if the distance to the axis has a fixed valuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section
noncomputable section

section

open Set Ultra ZoomCalc Matrix

variable [Zoom]

/-! ### Sinc and transfer -/

namespace ZoomCalc

namespace K

open Classical in
@[expose] def sinc (x : K) : K := if x = 0 then 1 else sin x / x

@[simp] lemma sinc_zero : sinc 0 = 1 := by simp [sinc]

lemma sinc_mul_self (x : K) : sinc x * x = sin x := by
  by_cases h : x = 0
  · rw [h, mul_zero, sin_zero]
  rw [sinc, ite_eq_right h, div_mul_cancel₀ _ h]

lemma sinc_pos {x : K} (hx : 0 ≤ x) (hx' : x < pi) : 0 < sinc x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, sinc_zero]; exact zero_lt_one
  rw [sinc, ite_eq_right h.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi h hx') h

end K

omit [Zoom] in
private lemma cos_le_sinc {x : ℝ} (hx : |x| < Real.pi/2) : Real.cos x ≤ Real.sinc x := by
  have pos {y : ℝ} (hy : 0 < y) (hy' : y < Real.pi/2) : Real.cos y ≤ Real.sinc y := by
    rw [Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy, mul_comm]
    have hc := Real.cos_pos_of_mem_Ioo (x := y) ⟨by linarith, hy'⟩
    rw [← le_div_iff₀ hc, ← Real.tan_eq_sin_div_cos]
    exact Real.le_tan hy.le hy'
  rcases lt_trichotomy x 0 with g|rfl|g
  · rw [← Real.cos_neg, ← Real.sinc_neg]
    exact pos (neg_pos.mpr g) ((neg_le_abs x).trans_lt hx)
  · simp
  · exact pos g ((le_abs_self x).trans_lt hx)

lemma Reads.sinc {a : K} {x : Hy ℝ} (h : Reads a x) : Reads (K.sinc a) (Real.sinc x) := by
  have hm : Moderate (Real.sinc x) :=
    (Moderate.const 1).of_bound (.of_abs_le (.of_forall (by rw [abs_one]; exact Real.abs_sinc_le_one x)))
  have hs := hm.reads
  suffices K.sinc a = K.of (Real.sinc x) by rwa [this]
  by_cases ha : a = 0
  · subst a
    rw [K.sinc_zero]
    refine le_antisymm ?_ (hs.le .one (.of_forall (Real.sinc_le_one x)))
    rw [← K.cos_zero]
    have he : Ev (|x| < Real.pi/2) :=
      h.abs.ev_lt (Reads.pi_const.div (.ofNat 2) two_ne_zero) (by rw [abs_zero]; exact half_pos K.pi_pos)
    exact h.cos.le hs (he.mono fun e => cos_le_sinc e)
  apply mul_right_cancel₀ ha
  rw [K.sinc_mul_self]
  exact h.sin.eq (hs.mul h) (.of_forall (ADS.sinc_mul_self x).symm)

end ZoomCalc

namespace KS3

lemma val_exp (v : Fin 3 → K) :
    (exp v).1 = packQ (K.sinc (krad v) • v) (K.cos (krad v)) :=
  let h := Reads.rep v
  (KSph.reads_val_of _).uniq ((h.krad.sinc.smul h).packQ h.krad.cos)

lemma z_exp (v : Fin 3 → K) : z (exp v) = K.cos (krad v) := by rw [z, val_exp, reQ_packQ]

lemma xyz_exp (v : Fin 3 → K) : xyz (exp v) = K.sinc (krad v) • v := by
  rw [xyz, val_exp, imQ_packQ]

lemma log_eq {q : KS3} (hq : chi q < K.pi) :
    log q = (K.sinc (chi q))⁻¹ • xyz q :=
  let h := Reads.rep q
  let hl := (h.chi.sinc.inv (K.sinc_pos (chi_nonneg q) hq).ne').smul h.xyz
  funext fun i => (hl.apply i).of_eq

lemma chi_exp {v : Fin 3 → K} (hv : krad v ≤ K.pi) : chi (exp v) = krad v :=
  chi_eq ⟨krad_nonneg v, hv⟩ (z_exp v)

end KS3

namespace ZoomCalc.Reads

lemma ks3_exp {v} {x : Hy (V 3)} (h : Reads v x) : Reads (KS3.exp v) (S3.exp x) := by
  rw [KSph.reads_iff, KS3.val_exp]
  exact (h.krad.sinc.smul h).packQ h.krad.cos

lemma ks3_log {q} {x : Hy S3} (h : Reads q x) (hq : KS3.chi q < K.pi) :
    Reads (KS3.log q) (S3.log x) := by
  rw [KS3.log_eq hq]
  exact (h.chi.sinc.inv (K.sinc_pos (KS3.chi_nonneg q) hq).ne').smul h.xyz

lemma kesu_exp {v} {x : Hy (V 4)} (h : Reads v x) : Reads (KESU.exp v) (ESU.exp x) :=
  (h 0).pair h.space.ks3_exp

lemma kesu_log {q} {x : Hy ESU} (h : Reads q x) (hq : KESU.chi q < K.pi) :
    Reads (KESU.log q) (ESU.log x) :=
  h.fst.vecT (h.snd.ks3_log hq)

end ZoomCalc.Reads

namespace KS3

lemma polar_exp (t : K) (u : KS2) : polar t u = exp (t • u.1) :=
  let ht := Reads.rep t
  let hu := Reads.rep u
  (ht.polar hu).eq (ht.smul hu.ksph_val).ks3_exp (.of_forall (S3.polar_exp ..))

lemma exp_smul (t : K) (v : Fin 3 → K) : exp (t • v) = polar (t * krad v) (KSph.toSph v) := by
  rw [polar_exp, mul_smul, KSph.krad_smul_toSph]

lemma exp_add_smul (t s : K) (v : Fin 3 → K) :
    exp ((t+s) • v) = exp (t • v) * exp (s • v) :=
  let ht := Reads.rep t
  let hs := Reads.rep s
  let hv := Reads.rep v
  ((ht.add hs).smul hv).ks3_exp.eq ((ht.smul hv).ks3_exp.mul (hs.smul hv).ks3_exp)
    (.of_forall (S3.exp_add_smul ..))

lemma exp_zero : exp 0 = 1 := by
  apply ext_xyz_z
  · rw [xyz_exp, smul_zero, xyz_one]
  · rw [z_exp, krad_zero, K.cos_zero, z_one]

lemma exp_neg (v : Fin 3 → K) : exp (-v) = (exp v)⁻¹ :=
  let h := Reads.rep v
  h.neg.ks3_exp.eq h.ks3_exp.ks3_inv (.of_forall (S3.exp_neg ..))

lemma exp_rotate (v : Fin 3 → K) (a : KS3) : exp (rotate a *ᵥ v) = a * exp v * a⁻¹ :=
  let h := Reads.rep v
  let g := Reads.rep a
  (g.rotate_mulVec h).ks3_exp.eq ((g.mul h.ks3_exp).mul g.ks3_inv) (.of_forall (S3.exp_rotate ..))

lemma log_exp {v : Fin 3 → K} (hv : krad v < K.pi) : log (exp v) = v := by
  rw [log_eq (by rwa [chi_exp hv.le]), chi_exp hv.le, xyz_exp,
    inv_smul_smul₀ (K.sinc_pos (krad_nonneg v) hv).ne']

lemma exp_log {q : KS3} (hq : chi q < K.pi) : exp (log q) = q :=
  let h := Reads.rep q
  (h.ks3_log hq).ks3_exp.eq h ((h.chi.ev_lt .pi_const hq).mono fun e => S3.exp_log e)

lemma krad_log {q : KS3} (hq : chi q < K.pi) : krad (log q) = chi q :=
  let h := Reads.rep q
  (h.ks3_log hq).krad.eq h.chi ((h.chi.ev_lt .pi_const hq).mono fun e => S3.rad_log e)

lemma price_log {q : KS3} (hq : chi q < K.pi) : Price 0 (log q) := by
  rw [← price_krad_iff, krad_log hq]
  exact price_chi q

end KS3

namespace KESU

variable {v : Fin 4 → K} {q : KESU}

lemma z_exp (v : Fin 4 → K) : z (exp v) = K.cos (krad (space v)) := KS3.z_exp _

lemma chi_exp (hv : krad (space v) ≤ K.pi) : chi (exp v) = krad (space v) :=
  KS3.chi_exp hv

lemma log_exp (hv : krad (space v) < K.pi) : log (exp v) = v := by
  simp only [exp, log, KS3.log_exp hv, vecT_space]

lemma exp_log (hq : chi q < K.pi) : exp (log q) = q := by
  rw [exp, log, vecT_zero, space_vecT, KS3.exp_log hq]

lemma krad_log (hq : chi q < K.pi) : krad (space (log q)) = chi q := by
  rw [log, space_vecT]
  exact KS3.krad_log hq

lemma chi_lt_pi : chi q < K.pi ↔ 0 < 1 + z q := by
  rw [chi, ← K.strictAntiOn_cos.lt_iff_gt K.pi_mem_Icc (KS3.chi_mem q.2), K.cos_pi,
      KS3.cos_chi, z]
  constructor <;> intro h <;> linarith

lemma chi_unstereo_lt_pi (v : Fin 4 → K) : chi (unstereo v) < K.pi := by
  rw [chi_lt_pi, z_unstereo, kZ, add_sub_cancel]
  exact KSph.factor_pos _

lemma denom_exp_ne (hv : krad (space v) < K.pi) : 1 + z (exp v) ≠ 0 :=
  (chi_lt_pi.mp (by rwa [chi_exp hv.le])).ne'

end KESU

/-! ### Polar disk -/

@[expose] def kPolarToDisk (v : Fin 4 → K) : Fin 4 → K := KESU.stereo (KESU.exp v)
@[expose] def kDiskToPolar (v : Fin 4 → K) : Fin 4 → K := KESU.log (KESU.unstereo v)

lemma ZoomCalc.Reads.polarToDisk {v} {x : Hy (V 4)} (h : Reads v x) (hv : ADS.krad (ADS.space v) < K.pi) :
    Reads (kPolarToDisk v) (polarToDisk x) :=
  h.kesu_exp.kesu_stereo (KESU.denom_exp_ne hv)

lemma ZoomCalc.Reads.diskToPolar {v} {x : Hy (V 4)} (h : Reads v x) :
    Reads (kDiskToPolar v) (ADS.polarToDisk.symm x) :=
  h.kesu_unstereo.kesu_log (KESU.chi_unstereo_lt_pi _)

lemma kPolarToDisk_time (v : Fin 4 → K) : kPolarToDisk v 0 = v 0 := rfl
lemma kDiskToPolar_time (v : Fin 4 → K) : kDiskToPolar v 0 = v 0 := rfl

lemma kPolarToDisk_left_inv {v} (hv : krad (space v) < K.pi) :
    kDiskToPolar (kPolarToDisk v) = v := by
  rw [kDiskToPolar, kPolarToDisk, KESU.unstereo_stereo _ (KESU.denom_exp_ne hv), KESU.log_exp hv]

lemma kPolarToDisk_right_inv (v : Fin 4 → K) : kPolarToDisk (kDiskToPolar v) = v := by
  rw [kPolarToDisk, kDiskToPolar, KESU.exp_log (KESU.chi_unstereo_lt_pi _), KESU.stereo_unstereo]

lemma krad_kDiskToPolar (v : Fin 4 → K) :
    krad (space (kDiskToPolar v)) < K.pi := by
  have h := KESU.chi_unstereo_lt_pi v
  rw [kDiskToPolar, KESU.krad_log h]; exact h

lemma kZ_kPolarToDisk {v} (hv : krad (space v) < K.pi) :
    kZ (kPolarToDisk v) = K.cos (krad (space v)) := by
  rw [kPolarToDisk, ← KESU.z_unstereo, KESU.unstereo_stereo _ (KESU.denom_exp_ne hv), KESU.z_exp]

lemma cos_krad_kDiskToPolar (v : Fin 4 → K) : K.cos (krad (space (kDiskToPolar v))) = kZ v := by
  rw [← kZ_kPolarToDisk (krad_kDiskToPolar v), kPolarToDisk_right_inv]

omit [Zoom] in
lemma S3.exp_az (t : ℝ) : exp ((t/2) • arr3 0 0 1) = az t := by
  let u : S2 := ⟨arr3 0 0 1, by simp [dotProduct, Fin.sum_univ_three]⟩
  change exp (_ • u.1) = _
  rw [← polar_exp]
  apply ext_xyz_z
  · rw [xyz_polar]
    funext i
    fin_cases i
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_one _
  · rw [z_polar]; rfl

lemma KS3.exp_az (t : K) : exp ((t/2) • arr3 0 0 1) = az t :=
  let h := (Reads.rep t).div (.ofNat 2) two_ne_zero
  (h.smul (.arr3 .zero .zero .one)).ks3_exp.eq (KSph.reads_of _) (.of_forall (S3.exp_az ..))

lemma ZoomCalc.Reads.ks3_az {t} {r : Hy ℝ} (h : Reads t r) :
    Reads (KS3.az t) (S3.az r) := by
  rw [← KS3.exp_az]
  exact ((h.div (.ofNat 2) two_ne_zero).smul (.arr3 .zero .zero .one)).ks3_exp.congr
    (.of_forall (S3.exp_az ..))

omit [Zoom] in
lemma S3.az_mulVec (t : ℝ) (v : V 3) :
    rotate (az t) *ᵥ v =
      arr3 (Real.cos t * v 0 - Real.sin t * v 1) (Real.sin t * v 0 + Real.cos t * v 1) (v 2) := by
  have hx : imQ (az t).1 = arr3 0 0 (Real.sin (t/2)) := ext3 rfl rfl rfl
  have hz : reQ (az t).1 = Real.cos (t/2) := rfl
  rw [rotate_mulVec, adj, mulQ_im, mulQ_im, mulQ_re, val_inv, conjQ,
    imQ_packQ, reQ_packQ, imQ_packQ, reQ_packQ, hx, hz]
  conv_rhs => rw [show t = 2 * (t/2) by ring, Real.cos_two_mul', Real.sin_two_mul]
  apply ext3 <;>
    simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply, zero_mul]
  · ring
  · ring
  · linear_combination v 2 * Real.cos_sq_add_sin_sq (t/2)

lemma KS3.az_mulVec (t : K) (v : Fin 3 → K) :
    rotate (az t) *ᵥ v =
      arr3 (K.cos t * v 0 - K.sin t * v 1) (K.sin t * v 0 + K.cos t * v 1) (v 2) :=
  let h := Reads.rep t
  let g := Reads.rep v
  (h.ks3_az.rotate_mulVec g).eq
    (.arr3 ((h.cos.mul (g 0)).sub (h.sin.mul (g 1))) ((h.sin.mul (g 0)).add (h.cos.mul (g 1))) (g 2))
    (.of_forall (S3.az_mulVec ..))

omit [Zoom] in
private lemma matrix_of_az {R : Type*} [Ring R] {A : Matrix (Fin 3) (Fin 3) R} {c s : R}
    (h : ∀ v, A *ᵥ v = arr3 (c * v 0 - s * v 1) (s * v 0 + c * v 1) (v 2)) :
    A = Matrix.of (arr3 (arr3 c (-s) 0) (arr3 s c 0) (arr3 0 0 1)) := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [h]
  apply ext3 <;>
    simp only [mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2,
      zero_mul, one_mul, add_zero, zero_add, sub_eq_add_neg, neg_mul]

omit [Zoom] in
lemma S3.az_matrix (t : ℝ) :
    rotate (az t) = Matrix.of
      (arr3 (arr3 (Real.cos t) (-Real.sin t) 0) (arr3 (Real.sin t) (Real.cos t) 0) (arr3 0 0 1)) :=
  matrix_of_az (az_mulVec t)

lemma KS3.az_matrix (t : K) :
    rotate (az t) = Matrix.of
      (arr3 (arr3 (K.cos t) (-K.sin t) 0) (arr3 (K.sin t) (K.cos t) 0) (arr3 0 0 1)) :=
  matrix_of_az (az_mulVec t)

lemma KS3.lifts_az : Lifts az :=
  ⟨S3.az, fun _ _ _ h => h.ks3_az⟩

lemma KS2.rotate_neg (q : KS3) (x : KS2) : rotate q (-x) = -rotate q x :=
  Subtype.ext (mulVec_neg x.1 (KS3.rotate q))

end

open Set ZoomCalc

/-! ### Arc regularity -/

class KPolarAPI : Prop where
  chi [Zoom] {q : K → KS3} (h : Arc q) {p : ℝ}
      (he : ∀ t ∈ delta, ExactPrice p (KS3.xyz (q t))) :
    Arc (fun t => KS3.chi (q t))
  polar [Zoom] {r : K → K} {n : K → KS2} (h : Arc r) (g : Arc n)
      (hp : ∀ t ∈ delta, Price 0 (r t - r 0)) :
    Arc (fun t => KS3.polar (r t) (n t))
  ks3_exp [Zoom] {v : K → Fin 3 → K} (h : Arc v)
      (hp : ∀ t ∈ delta, Price 0 (v t - v 0)) :
    Arc (fun t => KS3.exp (v t))
  ks3_log [Zoom] {q : K → KS3} (h : Arc q)
      (hp : Low 0 (1 + KS3.z (q 0))) :
    Arc (fun t => KS3.log (q t))
  ks3_log' [Zoom] {q : K → KS3} (h : Arc q) {p : ℝ}
      (he : ∀ t ∈ delta, ExactPrice p (KS3.xyz (q t))) :
    Arc (fun t => KS3.log (q t))
  tightZ_exp [Zoom] (c : Fin 3 → K) :
    TightZ KS3.exp {x | Price 0 (x - c)}
  tightZ_log [Zoom] :
    TightZ KS3.log {q | Low 0 (1 + KS3.z q)}
  regularZ_exp [Zoom] :
    RegularZ 0 KS3.exp univ
  hasDifZ_exp_zero [Zoom] (v : Fin 3 → K) :
    HasDifZ (fun x => (KS3.exp x).1) 0 v (packQ v 0)

  tightZ_kesu_exp [Zoom] (c : Fin 3 → K) :
    TightZ KESU.exp {x | Price 0 (space x - c)}
  tightZ_kesu_log [Zoom] :
    TightZ KESU.log {q | Low 0 (1 + KESU.z q)}
  tightZ_kPolarToDisk [Zoom] :
    TightZ kPolarToDisk {x | krad (space x) ≤ 2}
  tightZ_kDiskToPolar [Zoom] :
    TightZ kDiskToPolar {x | Price 0 (space x)}

namespace ZoomCalc.Arc

export KPolarAPI (chi polar ks3_exp ks3_log ks3_log')

end ZoomCalc.Arc

namespace KS3

export KPolarAPI (tightZ_exp tightZ_log regularZ_exp hasDifZ_exp_zero)

end KS3

export KPolarAPI (tightZ_kesu_exp tightZ_kesu_log tightZ_kPolarToDisk tightZ_kDiskToPolar)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
