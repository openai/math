module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Support function of a causal cone slice

Over causal velocities v with t·v = 1 (temporal covector t),
`minSpeed g t p` is the minimum of p·v. For p independent of t,
`minVel g t p` is the unique minimizer, null, smooth in the data,
and equal to the momentum-gradient of the minimum speed.

Two levels of hypotheses:

* `SpeedMetric g t`: Lorentz and t temporal (negative squared norm).
* `SpeedData g t p`: additionally p not proportional to t.

See also lemmas for `Sliced`, i.e. t projection onto first coordinate.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology
open scoped Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

variable {m n : ℕ}

/-- Lorentz metric with temporal covector. -/
structure SpeedMetric (g : Mat n n) (t : V n) : Prop extends Lorentz g where
  neg : bil g⁻¹ t t < 0

/-- Hypotheses for smoothness of minimum speed. -/
structure SpeedData (g : Mat n n) (t p : V n) : Prop extends SpeedMetric g t where
  indep : ¬ ∃ r : ℝ, p = r • t

/-- Null covector defining the minimum speed. -/
def minCov (g : Mat n n) (t p : V n) : V n := p - minSpeed g t p • t

/-- Discriminant for minimum speed. -/
def speedDisc (g : Mat n n) (t p : V n) : ℝ :=
  bil g⁻¹ p t ^ 2 - bil g⁻¹ t t * bil g⁻¹ p p

variable {g : Mat n n} {t p q v : V n} {r : ℝ}

/-! ### Homogeneity and naturality -/

section Algebra

lemma minSpeed_eq (g : Mat n n) (t p : V n) :
    minSpeed g t p = (bil g⁻¹ p t + √(speedDisc g t p)) / bil g⁻¹ t t := rfl

lemma minVel_eq (g : Mat n n) (t p : V n) :
    minVel g t p = (bil g⁻¹ t (minCov g t p))⁻¹ • (g⁻¹ *ᵥ minCov g t p) := rfl

lemma speedDisc_smul_covector (g : Mat n n) (t p : V n) (r : ℝ) :
    speedDisc g t (r • p) = r ^ 2 * speedDisc g t p := by
  rw [speedDisc, bil_smul_left, bil_smul_smul, speedDisc]
  ring

lemma minSpeed_smul_covector (g : Mat n n) (t p : V n) (hr : 0 ≤ r) :
    minSpeed g t (r • p) = r * minSpeed g t p := by
  rw [minSpeed_eq, speedDisc_smul_covector, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr, bil_smul_left, ← mul_add, mul_div_assoc, minSpeed_eq]

lemma minCov_smul_covector (g : Mat n n) (t p : V n) (hr : 0 ≤ r) :
    minCov g t (r • p) = r • minCov g t p := by
  rw [minCov, minSpeed_smul_covector _ _ _ hr, minCov, smul_sub, mul_smul]

lemma minVel_smul_covector (g : Mat n n) (t p : V n) (hr : 0 < r) :
    minVel g t (r • p) = minVel g t p := by
  rw [minVel_eq, minCov_smul_covector _ _ _ hr.le, bil_smul_right, mulVec_smul,
    mul_inv, mul_comm r⁻¹, mul_smul, inv_smul_smul₀ hr.ne', minVel_eq]

lemma minSpeed_zero (g : Mat n n) (t : V n) : minSpeed g t 0 = 0 := by
  simpa only [zero_smul, zero_mul] using minSpeed_smul_covector g t 0 (le_refl 0)

lemma smul_speedDisc (r : ℝ) (g : Mat n n) (t p : V n) :
    speedDisc (r • g) t p = r⁻¹ ^ 2 * speedDisc g t p := by
  simp only [speedDisc, mat_inv_real_smul, smul_bil]
  ring

lemma smul_minSpeed (hr : 0 < r) (g : Mat n n) (t p : V n) :
    minSpeed (r • g) t p = minSpeed g t p := by
  have hi := inv_pos.mpr hr
  rw [minSpeed_eq, smul_speedDisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.le,
    mat_inv_real_smul, smul_bil, smul_bil, ← mul_add,
    mul_div_mul_left _ _ hi.ne', minSpeed_eq]

lemma smul_minVel (hr : 0 < r) (g : Mat n n) (t p : V n) :
    minVel (r • g) t p = minVel g t p := by
  rw [minVel_eq, minVel_eq, minCov, smul_minSpeed hr, ← minCov,
    mat_inv_real_smul, smul_bil, smul_mulVec,
    mul_inv, inv_inv, mul_comm r, mul_smul, smul_inv_smul₀ hr.ne']

lemma minSpeed_pull {A : Mat n n} (hA : A.det ≠ 0) (g : Mat n n) (t p : V n) :
    minSpeed (pull g A) (Aᵀ *ᵥ t) (Aᵀ *ᵥ p) = minSpeed g t p := by
  simp only [minSpeed, bil_inv_pull _ hA]

lemma minCov_pull {A : Mat n n} (hA : A.det ≠ 0) (g : Mat n n) (t p : V n) :
    minCov (pull g A) (Aᵀ *ᵥ t) (Aᵀ *ᵥ p) = Aᵀ *ᵥ minCov g t p := by
  rw [minCov, minSpeed_pull hA, minCov, mulVec_sub, mulVec_smul]

lemma minVel_pull {A : Mat n n} (hA : A.det ≠ 0) (g : Mat n n) (t p : V n) :
    A *ᵥ minVel (pull g A) (Aᵀ *ᵥ t) (Aᵀ *ᵥ p) = minVel g t p := by
  rw [minVel_eq, minCov_pull hA, bil_inv_pull _ hA, mulVec_smul,
    raise_pull _ hA, minVel_eq]

end Algebra

/-! ### The null covector and supporting inequality -/

namespace SpeedMetric

variable (h : SpeedMetric g t)
include h

lemma disc_nonneg (p : V n) : 0 ≤ speedDisc g t p := by
  rw [speedDisc, bil_comm h.isSymm.inv p t]
  exact sub_nonneg.mpr (h.inv.cauchy h.neg.le p)

lemma disc_shift (p : V n) (r : ℝ) :
    speedDisc g t (p + r • t) = speedDisc g t p := by
  rw [speedDisc, bil_add_self h.isSymm.inv, bil_smul_right, bil_smul_smul,
    bil_add_left, bil_smul_left, speedDisc]
  ring

lemma minSpeed_shift (p : V n) (r : ℝ) :
    minSpeed g t (p + r • t) = minSpeed g t p + r := by
  rw [minSpeed_eq, h.disc_shift, bil_add_left, bil_smul_left,
    add_right_comm, add_div, mul_div_cancel_right₀ _ h.neg.ne, minSpeed_eq]

lemma minCov_shift (p : V n) (r : ℝ) :
    minCov g t (p + r • t) = minCov g t p := by
  rw [minCov, h.minSpeed_shift, add_smul, add_sub_add_right_eq_sub, minCov]

lemma minVel_shift (p : V n) (r : ℝ) :
    minVel g t (p + r • t) = minVel g t p := by
  rw [minVel_eq, h.minCov_shift, minVel_eq]

lemma minSpeed_smul_time (r : ℝ) : minSpeed g t (r • t) = r := by
  simpa only [minSpeed_zero, zero_add] using h.minSpeed_shift 0 r

lemma minSpeed_zero_iff :
    minSpeed g t p = 0 ↔ bil g⁻¹ p p = 0 ∧ bil g⁻¹ t p ≤ 0 := by
  rw [bil_comm h.isSymm.inv t p, minSpeed_eq, div_eq_zero_iff, or_iff_left h.neg.ne,
    add_eq_zero_iff_neg_eq]
  constructor
  · intro he
    refine ⟨?_, neg_nonneg.mp (he.symm ▸ Real.sqrt_nonneg _)⟩
    have hs := Real.sq_sqrt (h.disc_nonneg p)
    rw [← he, neg_sq, speedDisc, eq_comm, sub_eq_self] at hs
    exact (mul_eq_zero.mp hs).resolve_left h.neg.ne
  · rintro ⟨he, hle⟩
    rw [speedDisc, he, mul_zero, sub_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hle]

lemma minSpeed_minCov (p : V n) : minSpeed g t (minCov g t p) = 0 := by
  rw [minCov, sub_eq_add_neg, ← neg_smul, h.minSpeed_shift, add_neg_cancel]

lemma minCov_null_all (p : V n) : bil g⁻¹ (minCov g t p) (minCov g t p) = 0 :=
  (h.minSpeed_zero_iff.mp (h.minSpeed_minCov p)).1

lemma bil_minCov (p : V n) : bil g⁻¹ t (minCov g t p) = -√(speedDisc g t p) := by
  rw [bil_comm h.isSymm.inv, minCov, bil_sub_left, bil_smul_left,
    minSpeed_eq, div_mul_cancel₀ _ h.neg.ne, sub_add_cancel_left]

lemma minSpeed_eq_iff :
    minSpeed g t p = r ↔
      bil g⁻¹ (p - r • t) (p - r • t) = 0 ∧ bil g⁻¹ t (p - r • t) ≤ 0 := by
  rw [← h.minSpeed_zero_iff, sub_eq_add_neg, ← neg_smul, h.minSpeed_shift,
    ← sub_eq_add_neg, sub_eq_zero]

lemma good : (Cone.ofTemporal g t).Good := h.good_ofTemporal h.neg

lemma temporal : (Cone.ofTemporal g t).temporal t :=
  Cone.ofTemporal_self h.toLorentz h.neg

lemma causal_iff :
    (Cone.ofTemporal g t).causal v ↔ bil g v v ≤ 0 ∧ 0 ≤ t ⬝ᵥ v :=
  Cone.ofTemporal_causal h.toLorentz h.neg

lemma mono_iff :
    (Cone.ofTemporal g t).mono p ↔ bil g⁻¹ p p ≤ 0 ∧ bil g⁻¹ t p ≤ 0 := by
  rw [h.good.mono_iff, Cone.ofTemporal_g, h.causal_iff, bil_neg_neg,
    bil_raise h.isSymm h.det_ne, dotProduct_neg, neg_nonneg]
  rfl

lemma temporal_iff :
    (Cone.ofTemporal g t).temporal p ↔ bil g⁻¹ p p < 0 ∧ bil g⁻¹ t p < 0 := by
  rw [h.good.temporal_iff, Cone.ofTemporal_g, Cone.ofTemporal_time, bil_neg_neg,
    bil_raise h.isSymm h.det_ne, dotProduct_neg, neg_pos]
  rfl

lemma minCov_mono (p : V n) : (Cone.ofTemporal g t).mono (minCov g t p) :=
  let hs := h.minSpeed_zero_iff.mp (h.minSpeed_minCov p)
  h.mono_iff.mpr ⟨hs.1.le, hs.2⟩

lemma minSpeed_le (p : V n) (hv : (Cone.ofTemporal g t).causal v) :
    minSpeed g t p * (t ⬝ᵥ v) ≤ p ⬝ᵥ v := by
  have hs := h.minCov_mono p v hv
  rw [minCov, sub_dotProduct, smul_dotProduct] at hs
  exact sub_nonneg.mp hs

lemma minSpeed_le_unit (p : V n) (hv : (Cone.ofTemporal g t).causal v)
    (hu : t ⬝ᵥ v = 1) :
    minSpeed g t p ≤ p ⬝ᵥ v := by
  simpa only [hu, mul_one] using h.minSpeed_le p hv

lemma data_of_dot (ht : t ⬝ᵥ v = 0) (hp : p ⬝ᵥ v ≠ 0) : SpeedData g t p := by
  refine ⟨h, ?_⟩
  rintro ⟨r, rfl⟩
  rw [smul_dotProduct, ht, smul_zero] at hp
  exact hp rfl

end SpeedMetric

/-! ### Unique optimizer (independent covectors) -/

namespace SpeedData

variable (h : SpeedData g t p)
include h

lemma disc_pos : 0 < speedDisc g t p := by
  rw [speedDisc, bil_comm h.isSymm.inv p t]
  exact sub_pos.mpr (h.inv.cauchy_lt h.neg h.indep)

lemma minCov_ne_zero : minCov g t p ≠ 0 :=
  sub_ne_zero.mpr fun he => h.indep ⟨_, he⟩

lemma minCov_null : bil g⁻¹ (minCov g t p) (minCov g t p) = 0 :=
  h.toSpeedMetric.minCov_null_all p

lemma minCov_neg : t ⬝ᵥ g⁻¹ *ᵥ minCov g t p < 0 := by
  rw [← bil, h.bil_minCov]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr h.disc_pos)

lemma minCov_raise :
    g⁻¹ *ᵥ minCov g t p = (t ⬝ᵥ g⁻¹ *ᵥ minCov g t p) • minVel g t p :=
  (smul_inv_smul₀ h.minCov_neg.ne _).symm

lemma minVel_unit : t ⬝ᵥ minVel g t p = 1 := by
  rw [minVel_eq, dotProduct_smul, smul_eq_mul]
  exact inv_mul_cancel₀ h.minCov_neg.ne

lemma minVel_ne_zero : minVel g t p ≠ 0 := by
  intro he
  have hu := h.minVel_unit
  rw [he, dotProduct_zero] at hu
  exact zero_ne_one hu

lemma minVel_null : bil g (minVel g t p) (minVel g t p) = 0 := by
  rw [minVel_eq, bil_smul_smul, bil_raise h.isSymm h.det_ne, h.minCov_null, mul_zero]

lemma minVel_causal : (Cone.ofTemporal g t).causal (minVel g t p) :=
  h.causal_iff.mpr ⟨h.minVel_null.le, zero_le_one.trans h.minVel_unit.ge⟩

lemma minCov_dot : minCov g t p ⬝ᵥ minVel g t p = 0 := by
  rw [minVel_eq, dotProduct_smul, ← bil, h.minCov_null, smul_zero]

lemma minVel_dot : p ⬝ᵥ minVel g t p = minSpeed g t p := by
  have hd := h.minCov_dot
  rwa [minCov, sub_dotProduct, smul_dotProduct, h.minVel_unit,
    smul_eq_mul, mul_one, sub_eq_zero] at hd

lemma eq_smul_minVel (hv : bil g v v ≤ 0)
    (he : minSpeed g t p * (t ⬝ᵥ v) = p ⬝ᵥ v) :
    v = (t ⬝ᵥ v) • minVel g t p := by
  have ho : bil g (minVel g t p) v = 0 := by
    rw [minVel_eq, bil_smul_left, bil_raise_left h.isSymm h.det_ne, minCov,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, he, sub_self, mul_zero]
  obtain ⟨r, rfl⟩ := h.collinear h.minVel_null.le h.minVel_ne_zero hv ho
  rw [dotProduct_smul, h.minVel_unit, smul_eq_mul r, mul_one]

lemma eq_minVel (hv : (Cone.ofTemporal g t).causal v) (hu : t ⬝ᵥ v = 1)
    (he : p ⬝ᵥ v = minSpeed g t p) :
    v = minVel g t p := by
  simpa only [hu, one_smul] using h.eq_smul_minVel hv.1 (by rw [hu, mul_one, he])

lemma minSpeed_lt (hv : (Cone.ofTemporal g t).time v) :
    minSpeed g t p * (t ⬝ᵥ v) < p ⬝ᵥ v := by
  have hs := h.good.mono_dot_pos (h.minCov_mono p) h.minCov_ne_zero hv
  rw [minCov, sub_dotProduct, smul_dotProduct] at hs
  exact sub_pos.mp hs

end SpeedData

/-! ### Minimum attained (general case) -/

namespace SpeedMetric

variable (h : SpeedMetric g t)
include h

lemma exists_min (p : V n) :
    ∃ v, (Cone.ofTemporal g t).causal v ∧ t ⬝ᵥ v = 1 ∧ p ⬝ᵥ v = minSpeed g t p := by
  by_cases hp : ∃ r : ℝ, p = r • t
  · obtain ⟨r, rfl⟩ := hp
    obtain ⟨v, hv, hu⟩ := h.good.exists_time_dot_one h.temporal
    refine ⟨v, h.good.causal_of_time hv, hu, ?_⟩
    rw [smul_dotProduct, hu, smul_eq_mul, mul_one, h.minSpeed_smul_time]
  · have hd : SpeedData g t p := ⟨h, hp⟩
    exact ⟨_, hd.minVel_causal, hd.minVel_unit, hd.minVel_dot⟩

lemma le_minSpeed_iff :
    r ≤ minSpeed g t p ↔ ∀ v, (Cone.ofTemporal g t).causal v →
      t ⬝ᵥ v = 1 → r ≤ p ⬝ᵥ v := by
  refine ⟨fun hr _ hv hu => hr.trans (h.minSpeed_le_unit _ hv hu), fun hr => ?_⟩
  obtain ⟨v, hv, hu, hp⟩ := h.exists_min p
  exact (hr v hv hu).trans hp.le

lemma mono_iff_minSpeed :
    (Cone.ofTemporal g t).mono p ↔ 0 ≤ minSpeed g t p := by
  refine ⟨fun hp => h.le_minSpeed_iff.mpr fun v hv _ => hp v hv, fun hs v hv => ?_⟩
  exact (mul_nonneg hs (h.temporal.mono v hv)).trans (h.minSpeed_le _ hv)

lemma temporal_iff_minSpeed :
    (Cone.ofTemporal g t).temporal p ↔ 0 < minSpeed g t p := by
  constructor
  · intro hp
    obtain ⟨v, hv, hu, he⟩ := h.exists_min p
    rw [← he]
    apply hp v hv
    rintro rfl
    rw [dotProduct_zero] at hu
    exact zero_ne_one hu
  · intro hs v hv hv0
    exact (mul_pos hs (h.temporal v hv hv0)).trans_le (h.minSpeed_le _ hv)

lemma add_minSpeed_le (p q : V n) :
    minSpeed g t p + minSpeed g t q ≤ minSpeed g t (p + q) := by
  apply h.le_minSpeed_iff.mpr
  intro v hv hu
  rw [add_dotProduct]
  exact add_le_add (h.minSpeed_le_unit _ hv hu) (h.minSpeed_le_unit _ hv hu)

lemma le_maxSpeed (p : V n) (hv : (Cone.ofTemporal g t).causal v) :
    p ⬝ᵥ v ≤ maxSpeed g t p * (t ⬝ᵥ v) := by
  rw [maxSpeed, neg_mul, ← neg_le_neg_iff, neg_neg, ← neg_dotProduct]
  exact h.minSpeed_le _ hv

lemma minSpeed_le_maxSpeed (p : V n) : minSpeed g t p ≤ maxSpeed g t p := by
  obtain ⟨v, hv, hu, hp⟩ := h.exists_min p
  simpa only [hp, hu, mul_one] using h.le_maxSpeed p hv

end SpeedMetric

/-! ### Coordinate time -/

namespace Sliced

variable [NeZero n] (h : Sliced g)
include h

lemma speedMetric : SpeedMetric g (Pi.single 0 1) :=
  ⟨h.toLorentz, h.bil_neg_single⟩

lemma speedData_of_dot (ht : v 0 = 0) (hp : p ⬝ᵥ v ≠ 0) :
    SpeedData g (Pi.single 0 1) p :=
  h.speedMetric.data_of_dot ((single_one_dotProduct ..).trans ht) hp

lemma minSpeed_zero_iff :
    minSpeed g (Pi.single 0 1) p = 0 ↔ bil g⁻¹ p p = 0 ∧ (g⁻¹ *ᵥ p) 0 ≤ 0 := by
  rw [h.speedMetric.minSpeed_zero_iff, bil_single_left]

lemma mono_iff :
    (Cone.ofSlice g).mono p ↔ bil g⁻¹ p p ≤ 0 ∧ (g⁻¹ *ᵥ p) 0 ≤ 0 := by
  rw [Cone.ofSlice_eq, h.speedMetric.mono_iff, bil_single_left]

lemma temporal_iff :
    (Cone.ofSlice g).temporal p ↔ bil g⁻¹ p p < 0 ∧ (g⁻¹ *ᵥ p) 0 < 0 := by
  rw [Cone.ofSlice_eq, h.speedMetric.temporal_iff, bil_single_left]

lemma mono_iff_minSpeed :
    (Cone.ofSlice g).mono p ↔ 0 ≤ minSpeed g (Pi.single 0 1) p := by
  rw [Cone.ofSlice_eq, h.speedMetric.mono_iff_minSpeed]

lemma temporal_iff_minSpeed :
    (Cone.ofSlice g).temporal p ↔ 0 < minSpeed g (Pi.single 0 1) p := by
  rw [Cone.ofSlice_eq, h.speedMetric.temporal_iff_minSpeed]

lemma minCov_mono (p : V n) : (Cone.ofSlice g).mono (minCov g (Pi.single 0 1) p) := by
  rw [Cone.ofSlice_eq]
  exact h.speedMetric.minCov_mono p

lemma minSpeed_le (p : V n) (hv : (Cone.ofSlice g).causal v) :
    minSpeed g (Pi.single 0 1) p * v 0 ≤ p ⬝ᵥ v := by
  rw [Cone.ofSlice_eq] at hv
  simpa only [single_one_dotProduct] using h.speedMetric.minSpeed_le p hv

lemma bil_inv_nonpos (hp : bil g⁻¹ p p ≤ 0) (hp' : (g⁻¹ *ᵥ p) 0 ≤ 0)
    (hq : bil g⁻¹ q q ≤ 0) (hq' : (g⁻¹ *ᵥ q) 0 ≤ 0) :
    bil g⁻¹ p q ≤ 0 :=
  h.good.mono_bil (h.mono_iff.mpr ⟨hp, hp'⟩) (h.mono_iff.mpr ⟨hq, hq'⟩)

end Sliced

namespace SpeedData

variable [NeZero n] (h : SpeedData g (Pi.single 0 1) p)
include h

lemma minCov_neg_zero : (g⁻¹ *ᵥ minCov g (Pi.single 0 1) p) 0 < 0 := by
  simpa only [single_one_dotProduct] using h.minCov_neg

lemma minCov_raise_zero :
    g⁻¹ *ᵥ minCov g (Pi.single 0 1) p =
      (g⁻¹ *ᵥ minCov g (Pi.single 0 1) p) 0 • minVel g (Pi.single 0 1) p := by
  simpa only [single_one_dotProduct] using h.minCov_raise

lemma minVel_zero : minVel g (Pi.single 0 1) p 0 = 1 := by
  simpa only [single_one_dotProduct] using h.minVel_unit

lemma minVel_slice_causal :
    (Cone.ofSlice g).causal (minVel g (Pi.single 0 1) p) := by
  rw [Cone.ofSlice_eq]
  exact h.minVel_causal

end SpeedData

section Spatial

variable {g : Mat (m+1) (m+1)} {p : V (m+1)}

lemma Sliced.speedData (h : Sliced g) (hp : sp p ≠ 0) :
    SpeedData g (Pi.single 0 1) p := by
  refine ⟨h.speedMetric, ?_⟩
  rintro ⟨r, rfl⟩
  exact hp (by rw [sp_smul, sp_single_zero, smul_zero])

lemma Sliced.speedData_tx (h : Sliced g) (t : ℝ) {x : V m} (hx : x ≠ 0) :
    SpeedData g (Pi.single 0 1) (tx t x) :=
  h.speedData (by rwa [sp_tx])

private lemma tx_shift (t : ℝ) (x : V m) :
    tx t x = tx 0 x + t • Pi.single 0 1 := by
  rw [← tx_single_zero, ← tx_smul, ← tx_add, mul_one, zero_add, smul_zero, add_zero]

lemma sp_minCov (g : Mat (m+1) (m+1)) (p : V (m+1)) :
    sp (minCov g (Pi.single 0 1) p) = sp p := by
  rw [minCov, sp_sub, sp_smul, sp_single_zero, smul_zero, sub_zero]

lemma minCov_tx_zero (g : Mat (m+1) (m+1)) (x : V m) :
    minCov g (Pi.single 0 1) (tx 0 x) =
      tx (-minSpeed g (Pi.single 0 1) (tx 0 x)) x := by
  rw [minCov, sub_eq_add_neg, ← neg_smul, ← tx_shift]

namespace Sliced

variable (h : Sliced g)
include h

lemma minSpeed_tx (t : ℝ) (x : V m) :
    minSpeed g (Pi.single 0 1) (tx t x) =
      t + minSpeed g (Pi.single 0 1) (tx 0 x) := by
  rw [tx_shift t, h.speedMetric.minSpeed_shift, add_comm]

lemma minCov_tx (t : ℝ) (x : V m) :
    minCov g (Pi.single 0 1) (tx t x) = minCov g (Pi.single 0 1) (tx 0 x) := by
  rw [tx_shift t, h.speedMetric.minCov_shift]

lemma minVel_tx (t : ℝ) (x : V m) :
    minVel g (Pi.single 0 1) (tx t x) = minVel g (Pi.single 0 1) (tx 0 x) := by
  rw [tx_shift t, h.speedMetric.minVel_shift]

lemma minSpeed_sp (p : V (m+1)) :
    minSpeed g (Pi.single 0 1) p =
      p 0 + minSpeed g (Pi.single 0 1) (tx 0 (sp p)) := by
  rw [← h.minSpeed_tx, tx_sp]

lemma minCov_sp (p : V (m+1)) :
    minCov g (Pi.single 0 1) (tx 0 (sp p)) = minCov g (Pi.single 0 1) p := by
  rw [← h.minCov_tx (p 0), tx_sp]

lemma minCov_sp_of_null (hp : bil g⁻¹ p p = 0) (hp' : (g⁻¹ *ᵥ p) 0 ≤ 0) :
    minCov g (Pi.single 0 1) (tx 0 (sp p)) = p := by
  rw [h.minCov_sp, minCov, h.minSpeed_zero_iff.mpr ⟨hp, hp'⟩, zero_smul, sub_zero]

lemma sp_ne_zero_of_null (hp : bil g⁻¹ p p = 0) (hp0 : p ≠ 0) : sp p ≠ 0 := by
  intro he
  have he' : p = p 0 • Pi.single 0 1 := by
    rw [← tx_single_zero, ← tx_smul, smul_zero, mul_one]
    exact (tx_sp p).symm.trans (congrArg _ he)
  rw [he', bil_smul_smul] at hp
  have hz : p 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_right h.bil_neg_single.ne)
  exact hp0 (he'.trans (by rw [hz, zero_smul]))

end Sliced
end Spatial

/-! ### Regularity and Hamiltonian derivative -/

section Topology

variable {X : Type*} {l : Filter X} {G : X → Mat n n} {T P : X → V n}

protected lemma Extensions.Filter.Tendsto.eventually_speedMetric
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t))
    (h : SpeedMetric g t) (hs : ∀ᶠ x in l, (G x).IsSymm) :
    ∀ᶠ x in l, SpeedMetric (G x) (T x) := by
  have hn := ((hg.matrix_inv h.det_ne).bil ht ht).eventually (gt_mem_nhds h.neg)
  filter_upwards [hg.eventually_lorentz h.toLorentz hs, hn] with x hx hx' using ⟨hx, hx'⟩

protected lemma Extensions.Filter.Tendsto.speedDisc
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t))
    (hp : Tendsto P l (𝓝 p)) (hd : g.det ≠ 0) :
    Tendsto (fun x => speedDisc (G x) (T x) (P x)) l (𝓝 (speedDisc g t p)) :=
  let hi := hg.matrix_inv hd
  ((hi.bil hp ht).pow 2).sub ((hi.bil ht ht).mul (hi.bil hp hp))

lemma SpeedMetric.data_of_disc_pos (h : SpeedMetric g t) (hd : 0 < speedDisc g t p) :
    SpeedData g t p := by
  refine ⟨h, ?_⟩
  rintro ⟨r, rfl⟩
  rw [speedDisc_smul_covector, speedDisc, sq (bil ..), sub_self, mul_zero] at hd
  exact lt_irrefl _ hd

protected lemma Extensions.Filter.Tendsto.eventually_speedData
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t)) (hp : Tendsto P l (𝓝 p))
    (h : SpeedData g t p) (hs : ∀ᶠ x in l, (G x).IsSymm) :
    ∀ᶠ x in l, SpeedData (G x) (T x) (P x) := by
  have hd := (hg.speedDisc ht hp h.det_ne).eventually (lt_mem_nhds h.disc_pos)
  filter_upwards [hg.eventually_speedMetric ht h.toSpeedMetric hs, hd] with x hx hx'
  exact hx.data_of_disc_pos hx'

protected lemma Extensions.Filter.Tendsto.minSpeed
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t))
    (hp : Tendsto P l (𝓝 p)) (h : SpeedMetric g t) :
    Tendsto (fun x => minSpeed (G x) (T x) (P x)) l (𝓝 (minSpeed g t p)) :=
  let hi := hg.matrix_inv h.det_ne
  ((hi.bil hp ht).add (hg.speedDisc ht hp h.det_ne).sqrt).div (hi.bil ht ht) h.neg.ne

protected lemma Extensions.Filter.Tendsto.minCov
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t))
    (hp : Tendsto P l (𝓝 p)) (h : SpeedMetric g t) :
    Tendsto (fun x => minCov (G x) (T x) (P x)) l (𝓝 (minCov g t p)) :=
  hp.sub ((hg.minSpeed ht hp h).smul ht)

protected lemma Extensions.Filter.Tendsto.minVel
    (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 t))
    (hp : Tendsto P l (𝓝 p)) (h : SpeedData g t p) :
    Tendsto (fun x => minVel (G x) (T x) (P x)) l (𝓝 (minVel g t p)) :=
  let hi := hg.matrix_inv h.det_ne
  let hc := hg.minCov ht hp h.toSpeedMetric
  ((hi.bil ht hc).inv₀ h.minCov_neg.ne).smul (hi.matrix_mulVec hc)

end Topology

section Smooth

variable {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → Mat n n} {T P : E → V n} {x : E} {s : Set E}

protected lemma Extensions.ContDiffWithinAt.minSpeed (hg : ContDiffWithinAt ℝ k G s x)
    (ht : ContDiffWithinAt ℝ k T s x) (hp : ContDiffWithinAt ℝ k P s x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffWithinAt ℝ k (fun x => minSpeed (G x) (T x) (P x)) s x :=
  let hi := hg.matrix_inv h.det_ne
  let ha := hi.bil ht ht
  let hb := hi.bil hp ht
  let hd := (hb.pow 2).sub (ha.mul (hi.bil hp hp))
  (hb.add (hd.sqrt h.disc_pos.ne')).div ha h.neg.ne

protected lemma Extensions.ContDiffWithinAt.minCov (hg : ContDiffWithinAt ℝ k G s x)
    (ht : ContDiffWithinAt ℝ k T s x) (hp : ContDiffWithinAt ℝ k P s x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffWithinAt ℝ k (fun x => minCov (G x) (T x) (P x)) s x :=
  hp.sub ((hg.minSpeed ht hp h).smul ht)

protected lemma Extensions.ContDiffWithinAt.minVel (hg : ContDiffWithinAt ℝ k G s x)
    (ht : ContDiffWithinAt ℝ k T s x) (hp : ContDiffWithinAt ℝ k P s x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffWithinAt ℝ k (fun x => minVel (G x) (T x) (P x)) s x :=
  let hi := hg.matrix_inv h.det_ne
  let hc := hg.minCov ht hp h
  ((hi.bil ht hc).inv h.minCov_neg.ne).smul (hi.matrix_mulVec hc)

protected lemma Extensions.ContDiffAt.minSpeed (hg : ContDiffAt ℝ k G x)
    (ht : ContDiffAt ℝ k T x) (hp : ContDiffAt ℝ k P x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffAt ℝ k (fun x => minSpeed (G x) (T x) (P x)) x :=
  ContDiffWithinAt.minSpeed hg ht hp h

protected lemma Extensions.ContDiffAt.minCov (hg : ContDiffAt ℝ k G x)
    (ht : ContDiffAt ℝ k T x) (hp : ContDiffAt ℝ k P x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffAt ℝ k (fun x => minCov (G x) (T x) (P x)) x :=
  ContDiffWithinAt.minCov hg ht hp h

protected lemma Extensions.ContDiffAt.minVel (hg : ContDiffAt ℝ k G x)
    (ht : ContDiffAt ℝ k T x) (hp : ContDiffAt ℝ k P x)
    (h : SpeedData (G x) (T x) (P x)) :
    ContDiffAt ℝ k (fun x => minVel (G x) (T x) (P x)) x :=
  ContDiffWithinAt.minVel hg ht hp h

lemma SpeedData.contDiffAt_minSpeed (h : SpeedData g t p) :
    ContDiffAt ℝ k (minSpeed g t) p :=
  contDiffAt_const.minSpeed contDiffAt_const contDiffAt_id h

lemma SpeedData.differentiableAt_minSpeed (h : SpeedData g t p) :
    DifferentiableAt ℝ (minSpeed g t) p :=
  h.contDiffAt_minSpeed.differentiableAt one_ne_zero

/-- The momentum derivative is given by the minimizing velocity.
Use that the linear form is a touching upper bound. -/
lemma SpeedData.fderiv_minSpeed (h : SpeedData g t p) (q : V n) :
    fderiv ℝ (minSpeed g t) p q = q ⬝ᵥ minVel g t p := by
  let L : V n →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((dotProductBilin ℝ ℝ).flip (minVel g t p))
  have hm : IsLocalMax (fun z => minSpeed g t z - L z) p := by
    refine Eventually.of_forall fun z => ?_
    change minSpeed g t z - L z ≤ minSpeed g t p - p ⬝ᵥ minVel g t p
    rw [h.minVel_dot, sub_self]
    exact sub_nonpos.mpr (h.minSpeed_le_unit z h.minVel_causal h.minVel_unit)
  have he := hm.hasFDerivAt_eq_zero
    (h.differentiableAt_minSpeed.hasFDerivAt.sub L.hasFDerivAt)
  exact DFunLike.congr_fun (sub_eq_zero.mp he) q

end Smooth

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
