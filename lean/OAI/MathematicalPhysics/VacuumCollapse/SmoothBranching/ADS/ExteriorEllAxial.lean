module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Axial coordinates (ADS)

Common conventions for stationary pilots, rings, Kerr chambers etc.
Cartesian coordinates on `V 4` are (time, spatial), with axis last spatial.
The order of **polar** coordinates in this file is **(t,z,r,y)**.

* t time
* z longitude, radians, right-handed
* r spatial radius
* y latitude, radians, −π/2<y<π/2

Use `ADS.Ax.polar` for polar → Cartesian, change of branch `shiftZ`.
`rev` is simultaneous reversal of t,z,y (not spatial antipode!).

Also short vector literals with low defeq cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped RealArith

section vec

variable {α : Type*}

/-- Short vector with cheap entry projections. -/
def vec3 (a b c : α) (i : Fin 3) : α :=
  bif i.val == 0 then a else bif i.val == 1 then b else c

/-- Short vector with cheap entry projections. -/
def vec4 (a b c d : α) (i : Fin 4) : α :=
  bif i.val == 0 then a else bif i.val == 1 then b else bif i.val == 2 then c else d

/-- Four rows. -/
def rows4 {ι : Type*} (a b c d : ι → α) : Matrix (Fin 4) ι α :=
  Matrix.of (vec4 a b c d)

variable (a b c d : α)

@[simp] lemma vec3_0 : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_1 : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_2 : vec3 a b c 2 = c := rfl

lemma vecExt3 {x y : Fin 3 → α}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i <;> assumption

@[simp] lemma vec3_eta (x : Fin 3 → α) : vec3 (x 0) (x 1) (x 2) = x :=
  vecExt3 rfl rfl rfl

@[simp] lemma vec4_0 : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_1 : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_2 : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_3 : vec4 a b c d 3 = d := rfl

lemma ext4 {x y : Fin 4 → α}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    x = y := by
  funext i
  fin_cases i <;> assumption

@[simp] lemma vec4_eta (x : Fin 4 → α) : vec4 (x 0) (x 1) (x 2) (x 3) = x :=
  ext4 rfl rfl rfl rfl

variable {ι : Type*} (e f g h : ι → α)

@[simp] lemma rows4_0 : rows4 e f g h 0 = e := rfl
@[simp] lemma rows4_1 : rows4 e f g h 1 = f := rfl
@[simp] lemma rows4_2 : rows4 e f g h 2 = g := rfl
@[simp] lemma rows4_3 : rows4 e f g h 3 = h := rfl

lemma rows4_apply (i : Fin 4) : rows4 e f g h i = vec4 e f g h i := rfl

end vec

namespace Ax

open scoped Real Matrix
open Real (sin cos)

abbrev srad (p : V 4) : ℝ := rad (sp p)

def cylrad (p : V 4) : ℝ := √(p 1 ^ 2 + p 2 ^ 2)

/-- Time covector (also the coordinate time vector). -/
def dt : V 4 := vec4 1 0 0 0

/-- Radial covector. -/
def dr (p : V 4) : V 4 :=
  tx 0 ((srad p)⁻¹ • sp p)

/-- Infinitesimal axial rotation (generator of longitude shifts). -/
def axis (p : V 4) : V 4 := vec4 0 (-p 2) (p 1) 0

/-- Time shift by t. Applies in Cartesian or polar coordinates. -/
def shiftT (t : ℝ) (p : V 4) : V 4 :=
  tx (p 0 + t) (sp p)

/-- Axial rotation through z radians. -/
def rot (z : ℝ) (p : V 4) : V 4 :=
  vec4 (p 0) (cos z * p 1 - sin z * p 2) (sin z * p 1 + cos z * p 2) (p 3)

def rotM (z : ℝ) : Mat 4 4 :=
  rows4
    (vec4 1 0 0 0)
    (vec4 0 (cos z) (-sin z) 0)
    (vec4 0 (sin z) (cos z) 0)
    (vec4 0 0 0 1)

/-- Simultaneous reversal of t,z,y (not spatial antipode). -/
def rev (p : V 4) : V 4 :=
  vec4 (-p 0) (p 1) (-p 2) (-p 3)

def revM : Mat 4 4 :=
  Matrix.diagonal (vec4 (-1) 1 (-1) (-1))

def shiftZ (z : ℝ) (q : V 4) : V 4 :=
  vec4 (q 0) (q 1 + z) (q 2) (q 3)

/-- Unit spatial direction. -/
def unit (z y : ℝ) : V 3 :=
  vec3 (cos y * cos z) (cos y * sin z) (sin y)

/-- Convert polar (t,z,r,y) to Cartesian. -/
def polar (q : V 4) : V 4 :=
  tx (q 0) (q 2 • unit (q 1) (q 3))

def polarDom : Set (V 4) :=
  {q | 0 < q 2 ∧ |q 3| < π / 2}

def latitude (p : V 4) : ℝ :=
  Real.arctan (p 3 / cylrad p)

/-- The branch centered at z (valid in `polarTarget z`). -/
def longitude (z : ℝ) (p : V 4) : ℝ :=
  z + Real.arctan (rot (-z) p 2 / rot (-z) p 1)

/-- Inverse of `polar` on `polarTarget z` into `polarPatch z`. -/
def polarInv (z : ℝ) (p : V 4) : V 4 :=
  vec4 (p 0) (longitude z p) (srad p) (latitude p)

def polarPatch (z : ℝ) : Set (V 4) :=
  {q | q ∈ polarDom ∧ |q 1 - z| < π / 2}

def polarTarget (z : ℝ) : Set (V 4) :=
  {p | 0 < rot (-z) p 1}

/-- Simultaneous reversal, polar coordinates version. -/
def polarRev (q : V 4) : V 4 :=
  vec4 (-q 0) (-q 1) (q 2) (-q 3)

/-- Explicit polar-to-Cartesian Jacobian. -/
def polarJac (q : V 4) : Mat 4 4 :=
  let z := q 1
  let r := q 2
  let y := q 3
  rows4
    (vec4 1 0 0 0)
    (vec4 0 (-r * cos y * sin z) (cos y * cos z) (-r * sin y * cos z))
    (vec4 0 (r * cos y * cos z) (cos y * sin z) (-r * sin y * sin z))
    (vec4 0 0 (sin y) (r * cos y))

/-- Pointwise time translation invariance. -/
def StationaryAt {α : Type*} (f : V 4 → α) (p : V 4) : Prop :=
  ∀ t, f (shiftT t p) = f p

/-- Invariance under time translations and axial rotations, for 2-tensors,
at a point in Cartesian coordinates. -/
structure ToricAt (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  time : StationaryAt g p
  axial : ∀ z, g (rot z p) = rotM z * g p * (rotM z)ᵀ

/-- Reversal invariance, for 2-tensors at a point. -/
def ReversibleAt (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  g (rev p) = revM * g p * revM

/-! ### Shifts, rotation and reversal -/

variable (z w s t : ℝ) (p q : V 4)

lemma dt_eq : dt = Pi.single 0 1 := by
  apply ext4 <;> rfl

@[simp] lemma dt_dotProduct : dt ⬝ᵥ p = p 0 := by
  rw [dt_eq, single_dotProduct, one_mul]

lemma dt_zero : dt 0 = 1 := rfl

lemma shiftT_eq_add_smul : shiftT t p = p + t • dt := by
  apply ext4
  · change p 0 + t = p 0 + t * 1; rw [mul_one]
  · change p 1 = p 1 + t * 0; simp
  · change p 2 = p 2 + t * 0; simp
  · change p 3 = p 3 + t * 0; simp

@[simp] lemma sp_shiftT : sp (shiftT t p) = sp p :=
  sp_tx ..

lemma srad_shiftT : srad (shiftT t p) = srad p :=
  congrArg rad (sp_shiftT t p)

lemma shiftT_add :
    shiftT (s + t) p = shiftT s (shiftT t p) := by
  unfold shiftT
  rw [tx_zero, sp_tx, add_comm s t, add_assoc]

@[simp] lemma shiftT_zero : shiftT 0 p = p := by
  unfold shiftT
  rw [add_zero, tx_sp]

lemma shiftZ_add :
    shiftZ (z + w) q = shiftZ z (shiftZ w q) := by
  refine ext4 rfl ?_ rfl rfl
  change q 1 + (z + w) = q 1 + w + z
  rw [add_comm z w, add_assoc]

@[simp] lemma shiftZ_zero : shiftZ 0 q = q :=
  ext4 rfl (show q 1 + 0 = q 1 from add_zero _) rfl rfl

@[simp] lemma rev_rev : rev (rev p) = p :=
  ext4 (neg_neg (p 0)) rfl (neg_neg (p 2)) (neg_neg (p 3))

@[simp] lemma rot_zero : rot 0 p = p := by
  simp [rot]

lemma rot_add : rot (z + w) p = rot z (rot w p) := by
  refine ext4 rfl ?_ ?_ rfl
  · simp only [rot, vec4_1, vec4_2, Real.cos_add, Real.sin_add]
    rarith
  · simp only [rot, vec4_1, vec4_2, Real.cos_add, Real.sin_add]
    rarith

@[simp] lemma rot_neg_rot : rot (-z) (rot z p) = p := by
  rw [← rot_add, neg_add_cancel, rot_zero]

@[simp] lemma rot_rot_neg : rot z (rot (-z) p) = p := by
  rw [← rot_add, add_neg_cancel, rot_zero]

lemma rot_injective : Function.Injective (rot z) :=
  Function.LeftInverse.injective (g := rot (-z)) (rot_neg_rot z)

lemma rev_rot : rev (rot z p) = rot (-z) (rev p) := by
  simp [rot, rev, add_comm]

lemma rev_shiftT : rev (shiftT t p) = shiftT (-t) (rev p) :=
  ext4 (neg_add (p 0) t) rfl rfl rfl

lemma rot_shiftT : rot z (shiftT t p) = shiftT t (rot z p) :=
  ext4 rfl rfl rfl rfl

@[simp] lemma rotM_mulVec : rotM z *ᵥ p = rot z p := by
  apply ext4 <;> simp [rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rot, sub_eq_add_neg]

@[simp] lemma revM_mulVec : revM *ᵥ p = rev p := by
  apply ext4 <;> simp [revM, Matrix.mulVec_diagonal, rev]

lemma rotM_add : rotM (z + w) = rotM z * rotM w := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, rotM_mulVec, rotM_mulVec, rotM_mulVec, rot_add]

@[simp] lemma rotM_zero : rotM 0 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [rotM_mulVec, rot_zero, Matrix.one_mulVec]

@[simp] lemma revM_mul_self : revM * revM = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, revM_mulVec, revM_mulVec, rev_rev, Matrix.one_mulVec]

@[simp] lemma transpose_rotM : (rotM z)ᵀ = rotM (-z) := by
  unfold rotM
  rw [Real.cos_neg, Real.sin_neg, neg_neg]
  apply ext4 <;> apply ext4 <;> rfl

@[simp] lemma transpose_revM : revMᵀ = revM := by
  simp [revM]

/-! ### Radii -/

lemma srad_nonneg : 0 ≤ srad p := rad_nonneg _

lemma cylrad_nonneg : 0 ≤ cylrad p := Real.sqrt_nonneg _

lemma srad_sq : srad p ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  rw [srad, rad_sq, dotProduct, Fin.sum_univ_three, sq, sq, sq]
  rfl

lemma cylrad_sq : cylrad p ^ 2 = p 1 ^ 2 + p 2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma srad_sq' : srad p ^ 2 = cylrad p ^ 2 + p 3 ^ 2 := by
  rw [srad_sq, cylrad_sq]

lemma cylrad_le : cylrad p ≤ srad p :=
  (sq_le_sq₀ (cylrad_nonneg _) (srad_nonneg _)).mp (by
    rw [srad_sq']
    exact le_add_of_nonneg_right (sq_nonneg _))

lemma cylrad_shiftT : cylrad (shiftT t p) = cylrad p := rfl

@[simp] lemma cylrad_rev : cylrad (rev p) = cylrad p := by
  simp [cylrad, rev]

@[simp] lemma srad_rev : srad (rev p) = srad p := by
  rw [← sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _), srad_sq', srad_sq', cylrad_rev]
  simp [rev]

@[simp] lemma cylrad_rot : cylrad (rot z p) = cylrad p := by
  rw [← sq_eq_sq₀ (cylrad_nonneg _) (cylrad_nonneg _), cylrad_sq, cylrad_sq]
  simp only [rot, vec4_1, vec4_2]
  rarith [Real.sin_sq_add_cos_sq z * (p 1 ^ 2 + p 2 ^ 2)]

@[simp] lemma srad_rot : srad (rot z p) = srad p := by
  rw [← sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _), srad_sq', srad_sq', cylrad_rot]
  rfl

/-! ### Polar maps -/

@[simp] lemma rad_unit (y : ℝ) : rad (unit z y) = 1 := by
  rw [rad_eq_one, dotProduct, Fin.sum_univ_three]
  simp only [unit, vec3_0, vec3_1, vec3_2]
  rarith [Real.sin_sq_add_cos_sq z * (cos y ^ 2), Real.sin_sq_add_cos_sq y]

lemma polar_eq : polar q =
    vec4 (q 0)
      (q 2 * (cos (q 3) * cos (q 1)))
      (q 2 * (cos (q 3) * sin (q 1)))
      (q 2 * sin (q 3)) :=
  ext4 rfl rfl rfl rfl

@[simp] lemma polar_zero : polar q 0 = q 0 := rfl

lemma polar_shiftT : polar (shiftT t q) = shiftT t (polar q) :=
  ext4 rfl rfl rfl rfl

lemma polar_shiftZ : polar (shiftZ z q) = rot z (polar q) := by
  rw [polar_eq, polar_eq]
  simp only [rot, shiftZ, vec4_0, vec4_1, vec4_2, vec4_3, Real.sin_add, Real.cos_add]
  congr 1 <;> rarith

lemma polar_polarRev : polar (polarRev q) = rev (polar q) := by
  simp [polar_eq, polarRev, rev]

lemma polar_shiftZ_period (k : ℤ) :
    polar (shiftZ (k * (2 * π)) q) = polar q := by
  simp [polar_eq, shiftZ]

variable {p q}

lemma polarDom_shiftT : shiftT t q ∈ polarDom ↔ q ∈ polarDom := Iff.rfl

lemma polarDom_shiftZ : shiftZ z q ∈ polarDom ↔ q ∈ polarDom := Iff.rfl

lemma polarDom_polarRev : polarRev q ∈ polarDom ↔ q ∈ polarDom := by
  simp [polarDom, polarRev]

lemma srad_polar (h : q ∈ polarDom) : srad (polar q) = q 2 := by
  rw [srad, polar, sp_tx, rad_smul, rad_unit, mul_one, abs_of_pos h.1]

lemma cos_pos (h : q ∈ polarDom) : 0 < cos (q 3) :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp h.2)

lemma cylrad_polar (h : q ∈ polarDom) :
    cylrad (polar q) = q 2 * cos (q 3) := by
  rw [← sq_eq_sq₀ (cylrad_nonneg _) (mul_nonneg h.1.le (cos_pos h).le), cylrad_sq]
  simp only [polar_eq, vec4_1, vec4_2]
  rarith [Real.sin_sq_add_cos_sq (q 1) * ((q 2 * cos (q 3)) ^ 2)]

lemma cylrad_polar_pos (h : q ∈ polarDom) : 0 < cylrad (polar q) :=
  (cylrad_polar h).symm ▸ mul_pos h.1 (cos_pos h)

private lemma atan {r y : ℝ} (hr : 0 < r) (hy : |y| < π / 2) :
    Real.arctan (r * sin y / (r * cos y)) = y := by
  rw [mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (abs_lt.mp hy).1 (abs_lt.mp hy).2

lemma latitude_polar (h : q ∈ polarDom) : latitude (polar q) = q 3 := by
  rw [latitude, cylrad_polar h]
  exact atan h.1 h.2

lemma polar_eq_polar_iff (h : q ∈ polarDom) (h' : p ∈ polarDom) :
    polar q = polar p ↔ ∃ k : ℤ, p = shiftZ (k * (2 * π)) q := by
  constructor
  · intro e
    have er : p 2 = q 2 := by rw [← srad_polar h', ← e, srad_polar h]
    have ey : p 3 = q 3 := by rw [← latitude_polar h', ← e, latitude_polar h]
    have hz := congrArg (fun x => rot (-(q 1)) x 1) e
    simp only [← polar_shiftZ] at hz
    simp only [polar_eq, shiftZ, vec4_1, vec4_2, vec4_3, add_neg_cancel,
      Real.cos_zero, er, ey] at hz
    replace hz := mul_left_cancel₀ (cos_pos h).ne' (mul_left_cancel₀ h.1.ne' hz)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hz.symm
    refine ⟨k, ext4 (congrFun e.symm 0) ?_ er ey⟩
    change p 1 = q 1 + _
    rw [hk]
    rarith
  · rintro ⟨k, rfl⟩
    exact (polar_shiftZ_period q k).symm

variable {z}

lemma polar_maps (h : q ∈ polarPatch z) : polar q ∈ polarTarget z := by
  have hz : 0 < cos (q 1 + -z) := Real.cos_pos_of_mem_Ioo (abs_lt.mp h.2)
  change 0 < rot (-z) (polar q) 1
  rw [← polar_shiftZ]
  exact mul_pos h.1.1 (mul_pos (cos_pos h.1) hz)

lemma longitude_polar (h : q ∈ polarPatch z) :
    longitude z (polar q) = q 1 := by
  rw [longitude, ← polar_shiftZ]
  change z + Real.arctan ((q 2 * (cos (q 3) * sin (q 1 - z))) /
    (q 2 * (cos (q 3) * cos (q 1 - z)))) = q 1
  rw [← mul_assoc, ← mul_assoc, atan (mul_pos h.1.1 (cos_pos h.1)) h.2, add_sub_cancel]

lemma polarInv_polar (h : q ∈ polarPatch z) : polarInv z (polar q) = q :=
  ext4 rfl (longitude_polar h) (srad_polar h.1) (latitude_polar h.1)

private lemma atan_bound (s : ℝ) : |Real.arctan s| < π / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

lemma cylrad_pos_of_target (h : p ∈ polarTarget z) : 0 < cylrad p := by
  have hp : 0 < rot (-z) p 1 := h
  rw [← cylrad_rot (-z) p, ← sq_lt_sq₀ le_rfl (cylrad_nonneg _), cylrad_sq]
  rarith [hp * hp, sq_nonneg (rot (-z) p 2)]

lemma srad_pos_of_target (h : p ∈ polarTarget z) : 0 < srad p :=
  (cylrad_pos_of_target h).trans_le (cylrad_le _)

lemma polarInv_maps (h : p ∈ polarTarget z) : polarInv z p ∈ polarPatch z := by
  refine ⟨⟨srad_pos_of_target h, atan_bound _⟩, ?_⟩
  simp only [polarInv, longitude, vec4_1, add_sub_cancel_left]
  exact atan_bound _

private lemma atan_right {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (he : r ^ 2 = a ^ 2 + b ^ 2) :
    r * cos (Real.arctan (b/a)) = a ∧ r * sin (Real.arctan (b/a)) = b := by
  let y := Real.arctan (b/a)
  change r * cos y = a ∧ r * sin y = b
  have hc : 0 < cos y := Real.cos_arctan_pos _
  have ht : Real.tan y = b/a := Real.tan_arctan _
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' ha.ne'] at ht
  have hc' : r * cos y = a := by
    rw [← sq_eq_sq₀ (mul_nonneg hr hc.le) ha.le]
    rarith [ht * (a * sin y + b * cos y), he * (cos y ^ 2),
      Real.sin_sq_add_cos_sq y * (a ^ 2)]
  refine ⟨hc', mul_left_cancel₀ ha.ne' ?_⟩
  rarith [ht * r, hc' * b]

lemma polar_polarInv (h : p ∈ polarTarget z) : polar (polarInv z p) = p := by
  have hy : srad p * cos (latitude p) = cylrad p ∧ srad p * sin (latitude p) = p 3 :=
    atan_right (cylrad_pos_of_target h) (srad_nonneg _) (srad_sq' p)
  have hz : cylrad p * cos (longitude z p + -z) = rot (-z) p 1 ∧
      cylrad p * sin (longitude z p + -z) = rot (-z) p 2 := by
    rw [longitude, add_comm z, add_assoc, add_neg_cancel, add_zero]
    have hh := cylrad_sq (rot (-z) p)
    rw [cylrad_rot] at hh
    exact atan_right h (cylrad_nonneg _) hh
  apply rot_injective (-z)
  rw [← polar_shiftZ, polar_eq]
  refine ext4 rfl ?_ ?_ hy.2
  · change srad p * (cos (latitude p) * cos (longitude z p + -z)) = _
    rw [← mul_assoc, hy.1, hz.1]
  · change srad p * (cos (latitude p) * sin (longitude z p + -z)) = _
    rw [← mul_assoc, hy.1, hz.2]

lemma exists_target (h : 0 < cylrad p) :
    ∃ z ∈ ({0, π/2, π, - (π/2)} : Set ℝ), p ∈ polarTarget z := by
  rcases lt_trichotomy 0 (p 1) with h1 | h1 | h1
  · exact ⟨0, by simp, by simpa [polarTarget]⟩
  · rcases lt_trichotomy 0 (p 2) with h2 | h2 | h2
    · exact ⟨π/2, by simp, by simpa [polarTarget, rot]⟩
    · have he := cylrad_sq p
      rw [← h1, ← h2] at he
      exfalso
      rarith [he, h * h]
    · exact ⟨-(π/2), by simp, by simpa [polarTarget, rot]⟩
  · exact ⟨π, by simp, by simpa [polarTarget, rot]⟩

lemma exists_polar (h : 0 < cylrad p) : ∃ q ∈ polarDom, polar q = p := by
  obtain ⟨z, _, hz⟩ := exists_target h
  exact ⟨polarInv z p, (polarInv_maps hz).1, polar_polarInv hz⟩

end Ax

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞ω}

lemma contDiff_vec3 {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ k f0)
    (h1 : ContDiff ℝ k f1)
    (h2 : ContDiff ℝ k f2) :
    ContDiff ℝ k (fun y => vec3 (f0 y) (f1 y) (f2 y)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma contDiffAt_vec3 {f0 f1 f2 : E → ℝ} {x : E}
    (h0 : ContDiffAt ℝ k f0 x)
    (h1 : ContDiffAt ℝ k f1 x)
    (h2 : ContDiffAt ℝ k f2 x) :
    ContDiffAt ℝ k (fun y => vec3 (f0 y) (f1 y) (f2 y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma contDiff_vec4 {f0 f1 f2 f3 : E → ℝ}
    (h0 : ContDiff ℝ k f0)
    (h1 : ContDiff ℝ k f1)
    (h2 : ContDiff ℝ k f2)
    (h3 : ContDiff ℝ k f3) :
    ContDiff ℝ k (fun y => vec4 (f0 y) (f1 y) (f2 y) (f3 y)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma contDiffAt_vec4 {f0 f1 f2 f3 : E → ℝ} {x : E}
    (h0 : ContDiffAt ℝ k f0 x)
    (h1 : ContDiffAt ℝ k f1 x)
    (h2 : ContDiffAt ℝ k f2 x)
    (h3 : ContDiffAt ℝ k f3 x) :
    ContDiffAt ℝ k (fun y => vec4 (f0 y) (f1 y) (f2 y) (f3 y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

namespace Ax
open Extensions

/-! ### Smoothness -/

open scoped Real Matrix
open Real (sin cos)
variable {p q : V 4} {z : ℝ}

lemma continuous_srad : Continuous srad := continuous_rad.comp continuous_sp

lemma contDiffAt_srad (h : 0 < srad p) : ContDiffAt ℝ k srad p :=
  (contDiffAt_rad (rad_pos_iff.mp h)).comp p contDiff_sp.contDiffAt

private lemma ev (i : Fin 4) : ContDiff ℝ k (fun p : V 4 => p i) :=
  contDiff_apply ℝ ℝ i

lemma contDiff_axis : ContDiff ℝ k axis :=
  contDiff_vec4 contDiff_const (ev 2).neg (ev 1) contDiff_const

lemma contDiffAt_dr (h : 0 < srad p) : ContDiffAt ℝ k dr p :=
  contDiffAt_const.tx (((contDiffAt_srad h).inv h.ne').smul contDiff_sp.contDiffAt)

lemma contDiff_rev : ContDiff ℝ k rev :=
  contDiff_vec4 (ev 0).neg (ev 1) (ev 2).neg (ev 3).neg

lemma contDiff_shiftZ (z : ℝ) : ContDiff ℝ k (shiftZ z) :=
  contDiff_vec4 (ev 0) ((ev 1).add contDiff_const) (ev 2) (ev 3)

lemma contDiff_shiftT (t : ℝ) : ContDiff ℝ k (shiftT t) :=
  ((ev 0).add contDiff_const).tx contDiff_sp

lemma contDiff_rot {z : E → ℝ} {P : E → V 4}
    (hz : ContDiff ℝ k z) (hp : ContDiff ℝ k P) : ContDiff ℝ k (fun x => rot (z x) (P x)) :=
  let h := contDiff_pi.mp hp
  contDiff_vec4 (h 0) ((hz.cos.mul (h 1)).sub (hz.sin.mul (h 2)))
    ((hz.sin.mul (h 1)).add (hz.cos.mul (h 2))) (h 3)

lemma contDiff_rot_const (z : ℝ) : ContDiff ℝ k (rot z) :=
  contDiff_rot contDiff_const contDiff_id

lemma contDiff_unit {z y : E → ℝ}
    (hz : ContDiff ℝ k z) (hy : ContDiff ℝ k y) : ContDiff ℝ k (fun x => unit (z x) (y x)) :=
  contDiff_vec3 (hy.cos.mul hz.cos) (hy.cos.mul hz.sin) hy.sin

lemma contDiff_polar : ContDiff ℝ k polar :=
  (ev 0).tx ((ev 2).smul (contDiff_unit (ev 1) (ev 3)))

lemma continuous_cylrad : Continuous cylrad :=
  (((ev (k := 0) 1).pow 2).add ((ev 2).pow 2)).continuous.sqrt

lemma contDiffAt_cylrad (h : 0 < cylrad p) : ContDiffAt ℝ k cylrad p := by
  refine (((ev 1).pow 2).add ((ev 2).pow 2)).contDiffAt.sqrt ?_
  rw [← cylrad_sq]
  exact pow_ne_zero _ h.ne'

lemma contDiffAt_latitude (h : 0 < cylrad p) : ContDiffAt ℝ ∞ latitude p :=
  ((ev 3).contDiffAt.div (contDiffAt_cylrad h) h.ne').arctan

lemma contDiffAt_longitude (h : p ∈ polarTarget z) : ContDiffAt ℝ ∞ (longitude z) p :=
  let d := contDiff_pi.mp (contDiff_rot_const (k := ∞) (-z))
  contDiffAt_const.add
    ((d 2).contDiffAt.div (d 1).contDiffAt (ne_of_gt h)).arctan

lemma contDiffAt_polarInv (h : p ∈ polarTarget z) : ContDiffAt ℝ ∞ (polarInv z) p :=
  contDiffAt_vec4 (ev 0).contDiffAt (contDiffAt_longitude h)
    (contDiffAt_srad (srad_pos_of_target h)) (contDiffAt_latitude (cylrad_pos_of_target h))

lemma isOpen_polarDom : IsOpen polarDom :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _).abs continuous_const)

lemma isOpen_polarPatch : IsOpen (polarPatch z) :=
  isOpen_polarDom.inter (isOpen_lt ((continuous_apply _).sub continuous_const).abs
    continuous_const)

lemma isOpen_polarTarget : IsOpen (polarTarget z) :=
  isOpen_lt continuous_const
    ((continuous_apply _).comp (contDiff_rot_const (k := 0) _).continuous)

/-! ### Derivatives -/

lemma fderiv_srad (h : 0 < srad p) (v : V 4) :
    fderiv ℝ srad p v = dr p ⬝ᵥ v := by
  have hs := rad_pos_iff.mp h
  change fderiv ℝ (rad ∘ spCLM 3) p v = _
  rw [fderiv_comp p (differentiableAt_rad (show spCLM 3 p ≠ 0 from hs)) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv, ContinuousLinearMap.comp_apply, spCLM_apply, spCLM_apply, fderiv_rad hs]
  change _ = tx 0 (dir (sp p)) ⬝ᵥ v
  conv_rhs =>
    rw [dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add]
    simp only [tx_succ]
  rfl

lemma pd_srad (h : 0 < srad p) (i : Fin 4) : pd i srad p = dr p i := by
  rw [pd, fderiv_srad h, dotProduct_single, mul_one]

lemma polar_deriv {f : ℝ → V 4} {v : V 4} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => polar (f s)) (polarJac (f t) *ᵥ v) t := by
  have g := hasDerivAt_pi.mp h
  rw [hasDerivAt_pi]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  intro i
  fin_cases i
  · refine (g 0).congr_deriv ?_
    simp [polarJac]
  · refine ((g 2).fun_mul ((g 3).cos.fun_mul (g 1).cos)).congr_deriv ?_
    simp [polarJac]
    rarith
  · refine ((g 2).fun_mul ((g 3).cos.fun_mul (g 1).sin)).congr_deriv ?_
    simp [polarJac]
    rarith
  · refine ((g 2).fun_mul (g 3).sin).congr_deriv ?_
    simp [polarJac]
    rarith

lemma fderiv_polar (q v : V 4) :
    fderiv ℝ polar q v = polarJac q *ᵥ v := by
  have h : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have d := ((contDiff_polar (k := 1)).differentiable one_ne_zero (q + (0:ℝ) • v)).hasFDerivAt
  have e := (d.comp_hasDerivAt (f := fun s : ℝ => q + s • v) 0 h).unique (polar_deriv h)
  rwa [zero_smul, add_zero] at e

lemma jacmat_polar (q : V 4) : jacmat polar q = polarJac q := by
  ext i j
  rw [jacmat_apply, pd, fderiv_polar, Matrix.mulVec_single_one]
  rfl

private lemma det_row_zero (A : Mat 4 4) (h : A 0 = dt) :
    A.det =
      A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
        A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
        A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [h, dt, vec4_0, vec4_1, vec4_2, vec4_3, mul_zero, zero_mul, add_zero,
    mul_one, Fin.val_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  rfl

lemma det_polarJac (q : V 4) : (polarJac q).det = -(q 2 ^ 2 * cos (q 3)) := by
  rw [det_row_zero _ rfl]
  simp [polarJac]
  rarith [Real.sin_sq_add_cos_sq (q 1) *
      (q 2 ^ 2 * cos (q 3) * (sin (q 3) ^ 2 + cos (q 3) ^ 2)),
    Real.sin_sq_add_cos_sq (q 3) * (q 2 ^ 2 * cos (q 3))]

lemma det_polar_ne (h : q ∈ polarDom) : (jacmat polar q).det ≠ 0 := by
  rw [jacmat_polar, det_polarJac]
  exact neg_ne_zero.mpr (mul_pos (sq_pos_of_pos h.1) (cos_pos h)).ne'

lemma det_rotM (z : ℝ) : (rotM z).det = 1 := by
  rw [det_row_zero _ rfl]
  simp [rotM]
  rarith [Real.sin_sq_add_cos_sq z]

lemma det_revM : revM.det = -1 := by
  rw [revM, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

private lemma jacmat_linear (A : Mat 4 4) (p : V 4) :
    jacmat (fun v => A *ᵥ v) p = A := by
  ext i j
  change pd j (matCL 4 4 A) p i = _
  rw [pd_clm]
  change (A *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

lemma jacmat_rot (z : ℝ) (p : V 4) : jacmat (rot z) p = rotM z := by
  simpa only [rotM_mulVec] using jacmat_linear (rotM z) p

lemma jacmat_rev (p : V 4) : jacmat rev p = revM := by
  simpa only [revM_mulVec] using jacmat_linear revM p

lemma rot_deriv (z : ℝ) (p : V 4) :
    HasDerivAt (fun t => rot t p) (axis (rot z p)) z := by
  have c := Real.hasDerivAt_cos z
  have s := Real.hasDerivAt_sin z
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const z (p 0)
  · refine ((c.mul_const (p 1)).sub (s.mul_const (p 2))).congr_deriv ?_
    change _ = -(sin z * p 1 + cos z * p 2)
    rarith
  · refine ((s.mul_const (p 1)).add (c.mul_const (p 2))).congr_deriv ?_
    change _ = cos z * p 1 - sin z * p 2
    rarith
  · exact hasDerivAt_const z (p 3)

private lemma jacmat_translate (p w : V 4) : jacmat (fun v => v + w) p = 1 := by
  ext i j
  change pd j (fun v => id v + w) p i = _
  rw [pd_add_const, pd_id, Matrix.one_apply, Pi.single_apply]

lemma jacmat_shiftT (t : ℝ) (p : V 4) : jacmat (shiftT t) p = 1 := by
  rw [funext (shiftT_eq_add_smul t), jacmat_translate]

lemma jacmat_shiftZ (z : ℝ) (q : V 4) : jacmat (shiftZ z) q = 1 := by
  have e : shiftZ z = fun v => v + vec4 0 z 0 0 := by
    funext v
    apply ext4 <;> simp [shiftZ]
  rw [e, jacmat_translate]

end Ax

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
