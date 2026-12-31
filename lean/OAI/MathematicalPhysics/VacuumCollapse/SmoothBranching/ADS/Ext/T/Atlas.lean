module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chart for the group of tori

Coordinates in unscaled compact units, based at equatorial radius
`3 + photonWidth * ridgeR`. We share a single chart across the tori in the group;
in particular, the fiber frame doesn't change with the choice of torus.
For the meridian frame (ADS `ttorus`) we choose isothermal coordinates,
with orthonormal axes at our origin.

* compact Cartesian as in `AxK`
* polar `(t,z,r,y)`
* here `(u,v,x₀,x₁)`:
  * meridian directions outward, north
  * at the origin both fiber directions null, paired to +1;
    the u-vector future prograde (A), v-vector past (retrograde beam B)
  * the time component of the frame (`±tick`) has equal magnitude on the two beams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped KArith

section

open ZoomCalc
open scoped Matrix

section Blocks

variable {α : Type*}

def vec2 (a b : α) (i : Fin 2) : α :=
  bif i.val == 0 then a else b

def top2 (p : Fin 4 → α) := vec2 (p 0) (p 1)
def bot2 (p : Fin 4 → α) := vec2 (p 2) (p 3)
def stack2 (v w : Fin 2 → α) : Fin 4 → α := vec4 (v 0) (v 1) (w 0) (w 1)

@[simp] lemma vec2_zero (a b : α) : vec2 a b 0 = a := rfl
@[simp] lemma vec2_one (a b : α) : vec2 a b 1 = b := rfl

lemma ext2 {x y : Fin 2 → α} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  funext i
  fin_cases i <;> assumption

@[simp] lemma vec2_eta (x : Fin 2 → α) : vec2 (x 0) (x 1) = x := ext2 rfl rfl

@[simp] lemma stack2_eta (p : Fin 4 → α) : stack2 (top2 p) (bot2 p) = p :=
  ext4 rfl rfl rfl rfl

@[simp] lemma top2_stack2 (x y : Fin 2 → α) : top2 (stack2 x y) = x := vec2_eta x
@[simp] lemma bot2_stack2 (x y : Fin 2 → α) : bot2 (stack2 x y) = y := vec2_eta y

section
variable [Semiring α]
variable (a b c d : Matrix (Fin 2) (Fin 2) α)

def diag2 (a b : Matrix (Fin 2) (Fin 2) α) : Matrix (Fin 4) (Fin 4) α :=
  rows4 (stack2 (a 0) 0) (stack2 (a 1) 0) (stack2 0 (b 0)) (stack2 0 (b 1))

lemma diag2_mulVec (p : Fin 4 → α) :
    diag2 a b *ᵥ p = stack2 (a *ᵥ top2 p) (b *ᵥ bot2 p) := by
  have h (x y : Fin 2 → α) : stack2 x y ⬝ᵥ p = x ⬝ᵥ top2 p + y ⬝ᵥ bot2 p := by
    simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, stack2, top2, bot2, add_assoc]
  have t (x : Fin 2 → α) : stack2 x 0 ⬝ᵥ p = x ⬝ᵥ top2 p := by simp [h]
  have s (y : Fin 2 → α) : stack2 0 y ⬝ᵥ p = y ⬝ᵥ bot2 p := by simp [h]
  exact ext4 (t _) (t _) (s _) (s _)

lemma diag2_transpose : (diag2 a b)ᵀ = diag2 aᵀ bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma diag2_mul : diag2 a b * diag2 c d = diag2 (a * c) (b * d) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, diag2_mulVec, diag2_mulVec, top2_stack2, bot2_stack2,
    diag2_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end

end Blocks

section
variable [Zoom] {A : Type}

section
variable [Arcs A] {U : Set A}

lemma hol_top2 {f : A → KV 4} (h : Hol f U) :
    Hol (fun x => top2 (f x)) U := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1

lemma hol_bot2 {f : A → KV 4} (h : Hol f U) :
    Hol (fun x => bot2 (f x)) U := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact h.apply 2
  · exact h.apply 3

lemma hol_stack2 {f g : A → KV 2} (h : Hol f U) (k : Hol g U) :
    Hol (fun x => stack2 (f x) (g x)) U := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact k.apply 0
  · exact k.apply 1

end

section
variable {R : Type} [Reps A R] {U : Set A}

lemma lifts_top2 {f : A → KV 4} (h : LiftsOn f U) :
    LiftsOn (fun x => top2 (f x)) U := by
  rw [LiftsOn.pi_iff]
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1

lemma lifts_bot2 {f : A → KV 4} (h : LiftsOn f U) :
    LiftsOn (fun x => bot2 (f x)) U := by
  rw [LiftsOn.pi_iff]
  intro i
  fin_cases i
  · exact h.apply 2
  · exact h.apply 3

lemma lifts_stack2 {f g : A → KV 2} (h : LiftsOn f U) (k : LiftsOn g U) :
    LiftsOn (fun x => stack2 (f x) (g x)) U := by
  rw [LiftsOn.pi_iff]
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact k.apply 0
  · exact k.apply 1

end

end

namespace Atlas

variable [Request] [Design] [Block]

def rad : K := 3 + sZ * K.real ridgeR
def spin : K := K.real (√3) * sZ / 2
def delta (r : K) : K := KerrK.delta spin r

/-- Positive isotropic radial coordinate (normalization twice the usual one). -/
def iso (r : K) : K := r - 1 + (delta r).sqrt

def amp (x : K) : K := iso rad * (x / rad).exp

def radius (x : K) : K := 1 + (amp x + (1 - spin ^ 2) / amp x) / 2
def distance (r : K) : K := rad * (iso r / iso rad).log

def mer (x : KV 2) : KV 2 := vec2 (radius (x 0)) (x 1 / rad)
def unmer (q : KV 2) : KV 2 := vec2 (distance (q 0)) (rad * q 1)

def scaleR (x : K) : K := (delta (radius x)).sqrt / rad
def merJac (x : KV 2) : KMat 2 2 := Matrix.diagonal (vec2 (scaleR (x 0)) rad⁻¹)

/-- Squared axial orbit length per radian at the origin. -/
def axial : K := rad ^ 2 + spin ^ 2 + 2 / rad * spin ^ 2

def omega (i : Hand) : K :=
  (2 / rad * spin +
    (if i = 0 then (delta rad).sqrt else -(delta rad).sqrt)) / axial

def tick : K := (axial / delta rad / 2).sqrt

def frame : KMat 2 2 := Matrix.of (vec2
  (vec2 tick (-tick))
  (vec2 (tick * omega 0) (-tick * omega 1)))

def polar (p : KV 4) : KV 4 := stack2 (frame *ᵥ top2 p) (mer (bot2 p))
def unpolar (q : KV 4) : KV 4 := stack2 (frame⁻¹ *ᵥ top2 q) (unmer (bot2 q))

def polarJac (p : KV 4) : KMat 4 4 := diag2 frame (merJac (bot2 p))

def chart (p : KV 4) : KV 4 := AxK.polar (polar p)
def chartJac (p : KV 4) : KMat 4 4 := AxK.polarJac (polar p) * polarJac p
def chartBack (z : K) (q : KV 4) : KV 4 := unpolar (AxK.polarInv z q)

/-- The meridian conformal coefficient. -/
def factor (x : KV 2) : K :=
  KerrK.sigmaPolar spin (mer x 0) (mer x 1) / rad ^ 2

/-- Kerr fiber block in polar coordinates. -/
def fiberPolar (r y : K) : KMat 2 2 :=
  let c := y.cos ^ 2
  let S := 2 * r / KerrK.sigmaPolar spin r y
  Matrix.of (vec2
    (vec2 (-1 + S) (-S * spin * c))
    (vec2 (-S * spin * c) ((r ^ 2 + spin ^ 2 + S * spin ^ 2 * c) * c)))

/-- Kerr fiber block. -/
def fiber (x : KV 2) : KMat 2 2 :=
  frameᵀ * fiberPolar (mer x 0) (mer x 1) * frame

/-- Kerr in chart coordinates. -/
def metric (p : KV 4) : KMat 4 4 :=
  let x := bot2 p
  diag2 (fiber x) (Matrix.diagonal (fun _ => factor x))

end Atlas

variable [Request] [Design] [Block]

lemma εVal_pos : 0 < εVal :=
  div_pos (Nat.cast_pos.mpr (s_pos (by decide))) zero_lt_two

lemma twice_εVal_lt_hVal : 2 * εVal < hVal := by
  have e : 2 * εVal = (s 300 : ℝ) := by unfold εVal; karith
  rw [e]
  exact Nat.cast_lt.mpr ((Slot.lt_step _).trans_le
    (s_step (by decide) (by decide) (by decide)))

lemma εVal_lt_sVal : εVal < sVal := by
  unfold sVal
  karith [twice_εVal_lt_hVal]

lemma sVal_pos : 0 < sVal := εVal_pos.trans εVal_lt_sVal

lemma sZ_high : High 0 sZ := ⟨_, sVal_pos, Price.mon _⟩

namespace Atlas

/-! ## Location of the chart
We normally use it for meridian inputs with shadow zero. -/

lemma rad_sh : Shadows rad 3 := by
  have h := (Shadows.ofNat 3).add (sZ_high.shadows.mul (.real ridgeR))
  simpa using! h

lemma rad_pos : 0 < rad := rad_sh.pos (by norm_num)

lemma spin_sh : Shadows spin 0 := by
  have h := ((Shadows.real (√3)).mul sZ_high.shadows).div (.ofNat 2) (by norm_num)
  simpa using! h

variable {x r : K}

lemma delta_sh (h : Shadows r 3) : Shadows (delta r) 3 := by
  have h' := ((h.pow 2).sub ((Shadows.ofNat 2).mul h)).add (spin_sh.pow 2)
  norm_num only at h'
  exact h'

lemma delta_pos (h : Shadows r 3) : 0 < delta r := (delta_sh h).pos (by norm_num)

lemma iso_sh (h : Shadows r 3) : Shadows (iso r) (2 + √3) := by
  rw [show (2 : ℝ) = 3 - 1 by karith]
  exact (h.sub .one).add (delta_sh h).sqrt

omit [Request] [Design] [Block] in
private lemma iso_lim : 0 < 2 + √3 := add_pos zero_lt_two (Real.sqrt_pos.2 (by norm_num))

lemma iso_pos (h : Shadows r 3) : 0 < iso r := (iso_sh h).pos iso_lim

lemma amp_sh (h : Shadows x 0) : Shadows (amp x) (2 + √3) := by
  simpa using! (iso_sh rad_sh).mul (h.div rad_sh (by norm_num)).exp

lemma amp_pos (h : Shadows x 0) : 0 < amp x := (amp_sh h).pos iso_lim

omit [Request] [Design] [Block] in
private lemma amp_other : (1 - (0 : ℝ) ^ 2) / (2 + √3) = 2 - √3 :=
  (div_eq_iff iso_lim.ne').mpr (by karith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

lemma radius_sh (h : Shadows x 0) : Shadows (radius x) 3 := by
  rw [show (3 : ℝ) = 1 + (2 + √3 + (1-0^2)/(2+√3))/2 by rw [amp_other]; karith]
  exact Shadows.one.add (((amp_sh h).add
    ((Shadows.one.sub (spin_sh.pow 2)).div (amp_sh h) iso_lim.ne')).div (.ofNat 2) (by norm_num))

lemma distance_sh (h : Shadows r 3) : Shadows (distance r) 0 := by
  have z := (iso_sh h).div (iso_sh rad_sh) iso_lim.ne'
  rw [div_self iso_lim.ne'] at z
  simpa using! rad_sh.mul (z.log one_ne_zero)

lemma sqrt_delta_radius (h : Shadows x 0) :
    (delta (radius x)).sqrt = amp x - (radius x - 1) := by
  apply K.sqrt_eq
  · apply le_of_lt
    apply ((amp_sh h).sub ((radius_sh h).sub .one)).pos
    karith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]
  unfold delta KerrK.delta radius
  karith [div_mul_cancel₀ (1 - spin ^ 2) (amp_pos h).ne']

lemma iso_radius (h : Shadows x 0) : iso (radius x) = amp x := by
  rw [iso, sqrt_delta_radius h]
  karith

lemma distance_radius (h : Shadows x 0) : distance (radius x) = x := by
  have sh := h.div rad_sh (by norm_num)
  rw [distance, iso_radius h, amp, mul_div_cancel_left₀ _ (iso_pos rad_sh).ne',
    K.log_exp sh.limited.expOK (sh.exp.pos (Real.exp_pos _)),
    mul_div_cancel₀ x rad_pos.ne']

lemma amp_distance (h : Shadows r 3) : amp (distance r) = iso r := by
  rw [amp, distance, mul_div_cancel_left₀ _ rad_pos.ne',
    K.exp_log (div_pos (iso_pos h) (iso_pos rad_sh)),
    mul_div_cancel₀ _ (iso_pos rad_sh).ne']

lemma radius_distance (h : Shadows r 3) : radius (distance r) = r := by
  have he : (1 - spin ^ 2) / iso r = r - 1 - (delta r).sqrt := by
    apply (div_eq_iff (iso_pos h).ne').mpr
    unfold iso
    karith [K.sq_sqrt (delta_pos h).le, show delta r = r ^ 2 - 2*r + spin ^ 2 from rfl]
  rw [radius, amp_distance h, he, iso]
  karith

lemma distance_rad : distance rad = 0 := by
  rw [distance, div_self (iso_pos rad_sh).ne', K.log_one, mul_zero]

lemma radius_zero : radius 0 = rad := by
  simpa only [distance_rad] using radius_distance rad_sh

lemma scaleR_sh (h : Shadows x 0) : Shadows (scaleR x) (√3 / 3) :=
  (delta_sh (radius_sh h)).sqrt.div rad_sh (by norm_num)

lemma mer_zero : mer 0 = vec2 rad 0 := by simp only [mer, Pi.zero_apply, radius_zero, zero_div]

lemma mer_sh {x : KV 2} (h : Shadows x 0) : Shadows (mer x) (vec2 3 0) := by
  apply Shadows.pi
  intro i
  fin_cases i
  · exact radius_sh (h.apply _)
  simpa using! (h.apply 1).div rad_sh (by norm_num)

lemma unmer_sh {q : KV 2} (h : Shadows q (vec2 3 0)) : Shadows (unmer q) 0 := by
  apply Shadows.pi
  intro i
  fin_cases i
  · exact distance_sh (h.apply _)
  simpa using! rad_sh.mul (h.apply 1)

lemma unmer_mer {x : KV 2} (h : Shadows x 0) : unmer (mer x) = x :=
  ext2 (distance_radius (h.apply 0)) (mul_div_cancel₀ (x 1) rad_pos.ne')

lemma mer_unmer {q : KV 2} (h : Shadows q (vec2 3 0)) : mer (unmer q) = q :=
  ext2 (radius_distance (h.apply 0)) (mul_div_cancel_left₀ (q 1) rad_pos.ne')

lemma mer_flip (x y : K) :
    mer (vec2 x (-y)) = vec2 (mer (vec2 x y) 0) (-mer (vec2 x y) 1) :=
  ext2 rfl (neg_div ..)

lemma axial_sh : Shadows axial 9 := by
  have h := ((rad_sh.pow 2).add (spin_sh.pow 2)).add
    (((Shadows.ofNat 2).div rad_sh (by norm_num)).mul (spin_sh.pow 2))
  rw [show (9:ℝ) = 3^2 + 0^2 + 2 / 3 * 0^2 by karith]
  exact h

lemma axial_pos : 0 < axial := axial_sh.pos (by norm_num)

lemma tick_sh : Shadows tick (√(3/2)) := by
  rw [show (3/2:ℝ) = 9 / 3 / 2 by norm_num]
  exact ((axial_sh.div (delta_sh rad_sh) (by norm_num)).div (.ofNat 2) (by norm_num)).sqrt

lemma tick_pos : 0 < tick := tick_sh.pos (Real.sqrt_pos.2 (by norm_num))

lemma omega_zero_sh : Shadows (omega 0) (√3 / 9) := by
  simpa using! ((((Shadows.ofNat 2).div rad_sh (by norm_num)).mul spin_sh).add
    (delta_sh rad_sh).sqrt).div axial_sh (by norm_num)

lemma omega_one_sh : Shadows (omega 1) (-√3 / 9) := by
  simpa using! ((((Shadows.ofNat 2).div rad_sh (by norm_num)).mul spin_sh).add
    (delta_sh rad_sh).sqrt.neg).div axial_sh (by norm_num)

lemma omega_zero_pos : 0 < omega 0 := omega_zero_sh.pos
  (div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num))

lemma omega_one_neg : omega 1 < 0 := omega_one_sh.lt_zero
  (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.2 (by norm_num))) (by norm_num))

lemma frame_det : frame.det = tick ^ 2 * (omega 0 - omega 1) := by
  rw [Matrix.det_fin_two]
  simp only [frame, Matrix.of_apply, vec2_zero, vec2_one]
  karith

lemma frame_det_pos : 0 < frame.det := by
  rw [frame_det]
  exact mul_pos (pow_pos tick_pos _) (sub_pos.mpr (omega_one_neg.trans omega_zero_pos))

lemma frame_det_unit : IsUnit frame.det := isUnit_iff_ne_zero.mpr frame_det_pos.ne'

lemma frame_limited : Limited frame := by
  rw [limited_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact tick_sh.limited
  · exact tick_sh.neg.limited
  · exact (tick_sh.mul omega_zero_sh).limited
  · exact (tick_sh.neg.mul omega_one_sh).limited

lemma frame_det_exact : ExactPrice 0 frame.det := by
  rw [frame_det]
  apply ((tick_sh.pow 2).mul (omega_zero_sh.sub omega_one_sh)).exactPrice
  apply mul_ne_zero
  · exact pow_ne_zero _ (Real.sqrt_pos.2 (by norm_num)).ne'
  · karith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]

lemma unpolar_polar {p : KV 4} (h : Shadows (bot2 p) 0) : unpolar (polar p) = p := by
  rw [unpolar, polar, top2_stack2, bot2_stack2, unmer_mer h,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ frame_det_unit, Matrix.one_mulVec,
    stack2_eta]

lemma polar_unpolar {q : KV 4} (h : Shadows (bot2 q) (vec2 3 0)) :
    polar (unpolar q) = q := by
  rw [polar, unpolar, top2_stack2, bot2_stack2, mer_unmer h,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ frame_det_unit, Matrix.one_mulVec,
    stack2_eta]

/-- Dual frequency factor converting the v (or u) coordinate to axial momentum. -/
def phaseFactor : K := (tick * (omega 0 - omega 1))⁻¹

lemma phaseFactor_sh : Shadows phaseFactor ((√(3/2) * (√3/9 - -√3/9))⁻¹) := by
  apply (tick_sh.mul (omega_zero_sh.sub omega_one_sh)).inv
  exact mul_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
    (by karith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)])

lemma phaseFactor_mul : tick * (omega 0 - omega 1) * phaseFactor = 1 :=
  mul_inv_cancel₀ (mul_ne_zero tick_pos.ne'
    (sub_pos.mpr (omega_one_neg.trans omega_zero_pos)).ne')

lemma frame_inv :
    frame⁻¹ = Matrix.of (vec2
      (vec2 (-omega 1 * phaseFactor) phaseFactor)
      (vec2 (-omega 0 * phaseFactor) phaseFactor)) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, frame] <;> karith [phaseFactor_mul]

lemma frame_inv_limited : Limited frame⁻¹ := by
  rw [frame_inv, limited_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact (omega_one_sh.neg.mul phaseFactor_sh).limited
  · exact phaseFactor_sh.limited
  · exact (omega_zero_sh.neg.mul phaseFactor_sh).limited
  · exact phaseFactor_sh.limited

/-! ## Regularity -/

section Hol

variable [ArcTheory] [ElemTheory]

lemma amp_hol : Hol amp {x | Shadows x 0} := by
  intro f hf hs
  have sh (t) (ht : t ∈ ZoomCalc.delta) :=
    Shadows.div (show Shadows (f t) 0 from hs ht) rad_sh (by norm_num)
  exact (Arc.const _).mul
    ((hf.div (.const _) (fun _ _ => rad_sh.price) (rad_sh.low (by norm_num))).exp
      (sh _ zero_mem_delta).limited.expOK
      (fun t ht => (sh t ht).price.sub (sh _ zero_mem_delta).price))

lemma radius_hol : Hol radius {x | Shadows x 0} :=
  (Hol.const _).add
    ((amp_hol.add ((Hol.const _).div amp_hol
      (fun _ hx => (amp_sh hx).exactPrice iso_lim.ne'))).div
      (.const _) (fun _ _ => (Shadows.ofNat 2).exactPrice (by norm_num)))

omit [ArcTheory] in
lemma sqrt_delta_hol : Hol (fun x => (delta x).sqrt) {x | Shadows x 3} := by
  intro f hf hs
  exact (((hf.pow 2).sub ((Arc.const _).mul hf)).add (.const _)).sqrt
    ((delta_sh (hs zero_mem_delta)).low (by norm_num))
    (fun _ ht =>
      (delta_sh (hs ht)).price.sub (delta_sh (hs zero_mem_delta)).price)

omit [ArcTheory] in
lemma iso_hol : Hol iso {x | Shadows x 3} :=
  (Hol.id.sub (.const _)).add sqrt_delta_hol

lemma distance_hol : Hol distance {x | Shadows x 3} := by
  intro f hf hs
  have sh (t) (ht : t ∈ ZoomCalc.delta) :=
    (iso_sh (hs ht)).div (iso_sh rad_sh) iso_lim.ne'
  exact (Arc.const _).mul
    (((iso_hol hf hs).div (.const _) (fun _ _ => (iso_sh rad_sh).price)
      ((iso_sh rad_sh).low iso_lim.ne')).log
        ((sh _ zero_mem_delta).low (div_ne_zero iso_lim.ne' iso_lim.ne'))
        (fun t ht => (sh t ht).price.sub (sh _ zero_mem_delta).price))

lemma mer_hol : Hol mer {x | Shadows x 0} := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact radius_hol.comp (Hol.id.apply 0) (fun _ hx => Shadows.apply hx _)
  · exact (Hol.id.apply 1).div (.const rad) (fun _ _ => rad_sh.exactPrice (by norm_num))

lemma unmer_hol : Hol unmer {x | Shadows x (vec2 3 0)} := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact distance_hol.comp (Hol.id.apply 0) (fun _ hx => Shadows.apply hx _)
  · exact (Hol.const rad).mul (Hol.id.apply 1)

end Hol

section Jac

variable {A : Type} [Add A] [SMul K A] {f : A → K} {a u : A} {v : K}

private lemma hasDifZ_div_const (hf : HasDifZ f a u v) (c : K) :
    HasDifZ (fun x => f x / c) a u (v / c) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero, zero_add] using hf.mul (.const c⁻¹)

variable [ElemTheory]

lemma amp_chain (hf : HasDifZ f a u v) (h : Shadows (f a) 0) :
    HasDifZ (fun x => amp (f x)) a u (amp (f a) * (v / rad)) :=
  ((HasDifZ.const _).mul ((hasDifZ_div_const hf rad).exp
    (h.div rad_sh (by norm_num)).limited.expOK)).congr_value (by unfold amp; karith)

lemma radius_chain (hf : HasDifZ f a u v) (h : Shadows (f a) 0) :
    HasDifZ (fun x => radius (f x)) a u (scaleR (f a) * v) := by
  have hd := amp_chain hf h
  have hh : HasDifZ (fun x => (1 - spin ^ 2) / amp (f x)) a u
      (-((1 - spin ^ 2) / amp (f a)) * (v / rad)) := by
    refine ((HasDifZ.const _).div hd (amp_pos h).ne').congr_value ?_
    apply (div_eq_iff (pow_ne_zero _ (amp_pos h).ne')).mpr
    karith [div_mul_cancel₀ (1-spin^2) (amp_pos h).ne' * (amp (f a) * (v/rad))]
  exact ((HasDifZ.const _).add (hasDifZ_div_const (hd.add hh) _)).congr_value (by
    rw [scaleR, sqrt_delta_radius h]
    unfold radius
    karith)

lemma mer_chain {p : A → KV 2} {v : KV 2} (hf : HasDifZ p a u v)
    (h : Shadows (p a) 0) :
    HasDifZ (fun x => mer (p x)) a u (merJac (p a) *ᵥ v) := by
  rw [hasDifZ_pi_iff]
  intro i
  rw [merJac, Matrix.mulVec_diagonal]
  fin_cases i
  · exact radius_chain (hf.apply 0) (h.apply _)
  · exact (hasDifZ_div_const (hf.apply 1) rad).congr_value (by simp [div_eq_mul_inv, mul_comm])

lemma mer_hasDifZ {x : KV 2} (h : Shadows x 0) (v : KV 2) :
    HasDifZ mer x v (merJac x *ᵥ v) := mer_chain .id h

end Jac

def domain : Set (KV 4) := {p | Shadows (bot2 p) 0}
def polarDomain : Set (KV 4) := {q | Shadows (bot2 q) (vec2 3 0)}

lemma polar_maps : Set.MapsTo polar domain polarDomain := by
  intro p hp
  rw [polarDomain, polar, Set.mem_ofPred, bot2_stack2]
  exact mer_sh hp

lemma unpolar_maps : Set.MapsTo unpolar polarDomain domain := by
  intro q hq
  rw [domain, unpolar, Set.mem_ofPred, bot2_stack2]
  exact unmer_sh hq

lemma polar_hol [ArcTheory] [ElemTheory] : Hol polar domain :=
  hol_stack2 ((hol_top2 .id).linear frame.toLin')
    (mer_hol.comp (hol_bot2 .id) (fun _ h => h))

lemma unpolar_hol [ArcTheory] [ElemTheory] : Hol unpolar polarDomain :=
  hol_stack2 ((hol_top2 .id).linear (frame⁻¹).toLin')
    (unmer_hol.comp (hol_bot2 .id) (fun _ h => h))

lemma polar_hasDifZ [ElemTheory] {p : KV 4} (h : p ∈ domain) (v : KV 4) :
    HasDifZ polar p v (polarJac p *ᵥ v) := by
  have hi : HasDifZ (fun x => x) p v v := .id
  have ht : HasDifZ top2 p v (top2 v) := by
    rw [hasDifZ_pi_iff]; intro i; fin_cases i
    · exact hi.apply 0
    · exact hi.apply 1
  have hb : HasDifZ bot2 p v (bot2 v) := by
    rw [hasDifZ_pi_iff]; intro i; fin_cases i
    · exact hi.apply 2
    · exact hi.apply 3
  have h1 := ht.linear frame.toLin'
  have h2 := mer_chain hb h
  rw [polarJac, diag2_mulVec, hasDifZ_pi_iff]
  intro i
  fin_cases i
  · exact h1.apply 0
  · exact h1.apply 1
  · exact h2.apply 0
  · exact h2.apply 1

/-! ## Metric pullback -/

private def merMetric (r y : K) : KMat 2 2 :=
  let σ := KerrK.sigmaPolar spin r y
  Matrix.diagonal (vec2 (σ / delta r) σ)

private lemma polarBL_diag (q : KV 4) :
    KerrK.polarBL spin q =
      diag2 (fiberPolar (q 2) (q 3)) (merMetric (q 2) (q 3)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma factor_matrix {x : KV 2} (h : Shadows x 0) :
    (merJac x)ᵀ * merMetric (mer x 0) (mer x 1) * merJac x =
      Matrix.diagonal (fun _ => factor x) := by
  rw [merJac, merMetric, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
  congr 1
  let σ := KerrK.sigmaPolar spin (mer x 0) (mer x 1)
  let r := radius (x 0)
  have hd : 0 < delta r := delta_pos (radius_sh (h.apply 0))
  funext i
  fin_cases i
  · change scaleR (x 0) * (σ / delta r) * scaleR (x 0) = σ / rad ^ 2
    rw [mul_right_comm, ← sq, scaleR, div_pow, K.sq_sqrt hd.le]
    karith [div_mul_cancel₀ σ hd.ne' * (rad ^ 2)⁻¹]
  · change rad⁻¹ * σ * rad⁻¹ = σ / rad ^ 2
    rw [div_eq_mul_inv, ← inv_pow]
    karith

lemma metric_pull {p : KV 4} (h : p ∈ domain) :
    (polarJac p)ᵀ * KerrK.polarBL spin (polar p) * polarJac p = metric p := by
  rw [polarJac, polarBL_diag, diag2_transpose, diag2_mul, diag2_mul]
  exact congrArg (diag2 _) (factor_matrix h)

lemma fiber_symmetric (x : KV 2) : (fiber x)ᵀ = fiber x := by
  have e (r y : K) : (fiberPolar r y)ᵀ = fiberPolar r y := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [fiber, Matrix.transpose_mul, Matrix.transpose_mul, e, Matrix.transpose_transpose, mul_assoc]

lemma factor_zero : factor 0 = 1 := by
  rw [factor, mer_zero, KerrK.sigmaPolar]
  simp only [vec2_zero, vec2_one, K.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero]
  exact div_self (pow_ne_zero _ rad_pos.ne')

private def sign (i : Hand) : K := vec2 1 (-1) i

def normPair (U : KMat 2 2) (a b : K) : K :=
  U 0 0 + a * U 1 0 + U 0 1 * b + a * U 1 1 * b

private lemma frame0 (i : Hand) : frame 0 i = sign i * tick := by
  fin_cases i <;> simp [frame, sign]

private lemma frame1 (i : Hand) : frame 1 i = sign i * tick * omega i := by
  fin_cases i <;> simp [frame, sign]

lemma frame_mul (U : KMat 2 2) (i j : Hand) :
    (frameᵀ * U * frame) i j =
      (if i = j then tick ^ 2 else -tick ^ 2) * normPair U (omega i) (omega j) := by
  have hs : (if i = j then tick ^ 2 else -tick ^ 2) = sign i * sign j * tick ^ 2 := by
    fin_cases i <;> fin_cases j <;> simp [sign]
  rw [hs]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, frame0, frame1]
  unfold normPair
  karith

lemma fiberPolar_equator (r : K) :
    fiberPolar r 0 =
      let p := 2 / r
      Matrix.of (vec2
        (vec2 (-1 + p) (-p * spin))
        (vec2 (-p * spin) (r ^ 2 + spin ^ 2 + p * spin ^ 2))) := by
  have e : 2 * r / r ^ 2 = 2 / r := by
    by_cases h : r = 0
    · simp [h]
    rw [sq, mul_div_mul_right _ _ h]
  simp [fiberPolar, KerrK.sigmaPolar, e]

private lemma normPair_key (a b : K) :
    axial * normPair (fiberPolar rad 0) a b =
    -delta rad + (a * axial - 2/rad * spin) * (b * axial - 2/rad * spin) := by
  rw [normPair, fiberPolar_equator]
  simp only [Matrix.of_apply, vec2_zero, vec2_one]
  have hdet : axial * (-1 + 2 / rad) = -delta rad + (2/rad * spin) ^ 2 := by
    unfold axial delta KerrK.delta
    karith [div_mul_cancel₀ 2 rad_pos.ne' * rad]
  change axial * (_ + a * axial * b) = _
  karith [hdet]

private lemma omega_mul (i : Hand) :
    omega i * axial - 2/rad * spin = sign i * (delta rad).sqrt := by
  rw [omega, div_mul_cancel₀ _ axial_pos.ne', add_sub_cancel_left]
  fin_cases i <;> simp [sign]

private lemma tick_sq_mul : tick ^ 2 * delta rad = axial / 2 := by
  rw [tick, K.sq_sqrt (div_pos (div_pos axial_pos (delta_pos rad_sh)) zero_lt_two).le,
      div_mul_eq_mul_div, div_mul_cancel₀ _ (delta_pos rad_sh).ne']

/-- Paired null vectors at the origin of the meridian chart. -/
lemma fiber_zero (i j : Hand) : fiber 0 i j = if i = j then 0 else 1 := by
  rw [fiber, mer_zero, vec2_zero, vec2_one, frame_mul]
  apply mul_left_cancel₀ axial_pos.ne'
  rw [mul_left_comm, normPair_key, omega_mul, omega_mul, mul_mul_mul_comm, ← sq,
    K.sq_sqrt (delta_pos rad_sh).le]
  fin_cases i <;> fin_cases j <;> simp [sign] <;> karith [tick_sq_mul]

end Atlas

end

namespace Atlas

/-! ## Real counterparts

Explicit spin and base radius arguments here, also usable for other backgrounds
independently of the block choices.
-/

namespace Raw

def iso (a r : ℝ) : ℝ := r - 1 + √(Kerr.delta a r)

def amp (a R x : ℝ) : ℝ := iso a R * Real.exp (x / R)

def radius (a R x : ℝ) : ℝ := 1 + (amp a R x + (1 - a ^ 2) / amp a R x) / 2

def distance (a R r : ℝ) : ℝ := R * Real.log (iso a r / iso a R)

def mer (a R : ℝ) (x : V 2) : V 2 := vec2 (radius a R (x 0)) (x 1 / R)

def unmer (a R : ℝ) (q : V 2) : V 2 := vec2 (distance a R (q 0)) (R * q 1)

def axial (a R : ℝ) : ℝ := R ^ 2 + a ^ 2 + 2 / R * a ^ 2

def omega (a R : ℝ) (i : Hand) : ℝ :=
  (2 / R * a + (if i = 0 then √(Kerr.delta a R) else -√(Kerr.delta a R))) / axial a R

def tick (a R : ℝ) : ℝ := √(axial a R / Kerr.delta a R / 2)

def frame (a R : ℝ) : Mat 2 2 := Matrix.of (vec2
  (vec2 (tick a R) (-tick a R))
  (vec2 (tick a R * omega a R 0) (-tick a R * omega a R 1)))

lemma delta_pos (a : ℝ) {r : ℝ} (h : 2 < r) : 0 < Kerr.delta a r :=
  by unfold Kerr.delta; karith [sq_nonneg a, h, h * h]

lemma iso_pos (a : ℝ) {r : ℝ} (h : 2 < r) : 0 < iso a r := by
  unfold iso
  karith [h, Real.sqrt_nonneg (Kerr.delta a r)]

section
open scoped ContDiff

variable {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {a R y : E → ℝ} {z : E → V 2}

lemma iso_reg (ha : ContDiffAt ℝ n a x) (hr : ContDiffAt ℝ n R x) (h : 2 < R x) :
    ContDiffAt ℝ n (fun u => iso (a u) (R u)) x :=
  (hr.sub contDiffAt_const).add
    ((((hr.pow 2).sub (contDiffAt_const.mul hr)).add (ha.pow 2)).sqrt
      (delta_pos (a x) h).ne')

lemma radius_reg (ha : ContDiffAt ℝ n a x) (hr : ContDiffAt ℝ n R x) (h : 2 < R x)
    (hy : ContDiffAt ℝ n y x) :
    ContDiffAt ℝ n (fun u => radius (a u) (R u) (y u)) x := by
  have hc : ContDiffAt ℝ n (fun u => amp (a u) (R u) (y u)) x :=
    (iso_reg ha hr h).mul (hy.div hr (by karith [h])).exp
  exact contDiffAt_const.add
    ((hc.add ((contDiffAt_const.sub (ha.pow 2)).div hc
      (mul_pos (iso_pos _ h) (Real.exp_pos _)).ne')).div contDiffAt_const two_ne_zero)

lemma distance_reg (ha : ContDiffAt ℝ n a x) (hr : ContDiffAt ℝ n R x) (h : 2 < R x)
    (hy : ContDiffAt ℝ n y x) (g : 2 < y x) :
    ContDiffAt ℝ n (fun u => distance (a u) (R u) (y u)) x :=
  hr.mul (((iso_reg ha hy g).div (iso_reg ha hr h) (iso_pos _ h).ne').log
    (div_pos (iso_pos _ g) (iso_pos _ h)).ne')

lemma mer_reg (ha : ContDiffAt ℝ n a x) (hr : ContDiffAt ℝ n R x) (h : 2 < R x)
    (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun u => mer (a u) (R u) (z u)) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact radius_reg ha hr h (contDiffAt_pi.mp hz 0)
  · exact (contDiffAt_pi.mp hz 1).div hr (by karith [h])

lemma unmer_reg (ha : ContDiffAt ℝ n a x) (hr : ContDiffAt ℝ n R x) (h : 2 < R x)
    (hz : ContDiffAt ℝ n z x) (g : 2 < z x 0) :
    ContDiffAt ℝ n (fun u => unmer (a u) (R u) (z u)) x := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact distance_reg ha hr h (contDiffAt_pi.mp hz 0) g
  · exact hr.mul (contDiffAt_pi.mp hz 1)

end

end Raw

open ZoomCalc Ultra
variable [Request] [Design] [Block]

lemma rad_reads : Reads rad ridgeRad := (Reads.ofNat 3).add (sZ_reads.mul (.real _))

lemma spin_reads : Reads spin holeSpin :=
  ((Reads.real _).mul sZ_reads).div (.ofNat 2) two_ne_zero

variable {x : K} {u : Hy ℝ}

lemma delta_reads (h : Reads x u) : Reads (delta x) (Kerr.delta holeSpin u) :=
  ((h.pow 2).sub ((Reads.ofNat 2).mul h)).add (spin_reads.pow 2)

lemma iso_reads (h : Reads x u) : Reads (iso x) (Raw.iso holeSpin u) :=
  (h.sub .one).add (delta_reads h).sqrt

lemma axial_reads : Reads axial (Raw.axial holeSpin ridgeRad) :=
  ((rad_reads.pow 2).add (spin_reads.pow 2)).add
    (((Reads.ofNat 2).div rad_reads rad_pos.ne').mul (spin_reads.pow 2))

lemma omega_reads (i : Hand) : Reads (omega i) (Raw.omega holeSpin ridgeRad i) := by
  unfold omega Raw.omega
  refine ((((Reads.ofNat 2).div rad_reads rad_pos.ne').mul spin_reads).add ?_).div
    axial_reads axial_pos.ne'
  by_cases h : i = 0
  · simp only [h, ite_true]
    exact (delta_reads rad_reads).sqrt
  · simp only [h, ite_false]
    exact (delta_reads rad_reads).sqrt.neg

lemma tick_reads : Reads tick (Raw.tick holeSpin ridgeRad) :=
  ((axial_reads.div (delta_reads rad_reads) (delta_pos rad_sh).ne').div (.ofNat 2) two_ne_zero).sqrt

lemma frame_reads : Reads frame (Raw.frame holeSpin ridgeRad) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact tick_reads
  · exact tick_reads.neg
  · exact tick_reads.mul (omega_reads 0)
  · exact tick_reads.neg.mul (omega_reads 1)

lemma amp_model : ModelsOn amp (Raw.amp holeSpin ridgeRad) {x | Shadows x 0} :=
  fun _ hx _ h => (iso_reads rad_reads).mul ((h.div rad_reads rad_pos.ne').exp
    (Shadows.div hx rad_sh (by norm_num)).limited.expOK)

lemma radius_model : ModelsOn radius (Raw.radius holeSpin ridgeRad) {x | Shadows x 0} :=
  fun _ hx _ h => Reads.one.add (((amp_model hx h).add
    ((Reads.one.sub (spin_reads.pow 2)).div (amp_model hx h) (amp_pos hx).ne')).div
      (.ofNat 2) two_ne_zero)

lemma distance_model : ModelsOn distance (Raw.distance holeSpin ridgeRad) {x | Shadows x 3} :=
  fun _ hx _ h => rad_reads.mul
    (((iso_reads h).div (iso_reads rad_reads) (iso_pos rad_sh).ne').log
      (div_ne_zero (iso_pos hx).ne' (iso_pos rad_sh).ne'))

lemma mer_model : ModelsOn mer (Raw.mer holeSpin ridgeRad) {x | Shadows x 0} := by
  intro p hp t h i
  fin_cases i
  · exact radius_model (Shadows.apply hp _) (h.apply 0)
  · exact (h.apply 1).div rad_reads rad_pos.ne'

lemma unmer_model :
    ModelsOn unmer (Raw.unmer holeSpin ridgeRad) {x | Shadows x (vec2 3 0)} := by
  intro q hq t h i
  fin_cases i
  · exact distance_model (Shadows.apply hq _) (h.apply 0)
  · exact rad_reads.mul (h.apply 1)

lemma polar_lifts : LiftsOn polar domain :=
  lifts_stack2 ((LiftsOn.const _).mulVec (lifts_top2 .id))
    (mer_model.lifts.comp (lifts_bot2 .id) (fun _ h => h))

lemma unpolar_lifts : LiftsOn unpolar polarDomain :=
  lifts_stack2 ((LiftsOn.const _).mulVec (lifts_top2 .id))
    (unmer_model.lifts.comp (lifts_bot2 .id) (fun _ h => h))

end Atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
