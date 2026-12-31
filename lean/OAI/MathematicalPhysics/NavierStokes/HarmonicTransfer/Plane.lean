module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular

/-!
# Geometry of the Colombeau meridian plane

Polar and Cartesian coordinates; complex arithmetic; divergence calculus.

* `polar`, `circ_eq`: the usual correspondence with polar coordinates
  (angles measured in turns).
* `fun_prop` and `jets` rules for operations on the plane.
* Area and divergence: the Piola identity `Disk.div_adj_comp` and
  a companion for differentiating area forms in a parameter
  (`Disk.div_rate`).

See also PlaneAv for the ordinary-scale calculus.
-/

open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

namespace Meridian

/-! ## Plane operations -/

variable (x y z : Plane) (a s t : 𝓡)

/-! ### Algebra -/

lemma dot_comm : dot x y = dot y x := by simp [dot, mul_comm]
lemma cmul_comm : cmul x y = cmul y x := by ext <;> simp [cmul] <;> ring
lemma cmul_assoc : cmul (cmul x y) z = cmul x (cmul y z) := by
  ext <;> simp [cmul] <;> ring

@[simp] lemma perp_zero : perp 0 = 0 := by ext <;> simp [perp]
@[simp] lemma perp_add : perp (x + y) = perp x + perp y := by
  ext <;> simp [perp, add_comm]
@[simp] lemma perp_smul : perp (a • x) = a • perp x := by
  ext <;> simp [perp]
@[simp] lemma perp_neg : perp (-x) = -perp x := by ext <;> simp [perp]
@[simp] lemma perp_sub : perp (x - y) = perp x - perp y := by simp [sub_eq_add_neg]
@[simp] lemma perp_perp : perp (perp x) = -x := by ext <;> simp [perp]

@[simp] lemma mirror_zero : mirror 0 = 0 := by ext <;> simp [mirror]
@[simp] lemma mirror_add : mirror (x + y) = mirror x + mirror y := by
  ext <;> simp [mirror, add_comm]
@[simp] lemma mirror_smul : mirror (a • x) = a • mirror x := by
  ext <;> simp [mirror]
@[simp] lemma mirror_neg : mirror (-x) = -mirror x := by ext <;> simp [mirror]
@[simp] lemma mirror_sub : mirror (x - y) = mirror x - mirror y := by simp [sub_eq_add_neg]
@[simp] lemma mirror_mirror : mirror (mirror x) = x := by ext <;> simp [mirror]

@[simp] lemma dot_zero_left : dot 0 y = 0 := by simp [dot]
@[simp] lemma dot_add_left : dot (x + y) z = dot x z + dot y z := by
  simp [dot]; ring
@[simp] lemma dot_smul_left : dot (a • x) y = a * dot x y := by
  simp [dot]; ring
@[simp] lemma dot_neg_left : dot (-x) y = -dot x y := by
  simpa using (dot_smul_left x y (-1))
@[simp] lemma dot_sub_left : dot (x - y) z = dot x z - dot y z := by
  simp [sub_eq_add_neg]

@[simp] lemma dot_zero_right : dot x 0 = 0 := by simp [dot]
@[simp] lemma dot_add_right : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]
@[simp] lemma dot_smul_right : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]
@[simp] lemma dot_neg_right : dot x (-y) = -dot x y := by
  simpa using (dot_smul_right x y (-1))
@[simp] lemma dot_sub_right : dot x (y - z) = dot x y - dot x z := by
  simp [sub_eq_add_neg]

@[simp] lemma cmul_zero_left : cmul 0 y = 0 := by ext <;> simp [cmul]
@[simp] lemma cmul_add_left : cmul (x + y) z = cmul x z + cmul y z := by
  ext <;> simp [cmul] <;> ring
@[simp] lemma cmul_smul_left : cmul (a • x) y = a • cmul x y := by
  ext <;> simp [cmul] <;> ring
@[simp] lemma cmul_neg_left : cmul (-x) y = -cmul x y := by
  simpa using (cmul_smul_left x y (-1))
@[simp] lemma cmul_sub_left : cmul (x - y) z = cmul x z - cmul y z := by
  simp [sub_eq_add_neg]

@[simp] lemma cmul_zero_right : cmul x 0 = 0 := by ext <;> simp [cmul]
@[simp] lemma cmul_add_right : cmul x (y + z) = cmul x y + cmul x z := by
  rw [cmul_comm, cmul_add_left, cmul_comm y, cmul_comm z]
@[simp] lemma cmul_smul_right : cmul x (a • y) = a • cmul x y := by
  rw [cmul_comm, cmul_smul_left, cmul_comm]
@[simp] lemma cmul_neg_right : cmul x (-y) = -cmul x y := by
  simpa using (cmul_smul_right x y (-1))
@[simp] lemma cmul_sub_right : cmul x (y - z) = cmul x y - cmul x z := by
  simp [sub_eq_add_neg]

@[simp] lemma cmul_one : cmul x (1, 0) = x := by simp [cmul]
@[simp] lemma one_cmul : cmul (1, 0) x = x := by rw [cmul_comm, cmul_one]

lemma mirror_cmul : mirror (cmul x y) = cmul (mirror x) (mirror y) := by
  ext <;> simp [mirror, cmul, add_comm]

lemma cmul_perp : cmul x (perp y) = perp (cmul x y) := by
  ext <;> simp [cmul, perp] <;> ring

lemma perp_cmul : cmul (perp x) y = perp (cmul x y) := by
  rw [cmul_comm, cmul_perp, cmul_comm]

lemma wedge_perp : wedge x (perp y) = dot x y := by simp [wedge, dot, perp]
lemma dot_perp : dot x (perp y) = -wedge x y := by simp [wedge, dot, perp, sub_eq_add_neg, add_comm]

@[simp] lemma dot_self : dot x x = rsq x := by simp [dot, rsq, sq]

lemma cmul_mirror : cmul x (mirror x) = (rsq x, 0) := by
  ext <;> simp [cmul, mirror, rsq, sq, mul_comm]

lemma dot_cmul : dot (cmul x y) (cmul x z) = rsq x * dot y z := by
  simp [dot, cmul, rsq]
  ring

lemma wedge_cmul : wedge (cmul x y) (cmul x z) = rsq x * wedge y z := by
  simpa [cmul_perp, dot_perp] using dot_cmul x y (perp z)

/-- Expansion in the basis x and x-perp. -/
lemma dot_wedge_split : dot x y • x + wedge x y • perp x = rsq x • y := by
  ext <;> simp [dot, wedge, perp, rsq] <;> ring

/-! ### Radius -/

lemma rsq_nonneg : 0 ≤ rsq x := by unfold rsq; positivity
lemma rad_nonneg : 0 ≤ rad x := csqrt_nonneg _
lemma sq_rad : rad x ^ 2 = rsq x := sq_csqrt (rsq_nonneg x)

@[simp] lemma rsq_zero : rsq 0 = 0 := by simp [rsq]
@[simp] lemma rad_zero : rad 0 = 0 := by simp [rad]

lemma abs_fst_le_rad : |x.1| ≤ rad x := by
  rw [← csqrt_sq_eq_abs]
  exact csqrt_le_csqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma abs_snd_le_rad : |x.2| ≤ rad x := by
  rw [← csqrt_sq_eq_abs]
  exact csqrt_le_csqrt (le_add_of_nonneg_left (sq_nonneg _))

@[simp] lemma rad_eq_zero {x} : rad x = 0 ↔ x = 0 :=
  ⟨fun h ↦ Prod.ext (abs_nonpos_iff.mp ((abs_fst_le_rad x).trans_eq h))
    (abs_nonpos_iff.mp ((abs_snd_le_rad x).trans_eq h)), by rintro rfl; simp⟩

@[simp] lemma rsq_eq_zero {x} : rsq x = 0 ↔ x = 0 := by rw [← sq_rad, sq_eq_zero_iff, rad_eq_zero]
@[simp] lemma rad_pos {x} : 0 < rad x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (rad_nonneg x), ne_comm, Ne, rad_eq_zero]
@[simp] lemma rsq_pos {x} : 0 < rsq x ↔ x ≠ 0 := csqrt_pos.symm.trans rad_pos

lemma rsq_add : rsq (x + y) = rsq x + 2 * dot x y + rsq y := by
  rw [← dot_self, dot_add_left, dot_add_right, dot_add_right, dot_self, dot_self,
    dot_comm y, two_mul]
  simp [add_assoc]

@[simp] lemma rsq_neg : rsq (-x) = rsq x := by simp [rsq]
@[simp] lemma rad_neg : rad (-x) = rad x := by simp [rad]

@[simp] lemma rsq_perp : rsq (perp x) = rsq x := by simp [rsq, perp, add_comm]
@[simp] lemma rad_perp : rad (perp x) = rad x := by simp [rad]

@[simp] lemma rsq_mirror : rsq (mirror x) = rsq x := by simp [rsq, mirror]
@[simp] lemma rad_mirror : rad (mirror x) = rad x := by simp [rad]

@[simp] lemma rsq_smul : rsq (a • x) = a ^ 2 * rsq x := by simp [rsq]; ring
@[simp] lemma rsq_cmul : rsq (cmul x y) = rsq x * rsq y := by
  simpa using dot_cmul x y y

private lemma rad_eq {b : 𝓡} (hb : 0 ≤ b) : rad x = b ↔ rsq x = b ^ 2 := by
  rw [← sq_rad, sq_eq_sq₀ (rad_nonneg _) hb]

@[simp] lemma rad_smul : rad (a • x) = |a| * rad x := by
  rw [rad_eq _ (mul_nonneg (abs_nonneg _) (rad_nonneg _))]
  simp [sq_rad, mul_pow]

@[simp] lemma rad_cmul : rad (cmul x y) = rad x * rad y := by
  rw [rad_eq _ (mul_nonneg (rad_nonneg _) (rad_nonneg _))]
  simp [sq_rad, mul_pow]

lemma dot_wedge_sq : dot x y ^ 2 + wedge x y ^ 2 = rsq x * rsq y := by
  unfold dot wedge rsq
  ring

lemma abs_dot_le : |dot x y| ≤ rad x * rad y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (rad_nonneg _) (rad_nonneg _)),
    sq_abs, mul_pow, sq_rad, sq_rad, ← dot_wedge_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma abs_wedge_le : |wedge x y| ≤ rad x * rad y := by
  simpa [dot_perp] using abs_dot_le x (perp y)

lemma rad_add_le : rad (x + y) ≤ rad x + rad y := by
  rw [rad, csqrt_le_left (add_nonneg (rad_nonneg _) (rad_nonneg _)),
    add_sq, sq_rad, sq_rad, rsq_add, mul_assoc]
  gcongr
  exact (le_abs_self _).trans (abs_dot_le x y)

lemma rad_sub_le : rad (x - y) ≤ rad x + rad y := by
  simpa [sub_eq_add_neg] using rad_add_le x (-y)

lemma rad_triangle : rad (x - z) ≤ rad (x - y) + rad (y - z) := by
  simpa using rad_add_le (x - y) (y - z)

lemma rad_sub_rev : rad (x - y) = rad (y - x) := by rw [← rad_neg, neg_sub]

lemma abs_rad_sub_rad_le : |rad x - rad y| ≤ rad (x - y) := by
  have h (x y) : rad x - rad y ≤ rad (x - y) := sub_le_iff_le_add.mpr
    (by simpa using rad_add_le (x - y) y)
  exact abs_sub_le_iff.mpr ⟨h x y, (h y x).trans_eq (rad_sub_rev y x)⟩

lemma rad_le : rad x ≤ |x.1| + |x.2| := by
  rw [rad, csqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

/-! ### Turns -/

@[simp] lemma rsq_circ : rsq (circ t) = 1 := by
  simpa [rsq, circ, add_comm] using csin_sq_add_ccos_sq (2 * cpi * t)
@[simp] lemma rad_circ : rad (circ t) = 1 := by simp [rad]

@[simp] lemma circ_zero : circ 0 = (1, 0) := by simp [circ]

lemma circ_add : circ (s + t) = cmul (circ s) (circ t) := by
  simp [circ, cmul, mul_add, csin_add, ccos_add, add_comm]

lemma circ_neg : circ (-t) = mirror (circ t) := by simp [circ, mirror]

lemma circ_sub : circ (s - t) = cmul (circ s) (mirror (circ t)) := by
  rw [sub_eq_add_neg, circ_add, circ_neg]

lemma circ_eq {s t} : circ s = circ t ↔ s - t ∈ cInt := by
  have h : circ s = circ t ↔ wave (2 * cpi * s) = wave (2 * cpi * t) := by
    refine ⟨fun e ↦ ?_, fun e ↦ by simp [circ, ccos, csin, e]⟩
    rw [wave_trig, wave_trig, show ccos _ = _ from congrArg Prod.fst e,
      show csin _ = _ from congrArg Prod.snd e]
    rfl
  rw [h, wave_eq_wave, ← mul_sub,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero cpi_ne_zero)]

lemma circ_period {s} (hs : s ∈ cInt) : Function.Periodic circ s := fun t ↦
  circ_eq.mpr (by simpa using hs)

lemma circ_periodic : Function.Periodic circ 1 := circ_period (by simp)

@[simp] lemma circ_add_one : circ (t + 1) = circ t := circ_periodic t
@[simp] lemma circ_one : circ 1 = (1, 0) := by simpa using circ_periodic 0

lemma circ_fixed (t : ℝ) :
    circ (fixed t) = (fixed (Real.cos (2 * Real.pi * t)), fixed (Real.sin (2 * Real.pi * t))) := by
  rw [circ, ← ccos_fixed, ← csin_fixed, fixed_mul, fixed_mul, fixed_ofNat]
  rfl

lemma circ_half : circ (1 / 2) = (-1, 0) := by
  rw [circ, show 2 * cpi * (1 / 2) = cpi by ring, ccos_cpi, csin_cpi]

lemma circ_quarter : circ (1 / 4) = (0, 1) := by
  simpa only [fixed_div, fixed_one, fixed_ofNat, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, fixed_zero] using circ_fixed (1 / 4)

@[simp] lemma rot_zero : rot 0 x = x := by simp [rot]
lemma rot_add : rot (s + t) x = rot s (rot t x) := by rw [rot, circ_add, cmul_assoc]; rfl
lemma rot_neg_rot : rot (-t) (rot t x) = x := by simp [← rot_add]
lemma rot_circ : rot s (circ t) = circ (s + t) := (circ_add ..).symm

@[simp] lemma rsq_rot : rsq (rot t x) = rsq x := by simp [rot]
@[simp] lemma rad_rot : rad (rot t x) = rad x := by simp [rot]
@[simp] lemma dot_rot : dot (rot t x) (rot t y) = dot x y := by simp [rot, dot_cmul]
@[simp] lemma wedge_rot : wedge (rot t x) (rot t y) = wedge x y := by simp [rot, wedge_cmul]

@[simp] lemma rot_apply_zero : rot t 0 = 0 := by simp [rot]
@[simp] lemma rot_add_right : rot t (x + y) = rot t x + rot t y := by simp [rot]
@[simp] lemma rot_smul : rot t (a • x) = a • rot t x := by simp [rot]
@[simp] lemma rot_neg : rot t (-x) = -rot t x := by simp [rot]
@[simp] lemma rot_sub_right : rot t (x - y) = rot t x - rot t y := by simp [rot]
lemma rot_perp : rot t (perp x) = perp (rot t x) := cmul_perp ..

end Meridian

/-! ## Smoothness and derivative rules -/

namespace Asymptotic
open HarmonicTransfer Meridian

section composition

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S : Set X} {p : X} {f g : X → Plane} {u v : X → 𝓡}

@[fun_prop] lemma RegOn.perp (hf : RegularOn f S) :
    RegularOn (fun t => perp (f t)) S := by unfold Meridian.perp; fun_prop

@[fun_prop] lemma RegOn.mirror (hf : RegularOn f S) :
    RegularOn (fun t => mirror (f t)) S := by unfold Meridian.mirror; fun_prop

@[fun_prop] lemma RegOn.dot_plane (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun t => dot (f t) (g t)) S := by unfold Meridian.dot; fun_prop

@[fun_prop] lemma RegOn.wedge (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun t => wedge (f t) (g t)) S := by unfold Meridian.wedge; fun_prop

@[fun_prop] lemma RegOn.cmul (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun t => cmul (f t) (g t)) S := by unfold Meridian.cmul; fun_prop

@[fun_prop] lemma RegOn.rsq (hf : RegularOn f S) :
    RegularOn (fun t => rsq (f t)) S := by unfold Meridian.rsq; fun_prop

@[fun_prop] lemma RegOn.circ (hu : RegularOn u S) :
    RegularOn (fun t => circ (u t)) S := by unfold Meridian.circ; fun_prop

@[fun_prop] lemma RegOn.rot (hu : RegularOn u S) (hf : RegularOn f S) :
    RegularOn (fun t => rot (u t) (f t)) S := by unfold Meridian.rot; fun_prop

@[fun_prop] lemma RegOn.roundShort (hu : RegularOn u S) (hv : RegularOn v S) :
    RegularOn (fun t => roundShort (u t) (v t)) S := by unfold Meridian.roundShort; fun_prop

@[fun_prop] lemma RegAt.perp (hf : RegularAt f p) :
    RegularAt (fun t => perp (f t)) p := by unfold Meridian.perp; fun_prop

@[fun_prop] lemma RegAt.mirror (hf : RegularAt f p) :
    RegularAt (fun t => mirror (f t)) p := by unfold Meridian.mirror; fun_prop

@[fun_prop] lemma RegAt.dot_plane (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun t => dot (f t) (g t)) p := by unfold Meridian.dot; fun_prop

@[fun_prop] lemma RegAt.wedge (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun t => wedge (f t) (g t)) p := by unfold Meridian.wedge; fun_prop

@[fun_prop] lemma RegAt.cmul (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun t => cmul (f t) (g t)) p := by unfold Meridian.cmul; fun_prop

@[fun_prop] lemma RegAt.rsq (hf : RegularAt f p) :
    RegularAt (fun t => rsq (f t)) p := by unfold Meridian.rsq; fun_prop

@[fun_prop] lemma RegAt.circ (hu : RegularAt u p) :
    RegularAt (fun t => circ (u t)) p := by unfold Meridian.circ; fun_prop

@[fun_prop] lemma RegAt.rot (hu : RegularAt u p) (hf : RegularAt f p) :
    RegularAt (fun t => rot (u t) (f t)) p := by unfold Meridian.rot; fun_prop

@[fun_prop] lemma RegAt.roundShort (hu : RegularAt u p) (hv : RegularAt v p) :
    RegularAt (fun t => roundShort (u t) (v t)) p := by unfold Meridian.roundShort; fun_prop

@[fun_prop] lemma RegOn.rad (hf : RegularOn f S) (h : ∀ x ∈ S, f x ≠ 0) :
    RegularOn (fun t => rad (f t)) S := (RegOn.rsq hf).csqrt fun _ hx => rsq_pos.mpr (h _ hx)

@[fun_prop] lemma RegAt.rad (hf : RegularAt f p) (h : f p ≠ 0) :
    RegularAt (fun t => rad (f t)) p := (RegAt.rsq hf).csqrt (rsq_pos.mpr h)

end composition

section rules

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {p v : X} {f g : X → Plane} {u : X → 𝓡} {df dg : Plane} {du : 𝓡}

@[jet_rule] lemma CDAt.perp (hf : HasRegularDerivAlongAt p v f df) :
    HasRegularDerivAlongAt p v (fun t => perp (f t)) (perp df) := hf.snd.neg.prod hf.fst

@[jet_rule] lemma CDAt.mirror (hf : HasRegularDerivAlongAt p v f df) :
    HasRegularDerivAlongAt p v (fun t => mirror (f t)) (mirror df) := hf.fst.prod hf.snd.neg

@[jet_rule] lemma CDAt.dot_plane (hf : HasRegularDerivAlongAt p v f df)
    (hg : HasRegularDerivAlongAt p v g dg) :
    HasRegularDerivAlongAt p v (fun t => dot (f t) (g t))
      (dot df (g p) + dot (f p) dg) := by
  unfold Meridian.dot
  jets; abel

@[jet_rule] lemma CDAt.wedge (hf : HasRegularDerivAlongAt p v f df)
    (hg : HasRegularDerivAlongAt p v g dg) :
    HasRegularDerivAlongAt p v (fun t => wedge (f t) (g t))
      (wedge df (g p) + wedge (f p) dg) := by
  unfold Meridian.wedge
  jets; abel

@[jet_rule] lemma CDAt.cmul (hf : HasRegularDerivAlongAt p v f df)
    (hg : HasRegularDerivAlongAt p v g dg) :
    HasRegularDerivAlongAt p v (fun t => cmul (f t) (g t))
      (cmul df (g p) + cmul (f p) dg) := by
  unfold Meridian.cmul
  jets
  ext <;> dsimp <;> abel

@[jet_rule] lemma CDAt.rsq (hf : HasRegularDerivAlongAt p v f df) :
    HasRegularDerivAlongAt p v (fun t => rsq (f t))
      (2 * dot (f p) df) := by
  simp_rw [← dot_self]
  simpa only [dot_comm df, two_mul] using CDAt.dot_plane hf hf

@[jet_rule] lemma CDAt.circ (hu : HasRegularDerivAlongAt p v u du) :
    HasRegularDerivAlongAt p v (fun t => circ (u t))
      ((2 * cpi * du) • Meridian.perp (circ (u p))) := by
  unfold Meridian.circ
  jets
  ext <;> simp [Meridian.perp] <;> ring

@[jet_rule] lemma CDAt.rot (hu : HasRegularDerivAlongAt p v u du)
    (hf : HasRegularDerivAlongAt p v f df) :
    HasRegularDerivAlongAt p v (fun t => rot (u t) (f t))
      (rot (u p) df + (2 * cpi * du) • Meridian.perp (rot (u p) (f p))) := by
  unfold Meridian.rot
  jets
  rw [cmul_smul_left, perp_cmul, add_comm]

@[jet_rule] lemma CDAt.rad (hf : HasRegularDerivAlongAt p v f df) (h : f p ≠ 0) :
    HasRegularDerivAlongAt p v (fun t => rad (f t)) (dot (f p) df / rad (f p)) := by
  have hr := RegAt.rad hf.reg h
  refine ⟨hr, (eq_div_iff (rad_pos.mpr h).ne').mpr ?_⟩
  have H := ((hr.cdat v).pow 2).eqn
  simp only [sq_rad] at H
  rw [(CDAt.rsq hf).eqn] at H
  linear_combination -H / 2

end rules

end Asymptotic

namespace Meridian

section
variable (x y : Plane) (a t : 𝓡)

lemma regular_rsq : Regular rsq := by fun_prop
lemma regular_circ : Regular circ := by fun_prop
lemma regular_rot : Regular (rot t) := by fun_prop
lemma regular_roundShort : Regular (roundShort t) := by fun_prop

lemma ni_rad : NearlyInternal rad := regular_rsq.ni.csqrt
lemma continuous_rad : Continuous rad := continuousOn_univ.mp ni_rad.continuousOn

/-! ### Polar coordinates -/

lemma exists_circ {x} (h : rsq x = 1) : ∃ t ∈ Icc (0 : 𝓡) 1, circ t = x := by
  have hr : rad x = 1 := by simp [rad, h]
  obtain ⟨t, ht, he⟩ := (regular_circ.fst.ni.mono
    (subset_univ (uIcc 0 (1 / 2)))).ivt (show x.1 ∈ uIcc _ _ from by
      rw [circ_zero, circ_half, mem_uIcc]
      exact Or.inr (abs_le.mp ((abs_fst_le_rad x).trans_eq hr)))
  change (circ t).1 = x.1 at he
  have hs : (circ t).2 ^ 2 = x.2 ^ 2 := by
    have H := (rsq_circ t).trans h.symm
    rw [rsq, rsq, he] at H
    exact add_left_cancel H
  rw [uIcc_of_le (by norm_num)] at ht
  have ht₁ := ht.2.trans (show (1 / 2 : 𝓡) ≤ 1 by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
  · exact ⟨t, ⟨ht.1, ht₁⟩, Prod.ext he e⟩
  · refine ⟨1 - t, ⟨sub_nonneg.mpr ht₁, sub_le_self _ ht.1⟩, ?_⟩
    rw [circ_sub, circ_one, one_cmul]
    simp [mirror, he, e]

lemma polar : ∃ t ∈ Icc (0 : 𝓡) 1, rad x • circ t = x := by
  by_cases h : rad x = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h, zero_smul, rad_eq_zero.mp h]⟩
  obtain ⟨t, ht, e⟩ := exists_circ (x := (rad x)⁻¹ • x) (by
    rw [rsq_smul, ← sq_rad, ← mul_pow, inv_mul_cancel₀ h, one_pow])
  exact ⟨t, ht, by rw [e, smul_inv_smul₀ h]⟩

lemma exists_rot {x y} (h : rsq x = rsq y) : ∃ t, rot t x = y := by
  obtain ⟨s, -, hs⟩ := polar x
  obtain ⟨u, -, hu⟩ := polar y
  exact ⟨u - s, by rw [← hs, rot_smul, rot_circ, sub_add_cancel,
    show rad x = rad y from congrArg csqrt h, hu]⟩

/-! ### Differentiation -/

lemma fderiv_rsq : fderiv 𝓡 rsq x y = 2 * dot x y := by
  rw [← dirDerivWithin_univ]; chain_cd; rfl

lemma deriv_circ : deriv circ t = (2 * cpi) • perp (circ t) := by
  rw [deriv_as_dirDerivWithin]
  chain_cd
  rw [mul_one]

lemma deriv_roundShort : deriv (roundShort a) t = (-a * (2 * cpi)) • perp (circ (-t)) := by
  rw [deriv_as_dirDerivWithin]
  unfold roundShort
  chain_cd
  simp [smul_smul]

lemma fderiv_rot : fderiv 𝓡 (rot t) x y = rot t y := by
  rw [← dirDerivWithin_univ]; chain_cd; simp

lemma jac_rot : jac (rot t) x = 1 := by simp [jac, fderiv_rot]; simp [wedge]

end

/-! ## Area, divergence and Hamiltonian calculus -/

open Filter
open scoped FastNormed Topology

section

theorem ham_dirDerivWithin (H : Plane → 𝓡) : ham H = fun x =>
    (-dirDerivWithin univ (0, 1) H x, dirDerivWithin univ
      (1, 0) H x) := by funext; simp [ham, dirDerivWithin_univ]

variable {x : Plane} {H : Plane → 𝓡}

theorem regularAt_ham (h : RegularAt H x) : RegularAt (ham H) x := by
  rw [ham_dirDerivWithin]; exact (h.cd _).neg.prod (h.cd _)

theorem div2_ham (h : RegularAt H x) : div2 (ham H) x = 0 := by
  have hh := regularAt_ham h
  rw [div2, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    ← hh.cdr.dirDerivWithin_fst, ← hh.cdr.dirDerivWithin_snd, ham_dirDerivWithin]
  simp only
  rw [(h.cd _).cdr.dirDerivWithin_neg, h.dirDerivWithin_comm, neg_add_cancel]

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model X (fun _ => X₀)]

theorem regularOn_ham_right {f : X → Plane → 𝓡} {S} (h : RegularOn (Function.uncurry f) S)
    (hs : IsOpen S) : RegularOn (fun z => ham (f z.1) z.2) S := by
  simp_rw [ham_dirDerivWithin]
  exact (h.sliceCds_right_open hs [(0, 1)]).neg.prod
    (h.sliceCds_right_open hs [(1, 0)])

end

namespace Disk

/-! ### Directional derivative helpers -/

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

lemma fderiv_eq_dirDerivWithin {f : X → Y} {x v : X} {w : Y} (h : dirDerivWithin univ v f x = w) :
    fderiv 𝓡 f x v = w := by rwa [← dirDerivWithin_univ]

/-- Like `chain_cd` on a `deriv` or `fderiv` equation. -/
syntax &"disk_cd" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| disk_cd $[[$hs,*]]?) =>
  `(tactic| (apply fderiv_eq_dirDerivWithin; chain_cd $[[$hs,*]]?))

variable {X₀ : ℕ → Type} [Model X X₀] {a b : 𝓡}

lemma der_vertical {f : Plane → X} (h : RegularAt f (a, b)) :
    deriv (fun v => f (a, v)) b = fderiv 𝓡 f (a, b) (0, 1) := by
  simpa only [deriv, dirDerivWithin_univ] using h.dirDerivWithin_right 1

lemma der_horizontal {f : Plane → X} (h : RegularAt f (a, b)) :
    deriv (fun u => f (u, b)) a = fderiv 𝓡 f (a, b) (1, 0) := by
  simpa only [deriv, dirDerivWithin_univ] using h.dirDerivWithin_left 1

end

/-! ### Divergence and adjugate -/

variable {x : Plane} {f g : Plane → Plane}

lemma div_sub (hf : RegularAt f x) (hg : RegularAt g x) :
    div2 (fun y => f y - g y) x = div2 f x - div2 g x := by
  simp only [div2, ← dirDerivWithin_univ, hf.cdr.dirDerivWithin_sub hg.cdr]
  exact sub_add_sub_comm ..

lemma div_congr (e : f =ᶠ[𝓝 x] g) : div2 f x = div2 g x := by simp [div2, e.fderiv_eq]

lemma div_id : div2 (fun y => y) x = 2 := by simp [div2]; norm_num

lemma div_product {a : Plane → 𝓡} (ha : RegularAt a x) (hf : RegularAt f x) :
    div2 (fun y => a y • f y) x = fderiv 𝓡 a x (f x) + a x * div2 f x := by
  rw [plane_apply _ (f x)]
  simp [div2, ← dirDerivWithin_univ, ha.cdr.dirDerivWithin_smul hf.cdr]
  ring

lemma div_scale (c : 𝓡) (hf : RegularAt f x) :
    div2 (fun y => c • f y) x = c * div2 f x := by
  rw [div_product (.const c) hf]; simp

lemma div_neg (hf : RegularAt f x) :
    div2 (fun y => -f y) x = -div2 f x := by simpa using div_scale (-1) hf

lemma div_adj (hf : RegularAt f x) (hg : RegularAt g x) :
    div2 (fun y => jacAdj f y (g y)) x =
      wedge (fderiv 𝓡 g x (1, 0)) (fderiv 𝓡 f x (0, 1)) +
      wedge (fderiv 𝓡 f x (1, 0)) (fderiv 𝓡 g x (0, 1)) := by
  let a : Plane := (1, 0)
  let b : Plane := (0, 1)
  have d (v) : dirDerivWithin univ v (fun y => jacAdj f y (g y)) x =
      (wedge (dirDerivWithin univ v g x) (dirDerivWithin univ b f x) + wedge (g x)
        (dirDerivWithin univ v (dirDerivWithin univ b f) x),
      wedge (dirDerivWithin univ v (dirDerivWithin univ a f) x)
        (g x) + wedge (dirDerivWithin univ a f x) (dirDerivWithin univ v g x)) := by
    simp only [jacAdj, ← dirDerivWithin_univ]
    chain_cd [hg, hf.cd (1, 0), hf.cd (0, 1)]
    rfl
  simp only [div2, ← dirDerivWithin_univ, d, a, b]
  rw [hf.dirDerivWithin_comm, wedge_comm (g x)]
  ring

variable {G : 𝓡 → Plane → Plane} {s : 𝓡}

/-- Change in the Jacobian as the map varies. -/
lemma div_rate (hg : RegularAt (Function.uncurry G) (s, x)) :
    div2 (fun y => jacAdj (G s) y (deriv (fun t => G t y) s)) x =
      deriv (fun t => jac (G t) x) s := by
  have d (u) : HasDerivAt (fun t => fderiv 𝓡 (G t) x u)
      (fderiv 𝓡 (fun y => deriv (fun t => G t y) s) x u) s := by
    simp only [← dirDerivWithin_univ, deriv_as_dirDerivWithin]
    exact (hg.dirDerivWithin_swap (1 : 𝓡) u) ▸
      hasDerivAt_dirDerivWithin (hg.reg_cds_right [u]).holdRight.diff
  have h : RegularAt (fun y => deriv (fun t => G t y) s) x := by
    simp only [deriv_as_dirDerivWithin]
    exact (hg.reg_cds_left [1]).holdLeft
  have hs : RegularAt (G s) x := hg.holdLeft
  rw [div_adj hs h]
  exact (hasDerivAt_wedge (d _) (d _)).deriv.symm

/-- Piola identity: divergence of a pulled-back field. -/
lemma div_adj_comp (hf : RegularAt f x) (hg : RegularAt g (f x)) :
    div2 (fun y => jacAdj f y (g (f y))) x = div2 g (f x) * jac f x := by
  rw [div_adj hf (hg.comp hf), fderiv_fun_comp x hg.diff hf.diff, jac, div2_wedge]
  rfl

lemma div_of_horizontal {X : Plane → Plane} {a b} (hx : RegularAt X (a, b))
    (h : ∀ᶠ y in 𝓝 (a, b), (X y).2 = 0) :
    div2 X (a, b) = deriv (fun t => (X (t, b)).1) a := by
  have e : (fun y => (X y).2) =ᶠ[𝓝 (a, b)] fun _ => 0 := h
  rw [div2, der_horizontal hx.fst]
  simp_rw [← dirDerivWithin_univ]
  rw [hx.cdr.dirDerivWithin_fst, ← hx.cdr.dirDerivWithin_snd,
    dirDerivWithin_univ, dirDerivWithin_univ, e.fderiv_eq]
  simp

end Disk
end Meridian
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
