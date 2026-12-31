module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweepFrames
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Cell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzProject
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Frames and screen

Here we develop the theory we need for
ideal polygon construction. In two parts: screen algebra (including
how to design bends) and frames along a flight.

# Screen algebra

* Basic transformations of positive null frames, tilt equivalence.
* The stabilizer of the first column.
* Big-cell coordinates: Lorentz matrices modulo output tilt are locally
  parametrized by the bend transformation ("tilt, rotate, untilt").
* Reachability of all allowed frames at a district event by zero-time bends.

Key results here are `Bruhat.Big.solve` (design of a single bend)
and `Junction.Fine.reaches` (getting between frames).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Entries Est

section

open Mat
open scoped Accelerate FastAdditive Cache SpaceMemo

variable {g F H : Mat 4}

/-! ## Plane rotations -/

theorem rot_zero : rot 0 = one 2 := by
  entries (defs := [rot]) [Real.cos_zero, Real.sin_zero]

theorem rot_add (s t : ℝ) : rot (s+t) = (rot s).mm (rot t) := by
  entries (defs := [rot]) (rw := [Real.cos_add s t, Real.sin_add s t])

theorem rot_tp (t : ℝ) : (rot t).tp = rot (-t) := by
  entries (defs := [rot]) [Real.cos_neg t, Real.sin_neg t]

theorem rot_ok (t : ℝ) : (rot t).IsRot := by
  entries (defs := [IsRot, rot]) [Real.sin_sq_add_cos_sq t]

theorem rot_inv (t : ℝ) : (rot t).inv = rot (-t) :=
  (inv_eq_right_inv (rot_ok t).1).trans (rot_tp t)

variable {R : Mat 2}

theorem ortho_tp (h : R.mm R.tp = one 2) : R.tp.mm R = one 2 := by
  rw [← inv_eq_right_inv h, inv_mm_self (det_ne_of_right_inv h)]

theorem rot_format (h : R.IsRot) :
    R 1 1 = R 0 0 ∧ R 0 1 = -(R 1 0) := by
  entries (gb := 3) [h.1, h.2]

theorem reflection_format (h : R.mm R.tp = one 2) (hd : R.det = -1) :
    R 1 1 = -(R 0 0) ∧ R 0 1 = R 1 0 := by
  entries (gb := 3) [h, hd]

theorem angle_of_unit {x y : ℝ} (h : x*x + y*y = 1) :
    ∃ t, |t| ≤ Real.pi ∧ Real.cos t = x ∧ Real.sin t = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, one_pow]
    exact (Complex.normSq_mk ..).trans h
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨z.arg, Complex.abs_arg_le_pi _, ?_⟩
  rw [Complex.cos_arg hn, Complex.sin_arg, hz, div_one, div_one]
  exact ⟨rfl, rfl⟩

theorem rot_classify (h : R.IsRot) : ∃ t, |t| ≤ Real.pi ∧ rot t = R := by
  obtain ⟨t, ht, hx, hy⟩ := angle_of_unit (x := R 0 0) (y := R 1 0)
    (by entries [ortho_tp h.1])
  exact ⟨t, ht, by entries (defs := [rot]) [rot_format h, hx, hy]⟩

/-! ## Elementary Lorentz transformations -/

theorem tilt_zero : tilt 0 = one 4 := by entries (defs := [tilt])

theorem tilt_add (a b : X 2) : tilt (a+b) = (tilt a).mm (tilt b) := by
  entries (defs := [tilt])

theorem tilt_inv (a : X 2) : (tilt a).inv = tilt (-a) :=
  inv_eq_right_inv (by rw [← tilt_add, add_neg_cancel, tilt_zero])

theorem tilt_lor (a : X 2) : Lor (tilt a) := by
  entries (defs := [Lor, NullFrame, nullMink, tilt])

theorem tilt_det (a : X 2) : (tilt a).det = 1 := by entries (defs := [tilt])

theorem tilt_col (F : Mat 4) (a : X 2) :
    (F.mm (tilt a)).tp 0 = F.tp 0 := by entries (defs := [tilt])

theorem Equipped.byTilt (h : Equipped g F) (a : X 2) : Equipped g (F.mm (tilt a)) where
  nullFrame := frame_mm h.nullFrame (tilt_lor a)
  det := by rw [det_mm, tilt_det, mul_one]; exact h.det
  future := show 0 < (F.mm (tilt a)).tp 0 0 by rw [tilt_col]; exact h.future

open Leg (rotation)

theorem spin_one : spin (one 2) = one 4 := by entries (defs := [spin])

theorem spin_mm (R S : Mat 2) : spin (R.mm S) = (spin R).mm (spin S) := by
  entries (defs := [spin])

theorem spin_lor (h : R.mm R.tp = one 2) : Lor (spin R) := by
  entries (defs := [Lor, NullFrame, nullMink, spin]) [ortho_tp h]

theorem spin_det (R : Mat 2) : (spin R).det = R.det := by entries (defs := [spin])

theorem spin_col (F : Mat 4) (R : Mat 2) :
    (F.mm (spin R)).tp 0 = F.tp 0 := by entries (defs := [spin])

theorem Equipped.bySpin (h : Equipped g F) (hr : R.IsRot) :
    Equipped g (F.mm (spin R)) where
  nullFrame := frame_mm h.nullFrame (spin_lor hr.1)
  det := by rw [det_mm, spin_det, hr.2, mul_one]; exact h.det
  future := show 0 < (F.mm (spin R)).tp 0 0 by rw [spin_col]; exact h.future

theorem boost_one : boost 1 = one 4 := by entries (defs := [boost])

theorem boost_mul (r s : ℝ) : boost (r*s) = (boost r).mm (boost s) := by
  entries (defs := [boost])

variable {r : ℝ}

theorem boost_lor (hr : r ≠ 0) : Lor (boost r) := by
  entries (defs := [Lor, NullFrame, nullMink, boost]) [hr]

theorem boost_det (hr : r ≠ 0) : (boost r).det = 1 := by entries (defs := [boost]) [hr]

theorem boost_col (F : Mat 4) (r : ℝ) :
    (F.mm (boost r)).tp 0 = r • F.tp 0 := by entries (defs := [boost])

theorem Equipped.byBoost (h : Equipped g F) (hr : 0 < r) :
    Equipped g (F.mm (boost r)) where
  nullFrame := frame_mm h.nullFrame (boost_lor hr.ne')
  det := by rw [det_mm, boost_det hr.ne', mul_one]; exact h.det
  future := show 0 < (F.mm (boost r)).tp 0 0 by rw [boost_col]; exact mul_pos hr h.future

theorem spin_boost (R : Mat 2) (r : ℝ) : (spin R).mm (boost r) = (boost r).mm (spin R) := by
  entries (defs := [spin, boost])

theorem boost_tilt (hr : r ≠ 0) (a : X 2) :
    (boost r).mm (tilt a) = (tilt (r • a)).mm (boost r) := by
  entries (defs := [tilt, boost]) [hr]

theorem spin_tilt (hr : R.mm R.tp = one 2) (a : X 2) :
    (spin R).mm (tilt a) = (tilt (R.mv a)).mm (spin R) := by
  entries (defs := [spin, tilt]) [ortho_tp hr]

theorem coneZoom_zero : coneZoom 0 = one 4 := by
  simp only [coneZoom, Pi.zero_apply, Real.exp_zero, rot_zero, spin_one, mm_one, boost_one]

theorem coneZoom_add (r s : X 2) : coneZoom (r+s) = (coneZoom r).mm (coneZoom s) := by
  simp only [coneZoom, Pi.add_apply, Real.exp_add, rot_add, spin_mm, boost_mul]
  rw [mm_assoc, ← mm_assoc (boost (Real.exp (s 0))), ← spin_boost]
  simp only [mm_assoc]

theorem coneZoom_inv (r : X 2) : (coneZoom r).inv = coneZoom (-r) :=
  inv_eq_right_inv (by rw [← coneZoom_add, add_neg_cancel, coneZoom_zero])

theorem coneZoom_lor (r : X 2) : Lor (coneZoom r) :=
  frame_mm (boost_lor (Real.exp_pos _).ne') (spin_lor (rot_ok _).1)

theorem coneZoom_col (F : Mat 4) (r : X 2) :
    (F.mm (coneZoom r)).tp 0 = Real.exp (r 0) • F.tp 0 := by
  rw [coneZoom, ← mm_assoc, spin_col, boost_col]

theorem bend_polarize (F : Mat 4) (a b : X 2) :
    (F.mm (bend a b)).mm (tilt a) = (F.mm (tilt a)).mm (rotation b) := by
  simp only [bend, mm_assoc]
  rw [← tilt_add, neg_add_cancel, tilt_zero, mm_one]

theorem bend_right_tilt (F : Mat 4) (a b t : X 2) :
    (F.mm (bend a b)).mm (tilt t) = (F.mm (tilt t)).mm (bend (a-t) b) := by
  unfold bend
  simp only [mm_assoc]
  rw [← tilt_add (-a) t, ← mm_assoc (tilt t), ← tilt_add, add_sub_cancel,
    neg_sub, neg_add_eq_sub]

theorem bend_add (a b c : X 2) :
    bend a (b+c) = (bend a b).mm (bend a c) := by
  simp only [bend, turn_add, mm_assoc]
  rw [← mm_assoc (tilt (-a)), ← tilt_add, neg_add_cancel, tilt_zero, one_mm]

theorem bend_zero (a : X 2) : bend a 0 = one 4 := by
  rw [bend, turn_zero, mm_one, ← tilt_add, add_neg_cancel, tilt_zero]

theorem bend_inv (a b : X 2) : (bend a b).inv = bend a (-b) := by
  rw [bend, inv_mm, inv_mm, turn_inv, tilt_inv, neg_neg, tilt_inv, ← mm_assoc, bend]

theorem bend_lor (a b : X 2) : Lor (bend a b) :=
  frame_mm (frame_mm (tilt_lor a) (turn_lor b)) (tilt_lor _)

theorem bend_det (a b : X 2) : (bend a b).det = 1 := by
  rw [bend, det_mm, det_mm, tilt_det, turn_det, tilt_det, one_mul, one_mul]

theorem Equipped.byBend (h : Equipped g F) (hg : Temporal g) (a b : X 2) :
    Equipped g (F.mm (bend a b)) := by
  rw [bend, ← mm_assoc, ← mm_assoc]
  exact ((h.byTilt a).byTurn hg b).byTilt _

namespace Tilted

@[refl] theorem refl (F : Mat 4) : Tilted F F := ⟨0, by rw [tilt_zero, mm_one]⟩

@[symm] theorem symm (h : Tilted F H) : Tilted H F := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [mm_assoc, ← tilt_add, add_neg_cancel, tilt_zero, mm_one]⟩

theorem trans {B : Mat 4} (h : Tilted F B) (h' : Tilted B H) : Tilted F H := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a+b, by rw [tilt_add, mm_assoc]⟩

instance : Trans Tilted Tilted Tilted := ⟨trans⟩

theorem first (h : Tilted F H) : F.tp 0 = H.tp 0 := by
  obtain ⟨a, rfl⟩ := h
  exact (tilt_col ..).symm

theorem mm (h : Tilted F H) (A : Mat 4) : Tilted (A.mm F) (A.mm H) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, (mm_assoc ..).symm⟩

end Tilted

/-! ## Little group

A Lorentz matrix fixing the first column is exactly a spin (or
orthogonal screen transformation) followed by a tilt, applied to
vectors in that order. -/

open Bruhat (mid)

/-- Coordinate of the tilt in a little-group element. -/
def lever (F : Mat 4) : X 2 := ![F 1 3, F 2 3]

structure Little (F : Mat 4) : Prop where
  lor : Lor F
  fixes : F.tp 0 = (one 4).tp 0

namespace Little

variable (h : Little F)
include h

theorem row : F 3 = one 4 3 := by
  have h' : ∀ j, nullMink.bil (F.tp 0) (F.tp j) = nullMink 0 j := h.lor.bil_col 0
  rw [h.fixes] at h'
  entries (defs := [nullMink]) [h']

theorem ortho : (mid F).mm (mid F).tp = one 2 := by
  have a : (mid F).tp.mm (mid F) = one 2 := by
    entries (defs := [Lor, NullFrame, nullMink, mid]) (rw := [h.row]) [h.lor]
  simpa only [tp_tp] using ortho_tp (R := (mid F).tp) (by rwa [tp_tp])

theorem form : F = (tilt (lever F)).mm (spin (mid F)) := by
  entries (defs := [Lor, NullFrame, nullMink, tilt, lever, spin, mid])
    (rw := [h.row, h.fixes]) [h.lor]

theorem tilted : Tilted F (spin (mid F)) := by
  have e : (mid F).mv ((mid F).tp.mv (lever F)) = lever F := by
    rw [← mm_mv, h.ortho, one_mv]
  exact Tilted.symm ⟨(mid F).tp.mv (lever F), by rw [spin_tilt h.ortho, e]; exact h.form⟩

theorem det : (mid F).det = F.det := by
  symm
  exact (congrArg Mat.det h.form).trans (by rw [det_mm, tilt_det, spin_det, one_mul])

theorem det_sign : (mid F).det = 1 ∨ (mid F).det = -1 := by
  have e := congrArg Mat.det h.ortho
  rw [det_mm, det_tp, det_one] at e
  exact mul_self_eq_one_iff.mp e

theorem rot (hd : 0 < F.det) : (mid F).IsRot := by
  refine ⟨h.ortho, h.det_sign.resolve_right ?_⟩
  rw [h.det]
  exact ne_of_gt ((neg_neg_of_pos zero_lt_one).trans hd)

theorem det_neg (hd : F.det < 0) : (mid F).det = -1 :=
  h.det_sign.resolve_left (by rw [h.det]; exact ne_of_lt (hd.trans zero_lt_one))

end Little

theorem little_relative (f : NullFrame g F) (h : NullFrame g H)
    (e : F.tp 0 = H.tp 0) : Little (F.inv.mm H) where
  lor := frame_relative f h
  fixes := by rw [col_mm, ← e, ← col_mm, inv_mm_self f.det]

/-- A convenient criterion for tilt equivalence from columns. -/
theorem tilted_of_cols (f : NullFrame g F) (h : NullFrame g H)
    (e : F.tp 0 = H.tp 0)
    (cols : ∀ i : Fin 4, i = 1 ∨ i = 2 → ∃ r : ℝ, H.tp i = F.tp i + r • F.tp 0) :
    Tilted F H := by
  have c (i) (hi : i = 1 ∨ i = 2) :
      ∃ r : ℝ, (F.inv.mm H).tp i = (one 4).tp i + r • (one 4).tp 0 := by
    obtain ⟨r, er⟩ := cols i hi
    exact ⟨r, by rw [col_mm, er, mv_add, mv_smul, ← col_mm, ← col_mm, inv_mm_self f.det]⟩
  obtain ⟨x, hx⟩ := c 1 (.inl rfl)
  obtain ⟨y, hy⟩ := c 2 (.inr rfl)
  have id : mid (F.inv.mm H) = one 2 := by
    entries (stop := [Mat.mm]) (defs := [mid]) [hx, hy]
  have s := (little_relative f h e).tilted.symm.mm F
  rwa [cancel_inv f.det, id, spin_one, mm_one] at s

/-! ## Bruhat chart

Any Lorentz matrix H with positive determinant and negative d=H₃₀
is a bend modulo output tilt. To see this we first strip down to
the stabilizer and identify sufficient data (d, u and Schur) for
equality modulo tilt. Then we check formulas solving for the bend
parameters. A seed picks a branch: we work on the open set `Big`.
(Existence of a good seed follows since the Schur complement is
a reflection, not identity; we don't need this generality.)
We can recover any known bend (with nonzero second parameter),
using that parameter as seed, enabling local inversion. -/

namespace Bruhat

/-- Pivot to identify the stabilizer coordinates (block-swap). -/
def pivot (x : ℝ) : Mat 4 :=
  ![![0, 0, 0, x⁻¹], ![0, 1, 0, 0], ![0, 0, 1, 0], ![x, 0, 0, 0]]

def strip (H : Mat 4) : Mat 4 :=
  ((pivot (d H)).mm (tilt (-((d H)⁻¹ • u H)))).mm H

theorem strip_mid (H : Mat 4) : mid (strip H) = schur H := by
  entries (defs := [mid, foot, schur, strip, pivot, tilt])

theorem pivot_lor {x : ℝ} (hx : x ≠ 0) : Lor (pivot x) := by
  entries (defs := [Lor, NullFrame, nullMink, pivot]) [hx]

theorem strip_det (hd : d H ≠ 0) : (strip H).det = -H.det := by
  have e : (pivot (d H)).det = -1 := by entries (defs := [pivot]) [hd]
  rw [strip, det_mm, det_mm, e, tilt_det, mul_one, neg_one_mul]

theorem strip_little (h : Lor H) (hd : d H ≠ 0) : Little (strip H) := by
  have hh : Lor (strip H) := frame_mm (frame_mm (pivot_lor hd) (tilt_lor _)) h
  have cols :
      strip H 0 0 = 1 ∧ strip H 1 0 = 0 ∧ strip H 2 0 = 0 := by
    entries (defs := [strip, tilt, u, d, pivot]) [hd]
  refine ⟨hh, ?_⟩
  entries (defs := [nullMink]) (rw := [cols]) [pair_00 hh]

theorem ext (f : Lor F) (h : Lor H) (dn : d H ≠ 0)
    (ed : d F = d H) (eu : u F = u H) (es : schur F = schur H) :
    Tilted F H := by
  have a := (strip_little f (by rwa [ed])).tilted
  have b := (strip_little h dn).tilted
  rw [strip_mid, es, ← strip_mid] at a
  have c := a.trans b.symm
  rw [strip, strip, ed, eu] at c
  have lor := frame_mm (pivot_lor dn) (tilt_lor (-((d H)⁻¹ • u H)))
  simpa only [inv_cancel lor.det] using
    c.mm ((pivot (d H)).mm (tilt (-((d H)⁻¹ • u H)))).inv

theorem bend_d (a b : X 2) : d (bend a b) = -(b ⬝ᵥ b) / 2 := by
  entries (defs := [bend, d, rotation, tilt])

theorem bend_u (a b : X 2) : u (bend a b) = b + d (bend a b) • a := by
  entries (defs := [bend, d, u, rotation, tilt])

theorem bend_schur {a b : X 2} (hd : d (bend a b) ≠ 0) :
    schur (bend a b) = fun i j => one 2 i j + b i * b j / d (bend a b) := by
  entries (defs := [schur, bend, mid, foot, d, u, rotation, tilt]) [hd]

theorem bend_neg (a : X 2) {b : X 2} (hb : b ≠ 0) : d (bend a b) < 0 := by
  rw [bend_d, ← len_sq_dot]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (len_pos.mpr hb) _)) (by norm_num)

/-! ### Solving for the bend -/

variable {seed : X 2}

namespace Big

variable (s : Big H seed)
include s

theorem len_b : len (b H seed) = Real.sqrt (-2 * d H) := by
  have h := len_pos.mpr s.ne
  rw [b, len_smul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) h.le),
    div_mul_cancel₀ _ h.ne']

theorem b_ne : b H seed ≠ 0 :=
  len_pos.mp (by rw [s.len_b]; exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) s.neg))

theorem dot_b : b H seed ⬝ᵥ b H seed = -2 * d H := by
  rw [← len_sq_dot, s.len_b, Real.sq_sqrt (mul_pos_of_neg_of_neg (by norm_num) s.neg).le]

theorem reflection (h : Lor H) (hp : 0 < H.det) :
    schur H = fun i j => one 2 i j + b H seed i * b H seed j / d H := by
  have sl := strip_little h s.neg.ne
  have neg : (strip H).det < 0 := by rw [strip_det s.neg.ne]; exact neg_neg_of_pos hp
  have fmt := reflection_format sl.ortho (sl.det_neg neg)
  have ort := sl.ortho
  rw [strip_mid] at fmt ort
  have eig : (schur H).mv (b H seed) = -(b H seed) := by
    rw [b, mv_smul, ← smul_neg]
    congr 1
    have sym : (schur H).tp = schur H := by entries [fmt]
    rw [sym] at ort
    rw [axis, mv_sub, ← mm_mv, ort, one_mv, neg_sub]
  entries (gb := 3) (rw := [fmt]) [eig, s.dot_b, s.neg.ne]

/-- The recovered bend realizes H modulo output tilt. -/
theorem solve (h : Lor H) (hp : 0 < H.det) :
    Tilted (bend (a H seed) (b H seed)) H := by
  have ed : d (bend (a H seed) (b H seed)) = d H := by
    rw [bend_d, s.dot_b]; ring
  refine ext (bend_lor ..) h s.neg.ne ed ?_ ?_
  · rw [bend_u, ed, a, smul_smul, mul_inv_cancel₀ s.neg.ne, one_smul, add_sub_cancel]
  · rw [bend_schur (by rw [ed]; exact s.neg.ne), ed]
    exact (s.reflection h hp).symm

end Big

/-! ### Recovering a known bend -/

variable (x : X 2) {y : X 2} (hy : y ≠ 0)
include hy

theorem axis_bend : axis (bend x y) y = (2 : ℝ) • y := by
  have h := (bend_neg x hy).ne
  rw [axis, bend_schur h, bend_d]
  rw [bend_d] at h
  entries [h]

theorem big_bend : Big (bend x y) y :=
  ⟨bend_neg x hy, by rw [axis_bend x hy]; exact smul_ne_zero (by norm_num) hy⟩

theorem recover_b : b (bend x y) y = y := by
  have he : -2 * d (bend x y) = len y ^ 2 := by rw [bend_d, len_sq_dot]; ring
  rw [b, he, Real.sqrt_sq (len_nonneg y), axis_bend x hy,
    len_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  entries [len_ne_zero.mpr hy]

theorem recover_a : a (bend x y) y = x := by
  rw [a, bend_u, recover_b x hy, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (bend_neg x hy).ne, one_smul]

end Bruhat

/-! ## Smoothness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {j : ℕ∞}

namespace Reg

variable {r : 𝕊 (E → ℝ)} {A : 𝕊 (E → Mat 4)}

@[est] theorem sqrt (h : Reg j r x) (hx : tip r x ≠ 0) :
    Reg j (fun y => Real.sqrt (r y)) x :=
  h.smooth (contDiffAt_id.sqrt hx)

@[est] theorem sin (h : Reg j r x) :
    Reg j (fun y => Real.sin (r y)) x :=
  h.smooth Real.contDiff_sin.contDiffAt

@[est] theorem cos (h : Reg j r x) :
    Reg j (fun y => Real.cos (r y)) x :=
  h.smooth Real.contDiff_cos.contDiffAt

@[est] theorem exp (h : Reg j r x) :
    Reg j (fun y => Real.exp (r y)) x :=
  h.smooth Real.contDiff_exp.contDiffAt

@[est] theorem tilt {a : 𝕊 (E → X 2)} (h : Reg j a x) :
    Reg j (fun y => tilt (a y)) x := by
  unfold Transmit.tilt
  est_core
  exact two_ne_zero

@[est] theorem rot (h : Reg j r x) :
    Reg j (fun y => rot (r y)) x := by unfold Transmit.rot; est

@[est] theorem spin {R : 𝕊 (E → Mat 2)} (h : Reg j R x) :
    Reg j (fun y => spin (R y)) x := by unfold Transmit.spin; est

@[est] theorem boost (h : Reg j r x) (hx : tip r x ≠ 0) :
    Reg j (fun y => boost (r y)) x := by unfold Transmit.boost; est

@[est] theorem coneZoom {a : 𝕊 (E → X 2)} (h : Reg j a x) :
    Reg j (fun y => coneZoom (a y)) x :=
  ((h.apply 0).exp.boost (Real.exp_ne_zero _)).mm (h.apply 1).rot.spin

@[est] theorem bend {a b : 𝕊 (E → X 2)} (h : Reg j a x) (h' : Reg j b x) :
    Reg j (fun y => bend (a y) (b y)) x :=
  (h.tilt.mm h'.rotation).mm h.neg.tilt

open Bruhat

@[est] theorem brD (h : Reg j A x) :
    Reg j (fun y => d (A y)) x := (h.apply 3).apply 0

@[est] theorem brU (h : Reg j A x) :
    Reg j (fun y => u (A y)) x := by unfold u; est

@[est] theorem brSchur (h : Reg j A x) (hx : d (tip A x) ≠ 0) :
    Reg j (fun y => schur (A y)) x := by
  have hm : Reg j (fun y => mid (A y)) x := by unfold mid; est
  have hf : Reg j (fun y => foot (A y)) x := by unfold foot; est
  exact pi fun _ => pi fun _ => ((hm.apply _).apply _).sub
    (((h.brU.apply _).mul (hf.apply _)).div h.brD hx)

variable {s : 𝕊 (E → X 2)}

@[est] theorem brAxis (h : Reg j A x) (hs : Reg j s x) (hx : d (tip A x) ≠ 0) :
    Reg j (fun y => Bruhat.axis (A y) (s y)) x :=
  hs.sub ((h.brSchur hx).mv hs)

@[est] theorem brB (h : Reg j A x) (hs : Reg j s x) (hx : Big (tip A x) (tip s x)) :
    Reg j (fun y => b (A y) (s y)) x :=
  let ha := h.brAxis hs hx.neg.ne
  ((((fix (-2)).mul h.brD).sqrt (mul_ne_zero (by norm_num) hx.neg.ne)).div
    (ha.len hx.ne) (len_ne_zero.mpr hx.ne)).smul ha

@[est] theorem brA (h : Reg j A x) (hs : Reg j s x) (hx : Big (tip A x) (tip s x)) :
    Reg j (fun y => a (A y) (s y)) x :=
  (h.brD.inv hx.neg.ne).smul (h.brU.sub (h.brB hs hx))

end Reg

/-- To get smoothness statements by Reg on constant staircase. -/
theorem cat_of_reg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] {f : E → F} (h : Reg j f x) : CAt j f x :=
  h.cat

open Filter Topology

theorem Bruhat.isOpen : IsOpen {x : Mat 4 × X 2 | Big x.1 x.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p (hp : Big p.1 p.2)
  have h : Reg ⊤ (fun x => x) p := .id
  filter_upwards [h.fst.brD.cat.continuousAt.eventually_lt continuousAt_const hp.neg,
    (h.fst.brAxis h.snd hp.neg.ne).cat.continuousAt.eventually_ne hp.ne]
    with q hd ha using ⟨hd, ha⟩

/-! ## Reach by zero-time bends

At a district event we can get from any allowed frame to any other
by a nonempty sequence of nonzero bends. First we get the local result
up to tilt using the Bruhat chart. Then we show all tilts reachable by
taking a commutator with a boost. We globalize via connectedness.
-/

theorem nose_tilt (g F : Mat 4) (a : X 2) :
    nose g (F.mm (tilt a)) = nose g F := by rw [nose, tilt_col]; rfl

@[est] theorem Reg.nose {g F : 𝕊 (E → Mat 4)} (h : Reg j g x) (h' : Reg j F x) :
    Reg j (fun y => nose (g y) (F y)) x := h.mom (h'.tp.apply 0)

structure Junction where
  g : Mat 4
  temporal : Temporal g
  front : Set (X 3)
  back : Set (X 3)
  openFront : IsOpen front
  openBack : IsOpen back
  conn : IsPreconnected front
  populated : front.Nonempty
  poles : back.Nonempty
  ne : 0 ∉ front
  scale {r : ℝ} {q : X 3} : 0 < r → q ∈ back → r • q ∈ back

namespace Junction

variable (s : Junction)

/-- Allowed frame. -/
structure Fine (F : Mat 4) : Prop extends Equipped s.g F where
  mem : nose s.g F ∈ s.front

/-- Open safety condition on bend. -/
structure Free (F : Mat 4) (a b : X 2) : Prop where
  sweep (θ : ℝ) : θ ∈ Set.Icc (0 : ℝ) 1 → nose s.g (F.mm (bend a (θ • b))) ∈ s.front
  pole : poleMom s.g (F.mm (tilt a)) ∈ s.back

structure Step (F : Mat 4) (a b : X 2) : Prop extends Free s F a b where
  ne : b ≠ 0

/-- Reachable by a nonempty sequence of steps. -/
inductive Reach : Mat 4 → Mat 4 → Prop where
  | step {F a b} : s.Step F a b → Reach F (F.mm (bend a b))
  | trans {F H K} : Reach F H → Reach H K → Reach F K

variable {s} {a b : X 2}

theorem Fine.byTilt (f : s.Fine F) (a : X 2) : s.Fine (F.mm (tilt a)) :=
  ⟨f.toEquipped.byTilt a, by rw [nose_tilt]; exact f.mem⟩

theorem Step.fine (p : s.Step F a b) (f : s.Fine F) :
    s.Fine (F.mm (bend a b)) :=
  ⟨f.toEquipped.byBend s.temporal a b, by
    simpa only [one_smul] using p.sweep 1 ⟨zero_le_one, le_rfl⟩⟩

theorem Reach.fine (p : s.Reach F H) : s.Fine F → s.Fine H := by
  induction p with
  | step h => exact h.fine
  | trans _ _ h k => exact fun f => k (h f)

theorem Free.openAt (p : s.Free F a b) :
    ∀ᶠ x in 𝓝 (F, a, b), s.Free x.1 x.2.1 x.2.2 := by
  let P := Mat 4 × X 2 × X 2
  let v (z : P × ℝ) := nose s.g (z.1.1.mm (bend z.1.2.1 (z.2 • z.1.2.2)))
  have sw : ∀ᶠ x in 𝓝 (F, a, b), ∀ θ ∈ Set.Icc (0 : ℝ) 1, v (x, θ) ∈ s.front := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hn : CAt 1 v ((F, a, b), θ) := by apply cat_of_reg; unfold v; est
    exact hn.continuousAt.eventually (s.openFront.mem_nhds (p.sweep θ hθ))
  have hp : CAt 1 (fun z => poleMom s.g (z.1.mm (tilt z.2.1))) (F, a, b) := by
    apply cat_of_reg; unfold poleMom; est
  filter_upwards [sw, hp.continuousAt.eventually (s.openBack.mem_nhds p.pole)]
    with z hv hb using ⟨hv, hb⟩

theorem Step.openAt (p : s.Step F a b) :
    ∀ᶠ x in 𝓝 (F, a, b), s.Step x.1 x.2.1 x.2.2 :=
  (p.toFree.openAt.and (continuousAt_snd.snd.eventually_ne p.ne)).mono fun _ h => ⟨h.1, h.2⟩

theorem Step.reverse (p : s.Step F a b) : s.Step (F.mm (bend a b)) a (-b) where
  sweep θ ht := by
    have he := p.sweep (1-θ) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rw [sub_smul, one_smul] at he
    rwa [mm_assoc, ← bend_add, smul_neg, ← sub_eq_add_neg]
  pole := by
    rw [poleMom, bend_polarize, turn_col]
    exact p.pole
  ne := neg_ne_zero.mpr p.ne

theorem Reach.symm (p : s.Reach F H) : s.Reach H F := by
  induction p with
  | step h =>
      have j := Reach.step h.reverse
      rwa [mm_assoc, ← bend_add, add_neg_cancel, bend_zero, mm_one] at j
  | trans _ _ h k => exact k.trans h

theorem Step.byTilt (p : s.Step F a b) (t : X 2) :
    s.Step (F.mm (tilt t)) (a-t) b where
  sweep θ ht := by rw [← bend_right_tilt, nose_tilt]; exact p.sweep θ ht
  pole := by rw [mm_assoc, ← tilt_add, add_sub_cancel]; exact p.pole
  ne := p.ne

theorem Reach.byTilt (p : s.Reach F H) (t : X 2) :
    s.Reach (F.mm (tilt t)) (H.mm (tilt t)) := by
  induction p with
  | step h => rw [bend_right_tilt]; exact .step (h.byTilt t)
  | trans _ _ h k => exact h.trans k

theorem Reach.stable (p : s.Reach F H) :
    ∀ᶠ M in 𝓝 (one 4), s.Reach (M.mm F) (M.mm H) := by
  induction p with
  | @step F a b h =>
      have c : Tendsto (fun M => (M.mm F, a, b)) (𝓝 (one 4)) (𝓝 (F, a, b)) := by
        have d : Reg 1 (fun M => (M.mm F, a, b)) (one 4) := by est
        simpa only [ContinuousAt, tip, one_mm] using d.cat.continuousAt
      filter_upwards [c.eventually h.openAt] with M hM
      rw [← mm_assoc]; exact .step hM
  | trans _ _ h k => exact (h.and k).mono fun _ p => p.1.trans p.2

/-! ### Existence of a step -/

theorem Fine.launch (f : s.Fine F) (h : poleMom s.g (F.mm (tilt a)) ∈ s.back) :
    ∃ b, s.Step F a b := by
  have fr : s.Free F a 0 := ⟨fun θ _ => by rw [smul_zero, bend_zero, mm_one]; exact f.mem, h⟩
  have c : Tendsto (fun b => (F, a, b)) (𝓝 (0 : X 2)) (𝓝 (F, a, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have e : ∀ᶠ b in 𝓝[≠] (0 : X 2), s.Step F a b :=
    ((c.eventually fr.openAt).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).mono
      fun _ h => ⟨h.1, h.2⟩
  exact e.exists

theorem tilt_to (f : NullFrame g F) {n : X 4}
    (hn : g.bil n n = 0) (hp : g.bil (F.tp 0) n = 1) :
    ∃ a, (F.mm (tilt a)).tp 3 = n := by
  obtain ⟨v, rfl⟩ := mv_surjective f.det n
  have hv := f.bil_mv ((one 4).tp 0) v
  rw [← col_mm, mm_one, hp] at hv
  rw [f.bil_mv] at hn
  have v3 : v 3 = 1 := by entries (defs := [nullMink]) [hv]
  refine ⟨![v 1, v 2], ?_⟩
  rw [col_mm]
  exact congrArg F.mv (by entries (defs := [tilt, nullMink]) (rw := [v3]) [hn])

private theorem transverse (s : Junction) {p : X 3} (hp : p ≠ 0) :
    ∃ q ∈ s.back, q ∉ ℝ ∙ p := by
  by_contra! h
  have e : ℝ ∙ p = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _
      (s.poles.mono (interior_maximal (fun x hx => h x hx) s.openBack))
  have hr := finrank_span_singleton (K := ℝ) hp
  rw [e, finrank_top, Module.finrank_fin_fun] at hr
  exact absurd hr (by decide)

theorem Fine.step (f : s.Fine F) : ∃ a b, s.Step F a b := by
  obtain ⟨q, hq, hqi⟩ := transverse s (mom_ne s.temporal f.light)
  have nq : q ≠ 0 := by rintro rfl; exact hqi (Submodule.zero_mem _)
  have l := Ray.lightlike_vel s.temporal nq
  let d := s.g.bil (F.tp 0) (Ray.vel s.g 0 q)
  have hd : d < 0 := by
    refine lt_of_le_of_ne (s.temporal.bil_nonpos f.light.future l.future) ?_
    intro e
    obtain ⟨r, _, he⟩ := s.temporal.bil_eq_zero f.light.future l.future f.light.ne e
    apply hqi
    rw [← mom_vel s.temporal q, he, mom_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨a, he⟩ := tilt_to f.nullFrame (n := d⁻¹ • Ray.vel s.g 0 q)
    (by rw [bil_smul_left, bil_smul_right, l.1, smul_zero, smul_zero])
    (by rw [bil_smul_right]; exact inv_mul_cancel₀ hd.ne)
  refine ⟨a, f.launch ?_⟩
  rw [poleMom, he, mom_smul, mom_vel s.temporal, ← neg_smul]
  exact s.scale (neg_pos.mpr (inv_lt_zero.mpr hd)) hq

theorem over (s : Junction) {p : X 3} (hp : p ∈ s.front) :
    ∃ F, s.Fine F ∧ nose s.g F = p := by
  have l := Ray.lightlike_vel s.temporal (show p ≠ 0 by rintro rfl; exact s.ne hp)
  obtain ⟨F, n, (e : F.tp 0 = _), d⟩ := s.temporal.lorentz.exists_nullFrame l.1 l.ne
  have r : nose s.g F = p := by rw [nose, e, mom_vel s.temporal]
  have v : 0 < F.tp 0 0 := by rw [e]; exact light_pos l
  exact ⟨F, ⟨⟨n, d, v⟩, by rwa [r]⟩, r⟩

theorem some_fine (s : Junction) : ∃ F, s.Fine F := by
  obtain ⟨_, hp⟩ := s.populated
  obtain ⟨F, f, _⟩ := s.over hp
  exact ⟨F, f⟩

/-- We can find an allowed step at any prescribed first bend parameter. -/
theorem custom_step (s : Junction) (a : X 2) : ∃ F b, s.Fine F ∧ s.Step F a b := by
  obtain ⟨F, f⟩ := s.some_fine
  obtain ⟨u, b, p⟩ := f.step
  exact ⟨_, b, f.byTilt (u-a), by simpa using p.byTilt (u-a)⟩

/-! ### Local reachability -/

theorem Step.openReach (p : s.Step F a b) (f : s.Fine F) :
    ∀ᶠ H in 𝓝 (F.mm (bend a b)), Equipped s.g H →
      ∃ K, s.Reach F K ∧ Tilted K H := by
  let W (H : Mat 4) := F.inv.mm H
  let x := F.mm (bend a b)
  have e : W x = bend a b := inv_cancel f.det.ne' _
  have bx : Bruhat.Big (W x) b := e.symm ▸ Bruhat.big_bend a p.ne
  have w : Reg 1 W x := .mm (.fix _) .id
  have pair : Tendsto (fun H => (F, Bruhat.a (W H) b, Bruhat.b (W H) b))
      (𝓝 x) (𝓝 (F, a, b)) := by
    have c := ((Reg.fix F).pair ((w.brA (.fix b) bx).pair (w.brB (.fix b) bx))).cat.continuousAt
    simpa only [ContinuousAt, tip, e, Bruhat.recover_a a p.ne, Bruhat.recover_b a p.ne] using c
  filter_upwards [pair.eventually p.openAt,
    (w.pair (.fix b)).cat.continuousAt.eventually (Bruhat.isOpen.mem_nhds bx)]
    with H step (big : Bruhat.Big (F.inv.mm H) b) h
  refine ⟨_, .step step, ?_⟩
  have q := (big.solve (frame_relative f.nullFrame h.nullFrame) (f.relative_det h)).mm F
  rwa [cancel_inv f.det.ne'] at q

namespace Fine

variable (f : s.Fine F)
include f

theorem near_tilted :
    ∀ᶠ H in 𝓝 F, Equipped s.g H → ∃ K, s.Reach F K ∧ Tilted K H := by
  obtain ⟨a, b, p⟩ := f.step
  have h := p.reverse.openReach (p.fine f)
  rw [mm_assoc, ← bend_add, add_neg_cancel, bend_zero, mm_one] at h
  filter_upwards [h] with H prop hH
  obtain ⟨K, r, t⟩ := prop hH
  exact ⟨K, (Reach.step p).trans r, t⟩

theorem reach_boost :
    ∃ r : ℝ, 0 < r ∧ r ≠ 1 ∧ ∃ e, s.Reach F ((F.mm (boost r)).mm (tilt e)) := by
  have c : Tendsto (fun r => F.mm (boost r)) (𝓝 1) (𝓝 F) := by
    have h : Reg 1 (fun r => F.mm (boost r)) 1 := .mm (.fix _) (.boost .id one_ne_zero)
    simpa only [ContinuousAt, tip, boost_one, mm_one] using h.cat.continuousAt
  obtain ⟨r, gt, h⟩ :=
    ((frequently_gt_nhds (1 : ℝ)).and_eventually (c.eventually f.near_tilted)).exists
  have hr := zero_lt_one.trans gt
  obtain ⟨K, p, t⟩ := h (f.byBoost hr)
  obtain ⟨e, rfl⟩ := t.symm
  exact ⟨r, hr, gt.ne', e, p⟩

/-- Commutator trick: a path to a boosted (and possibly tilted)
frame gives reachability of small tilts. There is exact equivariance
by simultaneous right tilting; also local stability under left
multiplication. Use both so the two effects cancel at one end. -/
theorem small_tilts : ∀ᶠ x in 𝓝 0, s.Reach F (F.mm (tilt x)) := by
  obtain ⟨r, hr, hr', e, p⟩ := f.reach_boost
  let k (x : X 2) := (r-1)⁻¹ • x
  let A (x) := (F.mm (tilt (r • k x))).mm F.inv
  have c : Tendsto A (𝓝 0) (𝓝 (one 4)) := by
    have h : Reg 1 A 0 :=
      .mm (.mm (.fix _) (.tilt (.smul (.fix _) (.smul (.fix _) .id)))) (.fix _)
    simpa only [ContinuousAt, tip, A, k, smul_zero, tilt_zero, mm_one, mm_inv f.det.ne']
      using h.cat.continuousAt
  filter_upwards [c.eventually p.stable] with x q
  have af : (A x).mm F = F.mm (tilt (r • k x)) := by
    unfold A; rw [mm_assoc, inv_mm_self f.det.ne', mm_one]
  have v : r • k x + -k x = x := by
    rw [← sub_eq_add_neg]
    nth_rw 2 [← one_smul ℝ (k x)]
    rw [← sub_smul]
    exact smul_inv_smul₀ (sub_ne_zero.mpr hr') _
  rw [← mm_assoc, ← mm_assoc, af] at q
  have l := q.byTilt (-k x)
  simp only [mm_assoc] at l
  rw [← tilt_add (r • _) (-k x), v, ← mm_assoc (tilt (r • _)), ← boost_tilt hr.ne',
    mm_assoc, ← tilt_add e, ← tilt_add, add_left_comm, add_neg_cancel, add_zero,
    ← mm_assoc] at l
  exact p.trans l.symm

end Fine

private theorem connected {T : Type} [TopologicalSpace T]
    {S : Set T} (conn : IsPreconnected S) (g : T → Mat 4)
    (locality : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, s.Reach (g x) (g y))
    {x y : T} (hx : x ∈ S) (hy : y ∈ S) : s.Reach (g x) (g y) :=
  conn.induction₂ (fun u v => s.Reach (g u) (g v))
    (fun z hz => (locality z hz).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Reach.trans) (fun _ _ _ _ => Reach.symm)
    hx hy

namespace Fine

variable (f : s.Fine F)
include f

theorem tilts (x : X 2) : s.Reach F (F.mm (tilt x)) := by
  have local_tilt (z : X 2) (_ : z ∈ Set.univ) :
      ∀ᶠ y in 𝓝 z, s.Reach (F.mm (tilt z)) (F.mm (tilt y)) := by
    have c : Tendsto (fun y => y - z) (𝓝 z) (𝓝 0) :=
      (sub_self z) ▸ (tendsto_id.sub tendsto_const_nhds)
    filter_upwards [c.eventually (f.byTilt z).small_tilts] with y hy
    rwa [mm_assoc, ← tilt_add, add_sub_cancel] at hy
  have h := connected isPreconnected_univ (fun z => F.mm (tilt z)) local_tilt
    (Set.mem_univ 0) (Set.mem_univ x)
  rwa [tilt_zero, mm_one] at h

theorem near : ∀ᶠ H in 𝓝 F, Equipped s.g H → s.Reach F H := by
  filter_upwards [f.near_tilted] with H h hH
  obtain ⟨K, p, e, rfl⟩ := h hH
  exact p.trans ((p.fine f).tilts e)

theorem bySpin (hr : R.IsRot) : s.Fine (F.mm (spin R)) :=
  ⟨f.toEquipped.bySpin hr, by rw [nose, spin_col]; exact f.mem⟩

theorem spins (hr : R.IsRot) : s.Reach F (F.mm (spin R)) := by
  obtain ⟨r, _, rfl⟩ := rot_classify hr
  let G (z : ℝ) := F.mm (spin (rot z))
  have n (z) (_ : z ∈ Set.univ) : ∀ᶠ y in 𝓝 z, s.Reach (G z) (G y) := by
    have h : Reg 1 G z := .mm (.fix _) (.spin (.rot .id))
    filter_upwards [h.cat.continuousAt.eventually (f.bySpin (rot_ok z)).near] with y e
      using e (f.bySpin (rot_ok y)).toEquipped
  have p := connected isPreconnected_univ G n (Set.mem_univ 0) (Set.mem_univ r)
  simpa only [G, rot_zero, spin_one, mm_one] using p

theorem fiber (h : s.Fine H) (e : nose s.g F = nose s.g H) : s.Reach F H := by
  have c : F.tp 0 = H.tp 0 := by
    have v := congrArg (Ray.vel s.g 0) e
    simpa only [nose, vel_mom s.temporal f.light, vel_mom s.temporal h.light] using v
  have l := little_relative f.nullFrame h.nullFrame c
  have r := l.rot (f.relative_det h.toEquipped)
  obtain ⟨t, et⟩ := l.tilted.symm.mm F
  rw [cancel_inv f.det.ne'] at et
  rw [et]
  exact (f.spins r).trans ((f.bySpin r).tilts t)

theorem local_over : ∀ᶠ q in 𝓝 (nose s.g F), ∃ A, s.Fine A ∧ nose s.g A = q ∧ s.Reach F A := by
  obtain ⟨B, base, cB, p⟩ := f.nullFrame.local_family
  have ne := mom_ne s.temporal f.light
  have c : Tendsto (fun q => (s.g, Ray.vel s.g 0 q)) (𝓝 (nose s.g F)) (𝓝 (s.g, F.tp 0)) := by
    have r : Reg 1 (fun q => (s.g, Ray.vel s.g 0 q)) (nose s.g F) :=
      .pair (.fix _) (.vel (.fix _) .id s.temporal ne)
    simpa only [ContinuousAt, tip, nose, vel_mom s.temporal f.light] using r.cat.continuousAt
  have c' : Tendsto (fun q => B s.g (Ray.vel s.g 0 q)) (𝓝 (nose s.g F)) (𝓝 F) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, base] using
      cB.continuousAt.tendsto.comp c
  filter_upwards [s.openFront.mem_nhds f.mem, c.eventually p, c'.eventually f.near,
    c'.eventually (Mat.continuous_det.continuousAt.eventually (lt_mem_nhds f.det))]
    with q hq cert step det
  have nq : q ≠ 0 := by rintro rfl; exact s.ne hq
  obtain ⟨nf, (first : (B s.g (Ray.vel s.g 0 q)).tp 0 = _)⟩ :=
    cert s.temporal.lorentz.symm (Ray.lightlike_vel s.temporal nq).1
  have e : nose s.g (B s.g (Ray.vel s.g 0 q)) = q := by rw [nose, first, mom_vel s.temporal]
  have pos : 0 < (B s.g (Ray.vel s.g 0 q)).tp 0 0 := by rw [first]; exact vel_pos s.temporal nq
  have eqp : Equipped _ _ := ⟨nf, det, pos⟩
  exact ⟨_, ⟨eqp, by rwa [e]⟩, e, step eqp⟩

/-- Reachability of any pair of allowed frames at this event. -/
theorem reaches (h : s.Fine H) : s.Reach F H := by
  choose! A a e using fun x (hx : x ∈ s.front) => s.over hx
  have n (x) (hx : x ∈ s.front) : ∀ᶠ y in 𝓝 x, s.Reach (A x) (A y) := by
    have j := (a x hx).local_over
    rw [e x hx] at j
    filter_upwards [j, s.openFront.mem_nhds hx] with y jy hy
    obtain ⟨C, c, ec, p⟩ := jy
    exact p.trans (c.fiber (a y hy) (ec.trans (e y hy).symm))
  exact (f.fiber (a _ f.mem) (e _ f.mem).symm).trans
    ((connected s.conn A n f.mem h.mem).trans
      ((a _ h.mem).fiber h (e _ h.mem)))

end Fine
end Junction
end

/-!
# Along a flight

* Parallel frames in both unit conventions, and carrying a physical
  frame as a cylinder frame.
* Endpoint bookmarks.
* Epoch shifts.
-/

open Mat Filter Topology
open scoped Accelerate FastAdditive Cache SpaceMemo

/-! ## Pointing -/

variable {F : Mat 4}

namespace Aimed

variable {g : Mat 4} {p : X 3}

theorem byTilt (h : Aimed g p F) (a : X 2) : Aimed g p (F.mm (tilt a)) :=
  ⟨h.toEquipped.byTilt a, h.temporal, (nose_tilt ..).trans h.nose⟩

theorem bySpin (h : Aimed g p F) {R : Mat 2} (hr : R.IsRot) :
    Aimed g p (F.mm (spin R)) :=
  ⟨h.toEquipped.bySpin hr, h.temporal, by rw [Transmit.nose, spin_col]; exact h.nose⟩

end Aimed

variable {G : Met} {s t : ℝ} {z : Pose}

theorem Pointing.velocity (h : Pointing G s z F) :
    F.tp 0 = Ray.velocity G 0 s z := h.first

theorem Pointing.transport (h : Pointing G s z F) (w : Ray.Flows G 0 s t z) :
    Pointing G t (Ray.flow G 0 s t z) ((Ray.transport G 0 s t z).mm F) := by
  apply Aimed.of_vel w.good.metric.temporal _ _ w.good.snd_ne
  · rw [col_mm, h.velocity]
    exact w.transport_velocity_null
  · rw [NullFrame, pull_mm, w.transport_iso]
    exact h.nullFrame
  · rw [det_mm]
    exact mul_pos w.transport_det_pos h.det

/-! ## Column weights and carrying -/

theorem weight_one : weight 1 = one 4 := by entries (defs := [weight])

theorem weight_mul (r s : ℝ) : weight (r*s) = (weight r).mm (weight s) := by
  entries (defs := [weight])

theorem weight_inv {r : ℝ} (h : r ≠ 0) : (weight r).inv = weight r⁻¹ :=
  inv_eq_right_inv (by rw [← weight_mul, mul_inv_cancel₀ h, weight_one])

theorem weight_exp (s t : ℝ) :
    (weight (Real.exp s)).mm (weight (Real.exp t)) = weight (Real.exp (s+t)) := by
  rw [Real.exp_add, weight_mul]

theorem weight_det (r : ℝ) : (weight r).det = r^4 := by entries (defs := [weight])

theorem weight_col (F : Mat 4) (r : ℝ) :
    (F.mm (weight r)).tp 0 = (r^2) • F.tp 0 := by entries (defs := [weight])

theorem zoom_weight (b : X 2) (r : ℝ) :
    (coneZoom b).mm (weight r) = (weight r).mm (coneZoom b) := by
  entries (defs := [coneZoom, boost, spin, weight])

theorem Aimed.byWeight {g : Mat 4} {p : X 3} (h : Aimed g p F)
    {r : ℝ} (hr : 0 < r) :
    Aimed ((r^2)⁻¹ • g) p (F.mm (weight r)) where
  nullFrame := by
    rw [NullFrame, smul_pull, pull_mm, h.nullFrame]
    entries (defs := [weight, nullMink]) [hr.ne']
  det := by rw [det_mm, weight_det]; exact mul_pos h.det (pow_pos hr _)
  future := show 0 < (F.mm (weight r)).tp 0 0 by
    rw [weight_col]
    exact mul_pos (pow_pos hr _) h.future
  temporal := h.temporal.smul (inv_pos.mpr (pow_pos hr _))
  nose := by
    rw [Transmit.nose, weight_col, mom, smul_mv, mv_smul,
      inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
    exact h.nose

theorem metric_event (G : Met) (τ t : ℝ) (z : Pose) :
    physical G τ (Ray.event t z) =
      ((Real.exp (t-τ))^2)⁻¹ • G (Ray.event t z) := by
  unfold physical Ray.event
  rw [X.cons_zero, two_mul, Real.exp_add, ← sq, ← neg_sub t τ, Real.exp_neg, inv_pow]

theorem Pointing.weigh (h : Pointing G s z F) (τ : ℝ) :
    Pointing (physical G τ) s z (F.mm (weight (Real.exp (s-τ)))) := by
  rw [Pointing, metric_event]
  exact h.byWeight (Real.exp_pos _)

theorem Pointing.unweigh {τ : ℝ} (h : Pointing (physical G τ) s z F) :
    Pointing G s z (F.mm (weight (Real.exp (τ-s)))) := by
  have e := h.byWeight (Real.exp_pos (τ-s))
  rw [metric_event, ← neg_sub (τ) s, Real.exp_neg, inv_pow, _root_.inv_inv,
    inv_smul_smul₀ (pow_ne_zero _ (Real.exp_ne_zero _))] at e
  exact e

theorem carry_phys (G : Met) (τ s t : ℝ) (z : Pose) (F : Mat 4) :
    (carry G s t z F).mm (weight (Real.exp (t-τ))) =
      (Ray.transport (physical G τ) 0 s t z).mm (F.mm (weight (Real.exp (s-τ)))) := by
  rw [carry, mm_assoc, weight_exp, sub_add_sub_cancel, scale_transport G 0 τ, mm_assoc]

theorem carry_self (G : Met) (s : ℝ) (z : Pose) (F : Mat 4) :
    carry G s s z F = F := by
  rw [carry, Ray.transport_self, sub_self, Real.exp_zero, weight_one, one_mm, mm_one]

theorem carry_zoom (G : Met) (s t : ℝ) (z : Pose) (F : Mat 4) (b : X 2) :
    carry G s t z (F.mm (coneZoom b)) = (carry G s t z F).mm (coneZoom b) := by
  simp only [carry, mm_assoc, zoom_weight]

theorem Pointing.carry (h : Pointing G s z F) (hg : Flowing G) (t : ℝ) :
    Pointing G t (Ray.flow G 0 s t z) (carry G s t z F) := by
  have p := ((h.weigh s).transport ((hg.phys s).flows s t h.ne)).unweigh
  rw [sub_self, Real.exp_zero, weight_one, mm_one,
    physical_flow, scale_transport G s 0] at p
  exact p

namespace Flowing

variable (hg : Flowing G) (hz : z.2 ≠ 0)
include hg hz

theorem carry_trans (s t u : ℝ) (F : Mat 4) :
    carry G t u (Ray.flow G 0 s t z) (carry G s t z F) = carry G s u z F := by
  have e := ((hg.phys 0).flows s t hz).transport_change ((hg.phys 0).flows s u hz)
  rw [physical_flow] at e
  rw [carry, carry, ← mm_assoc, ← mm_assoc, e, mm_assoc, weight_exp, sub_add_sub_cancel]
  rfl

theorem carry_back (s t : ℝ) (F : Mat 4) :
    carry G t s (Ray.flow G 0 s t z) (carry G s t z F) = F := by
  rw [hg.carry_trans hz, carry_self]

theorem carry_dil (s t : ℝ) (F : Mat 4) {a : ℝ} (ha : 0 < a) :
    carry G s t (Ray.dil a z) F = carry G s t z F := by
  rw [carry, ((hg.phys 0).flows s t hz).transport_dil ha]; rfl

end Flowing

/-- Screen transport in cylinder and physical metrics agrees.
The frames differ only by a tilt (once converted back to cylinder
units, as in `carry`). -/
theorem Pointing.tilted (h : Pointing G s z F) (hg : Flowing G) (t : ℝ) :
    Tilted ((Ray.transport G 0 s t z).mm F) (Transmit.carry G s t z F) := by
  have w := hg.flows s t h.ne
  have f := h.transport w
  have c := h.carry hg t
  apply tilted_of_cols f.nullFrame c.nullFrame (f.first.trans c.first.symm)
  intro i hi
  have orth : Ray.momentum G 0 s z ⬝ᵥ F.tp i = 0 := by
    have e : Ray.momentum G 0 s z = (G (Ray.event s z)).mv (F.tp 0) := by
      rw [h.first, Ray.mv_vel h.temporal]; rfl
    rw [e, dotProduct_comm, ← bil_eq_dot]
    exact (h.nullFrame.bil_col i 0).trans (by rcases hi with rfl | rfl <;> rfl)
  let a := fun x : X 4 => Real.exp (2 * (s - x 0))
  have r (u : ℝ) (x : Pose) : Real.sqrt (a (Ray.event u x)) = Real.exp (s-u) := by
    unfold a Ray.event
    rw [X.cons_zero, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  obtain ⟨b, e⟩ := w.transport_conf (a := a)
    (fun _ _ => ⟨physical_factor_cat _ _ _, Real.exp_pos _⟩) orth
  rw [r, r, sub_self, Real.exp_zero, one_smul] at e
  refine ⟨b, ?_⟩
  have col (H : Mat 4) (r : ℝ) : (H.mm (weight r)).tp i = r • H.tp i := by
    rcases hi with rfl | rfl <;> entries (defs := [weight])
  rw [f.velocity, Transmit.carry, col, scale_transport G 0 s, col_mm, col_mm]
  exact e

/-! ## Label/Jacobi coordinates -/

theorem Aimed.row {g : Mat 4} {p : X 3} (h : Aimed g p F) :
    Ray.jbase F 2 = p := by
  rw [← h.nose, Ray.jbase, h.nullFrame.inv_eq]
  entries (defs := [nullMink, Transmit.nose, mom, Mat.slice]) [h.temporal.lorentz.symm]

theorem align_apply (A : Mat 3) (w : Pose) :
    align A w = (A.inv.mv w.1, A.tp.mv w.2) := rfl

theorem align_mm (A B : Mat 3) (w : Pose) : align (A.mm B) w = align B (align A w) := by
  simp only [align_apply, inv_mm, tp_mm, mm_mv]

theorem align_one (w : Pose) : align (one 3) w = w := by
  simp only [align_apply, Mat.inv_one, tp_one, one_mv]

theorem align_inv {A : Mat 3} (h : A.det ≠ 0) (w : Pose) :
    align A.inv (align A w) = w := by
  rw [← align_mm, mm_inv h, align_one]

theorem liftIn_mm {A : Mat 3} (h : A.det ≠ 0) (B D : Mat 3) (w : Pose) :
    liftIn (A.mm B) D w = align A.inv (liftIn B D w) := by
  simp only [liftIn_apply, align_apply, mm_mv, inv_mm, tp_mm, Mat.inv_inv h]

theorem liftOut_mm (A B D : Mat 3) (w : Pose) :
    liftOut (A.mm B) D w = liftOut B D (align A w) := by
  simp only [liftOut_apply, align_apply, mm_mv, inv_mm, tp_mm]

theorem toJac_mm {A : Mat 3} {F H : Mat 4} (h : A.det ≠ 0)
    (e : Ray.jbase H = A.mm (Ray.jbase F)) (G : Met) (t : ℝ) (z w : Pose) :
    toJac G t z H w = align A.inv (toJac G t z F w) := by
  rw [toJac, e, liftIn_mm h]; rfl

theorem fromJac_mm {A : Mat 3} {F H : Mat 4}
    (e : Ray.jbase H = A.mm (Ray.jbase F)) (G : Met) (t : ℝ) (z w : Pose) :
    fromJac G t z H w = fromJac G t z F (align A w) := by
  rw [fromJac, e, liftOut_mm]; rfl

/-- Screen base change from a physical moving frame to a bend frame. -/
def lensBase (r : ℝ) (a : X 2) : Mat 3 := ![![r, 0, -(a 0)], ![0, r, -(a 1)], ![0, 0, 1]]

theorem lensBase_det (r : ℝ) (a : X 2) : (lensBase r a).det = r^2 := by
  entries (defs := [lensBase])

theorem jbase_pole (F : Mat 4) {r : ℝ} (hr : r ≠ 0) (a : X 2) :
    Ray.jbase (F.mm (tilt a)) =
      (lensBase r a).mm (Ray.jbase (F.mm (weight r))) := by
  rw [Ray.jbase, Ray.jbase, inv_mm, inv_mm, tilt_inv, weight_inv hr]
  entries (defs := [Mat.slice, tilt, lensBase, weight]) [hr]

theorem jbase_spin (F : Mat 4) {R : Mat 2} (hr : R.IsRot) :
    Ray.jbase (F.mm (spin R)) = (onScreen R.tp).mm (Ray.jbase F) := by
  have h : (spin R).inv = spin R.tp := inv_eq_right_inv (by rw [← spin_mm, hr.1, spin_one])
  rw [Ray.jbase, Ray.jbase, inv_mm, h]
  entries (defs := [Mat.slice, spin, onScreen])

/-! ## Endpoints -/

theorem project_exact {g F : Mat 4} (h : NullFrame g F) :
    project (g, F.tp 0, F) = F ∧ RetractNear project (g, F.tp 0, F) := by
  exact Classical.epsilon_spec NullFrame.exists_project g F h

namespace Endpt

variable {e : Endpt}

theorem Good.aimed (h : e.Good G) (t : Temporal (G e.event)) :
    Pointing G e.time e.z (e.frame G) := by
  have v : Lightlike (G e.event) dtCov (e.raw G).2.1 :=
    (Ray.lightlike_vel t h.ne).smul (inv_pos.mpr (Real.exp_pos _))
  obtain ⟨nf, left⟩ := h.near.self_of_nhds.2 t.lorentz.symm v.1
  refine Aimed.of_vel t (frame_mm nf (coneZoom_lor _)) h.det h.ne ?_
  rw [frame, coneZoom_col, left]
  exact smul_inv_smul₀ (Real.exp_ne_zero _) _

theorem Good.pointing (h : e.Good G) (g : Flowing G) :
    Pointing G e.time e.z (e.frame G) :=
  h.aimed (g.temporal _)

theorem Good.valid (h : e.Good G) (g : Flowing G) : Valid (e.frame G) :=
  (h.pointing g).valid

theorem Good.enter_exit (h : e.Good G) (g : Flowing G) (w : Pose) :
    e.enter G (e.exit G w) = w :=
  (h.valid g).from_to G e.time e.z w

theorem Good.exit_enter (h : e.Good G) (g : Flowing G) (w : Pose) :
    e.exit G (e.enter G w) = w :=
  (h.valid g).to_from G e.time e.z w

namespace Raw

theorem equipped (h : e.Raw G) : Equipped (G e.event) e.sketch :=
  ⟨h.nullFrame, h.det, h.future⟩

theorem pointing (h : e.Raw G) (g : Flowing G) :
    Pointing G e.time e.z e.sketch :=
  ⟨h.equipped, g.temporal _, h.lower.symm⟩

theorem valid (h : e.Raw G) : Valid e.sketch :=
  h.equipped.valid

theorem project_sketch (h : e.Raw G) (g : Flowing G) :
    project (e.raw G) = e.sketch ∧ RetractNear project (e.raw G) := by
  have v : e.sketch.tp 0 = e.k G := (h.pointing g).velocity
  rw [raw, ← v, h.fresh, Pi.zero_apply, Real.exp_zero, _root_.inv_one, one_smul]
  exact project_exact h.nullFrame

theorem frame (h : e.Raw G) (g : Flowing G) :
    e.frame G = e.sketch := by
  rw [Endpt.frame, (h.project_sketch g).1, h.fresh, coneZoom_zero, mm_one]

theorem good (h : e.Raw G) (g : Flowing G) : e.Good G :=
  ⟨(h.pointing g).ne, (h.project_sketch g).2, by rw [h.frame g]; exact h.det⟩

theorem spun (h : e.Raw G) {R : Mat 2} (hr : R.IsRot) : (e.spun R).Raw G := by
  have f := h.equipped.bySpin hr
  refine ⟨h.fresh, f.nullFrame, f.future, f.det, ?_⟩
  change e.z.2 = X.tail ((G e.event).mv ((e.sketch.mm (spin R)).tp 0))
  rw [spin_col]
  exact h.lower

end Raw

theorem addSeed_z (e : Endpt) (r : X 2) :
    (e.addSeed r).z = Ray.dil (Real.exp (r 0)) e.z := rfl

theorem addSeed_raw (e : Endpt) (r : X 2) (G : Met) :
    (e.addSeed r).raw G = e.raw G := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (Real.exp (e.seed 0 + r 0))⁻¹ • Ray.vel (G e.event) 0 (Real.exp (r 0) • e.z.2) =
    (Real.exp (e.seed 0))⁻¹ • Ray.vel (G e.event) 0 e.z.2
  rw [vel_smul _ (Real.exp_pos _).le, smul_smul, Real.exp_add, mul_inv,
    mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

theorem addSeed_frame (e : Endpt) (r : X 2) (G : Met) :
    (e.addSeed r).frame G = (e.frame G).mm (coneZoom r) := by
  have add : (e.addSeed r).seed = e.seed + r := rfl
  rw [frame, addSeed_raw, add, coneZoom_add, frame, mm_assoc]

/-- Mark an endpoint from its frame. -/
def mint (G : Met) (x : X 4) (F : Mat 4) : Endpt :=
  ((x 0, F, 0), X.tail x, nose (G x) F)

@[simp] theorem mint_event (G : Met) (x : X 4) (F : Mat 4) :
    (mint G x F).event = x := X.cons_tail x

@[simp] theorem mint_time (G : Met) (x : X 4) (F : Mat 4) :
    (mint G x F).time = x 0 := rfl

@[simp] theorem mint_sketch (G : Met) (x : X 4) (F : Mat 4) :
    (mint G x F).sketch = F := rfl

theorem mint_raw {x : X 4} (h : Equipped (G x) F) : (mint G x F).Raw G where
  fresh := rfl
  nullFrame := by rw [mint_event]; exact h.nullFrame
  future := h.future
  det := h.det
  lower := by rw [mint_event]; rfl

theorem Raw.mint (h : e.Raw G) : mint G e.event e.sketch = e :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl h.fresh.symm))
    (Prod.ext rfl h.lower.symm)

theorem mint_pose (h : Pointing G s z F) : (mint G (Ray.event s z) F).z = z :=
  Prod.ext rfl h.nose

end Endpt

variable {D : District} {span : ℝ}

theorem Ground.flowing (g : Ground G D span) : Flowing G :=
  g.regular.elim fun _ => Flowing.of_regular

theorem cone_fiber {q : X 4 → Set (X 3)} (h : D.Cones q)
    {x : X 4} (hx : x ∈ D.region) : IsOpen (q x) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have c : ContinuousAt (fun y => (x, y)) p := continuousAt_const.prodMk_nhds continuousAt_id
  exact (c.eventually (h.isOpen.mem_nhds ⟨hx, hp⟩)).mono fun _ h => h.2

/-- The bend system at a district event. -/
def Ground.junction (g : Ground G D span) {x : X 4} (hx : x ∈ D.region) :
    Junction where
  g := G x
  temporal := g.flowing.temporal _
  front := D.corridor x
  back := D.rulings x
  openFront := cone_fiber g.district.corridor hx
  openBack := cone_fiber g.district.rulings hx
  conn := g.district.connected x hx
  populated := g.district.corridor.nonempty x hx
  poles := g.district.rulings.nonempty x hx
  ne := g.district.corridor.ne x hx
  scale hr hq := g.district.rulings.smul hx hq hr

theorem Endpt.Ripe.fine {e : Endpt} (h : e.Ripe G D) (g : Ground G D span) :
    (g.junction h.admitted.1).Fine e.sketch :=
  ⟨h.equipped, by
    change nose (G e.event) e.sketch ∈ D.corridor e.event
    rw [event, (h.pointing g.flowing).nose]; exact h.admitted.2⟩

/-! ## Epoch shifts -/

section

variable {d : ℝ}
variable (p : Function.Periodic G (X.cons d 0))
include p

namespace Endpt

variable {e : Endpt}

omit p in
theorem shift_event (e : Endpt) (d : ℝ) :
    (e.shift d).event = e.event + X.cons d 0 :=
  event_add ..

theorem shift_raw : (e.shift d).raw G = e.raw G := by
  simp only [raw, k, Ray.velocity, event, shift_time, shift_z, shift_seed, event_add, p _]
  rfl

theorem shift_frame : (e.shift d).frame G = e.frame G := by
  rw [frame, shift_raw p, shift_seed, frame]

theorem shift_label : (e.shift d).label G = e.label G := by
  rw [label, shift_frame p, shift_time, shift_z, gamma_add p]; rfl

theorem Raw.shift (h : e.Raw G) : (e.shift d).Raw G where
  fresh := h.fresh
  nullFrame := by rw [shift_event, p _]; exact h.nullFrame
  future := h.future
  det := h.det
  lower := by rw [shift_event, p _]; exact h.lower

end Endpt
end

/-! ## Local smooth convergence -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}

namespace Reg

variable {e : 𝕊 (E → Endpt)}

@[est] theorem cut (h : Reg k e x) : Reg k (fun y => (e y).cut) x := h.fst

@[est] theorem time (h : Reg k e x) : Reg k (fun y => (e y).time) x := h.cut.fst

@[est] theorem seed (h : Reg k e x) : Reg k (fun y => (e y).seed) x := h.cut.snd.snd

@[est] theorem sketch (h : Reg k e x) : Reg k (fun y => (e y).sketch) x := h.cut.snd.fst

@[est] theorem endZ (h : Reg k e x) : Reg k (fun y => (e y).z) x := h.snd

@[est] theorem addSeed (h : Reg k e x) {r : 𝕊 (E → X 2)} (hr : Reg k r x) :
    Reg k (fun y => (e y).addSeed (r y)) x :=
  (h.time.pair (h.sketch.pair (h.seed.add hr))).pair
    (h.endZ.fst.pair ((hr.apply 0).exp.smul h.endZ.snd))

@[est] theorem weight {r : 𝕊 (E → ℝ)} (hr : Reg k r x) :
    Reg k (fun y => weight (r y)) x := by
  simp only [Transmit.weight, sq]
  est

@[est] theorem align {A : 𝕊 (E → Mat 3)} (h : Reg k A x) (hd : (tip A x).det ≠ 0) :
    Reg k (fun y => align (A y)) x :=
  of_eval fun w => ((h.invMat hd).mv (.fix w.1)).pair (h.tp.mv (.fix w.2))

end Reg

namespace Ambient

variable {G : 𝕊 Met} (a : Ambient G)
include a

theorem carry {s t : 𝕊 (E → ℝ)} {z : 𝕊 (E → Pose)} {F : 𝕊 (E → Mat 4)}
    (hs : Reg k s x) (ht : Reg k t x) (hz : Reg k z x) (f : Reg k F x)
    (hn : (tip z x).2 ≠ 0) (hk : k ≤ 2 := by decide) :
    Reg k (fun y => carry G (s y) (t y) (z y) (F y)) x :=
  (((a.phys 0).transport hs ht hz hn hk).mm f).mm (hs.sub ht).exp.weight

variable {e : 𝕊 (E → Endpt)} (h : Reg k e x)
include h

theorem raw (hn : (tip e x).z.2 ≠ 0) (hk : k ≤ 3 := by decide) :
    Reg k (fun y => (e y).raw G) x := by
  have g := a.eval (h.time.event h.endZ) hk
  exact g.pair ((((h.seed.apply 0).exp.inv (Real.exp_ne_zero _)).smul
    (g.vel h.endZ.snd (a.tip_temporal _) hn)).pair h.sketch)

theorem frame (hg : (tip e x).Good (tip G)) (hk : k ≤ 3 := by decide) :
    Reg k (fun y => (e y).frame G) x :=
  ((a.raw h hg.ne hk).smooth (hg.near.self_of_nhds.1.lower le_top)).mm h.seed.coneZoom

theorem enter (hg : (tip e x).Good (tip G)) (hk : k ≤ 2 := by decide) :
    Reg k (fun y => (e y).enter G) x :=
  a.fromJac h.time h.endZ (a.frame h hg (hk.trans (by decide))) hg.ne (hg.valid a.limit) hk

theorem exit (hg : (tip e x).Good (tip G)) (hk : k ≤ 2 := by decide) :
    Reg k (fun y => (e y).exit G) x :=
  a.toJac h.time h.endZ (a.frame h hg (hk.trans (by decide))) hg.ne (hg.valid a.limit) hk

omit h in
theorem good_end {p : 𝕊 Endpt} (hp : Close p) (hg : (tip p).Good (tip G)) :
    Ev ((row p).Good (row G)) := by
  have i : Reg 1 (fun y => y) (tip p) := .id
  have n := (i.endZ.snd.close hp).cv.ev (eventually_ne_nhds hg.ne)
  have q : ∀ᶠ x in 𝓝 ((tip p).raw (tip G)), RetractNear project x :=
    eventually_eventually_nhds.mpr hg.near
  have pr := ((a.raw i hg.ne).close hp).cv.ev q
  have d := ((a.frame i hg).close hp).cv.ev
    (Mat.continuous_det.continuousAt.eventually (lt_mem_nhds hg.det))
  exact (n.and (pr.and d)).mono fun h => ⟨h.1, h.2.1, h.2.2⟩

end Ambient

theorem Ground.ambient (g : Ground G D span) : Ambient G where
  ev := Ev.all g.flowing
  limit := g.flowing
  reg x := Reg.fixed (g.smooth x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
