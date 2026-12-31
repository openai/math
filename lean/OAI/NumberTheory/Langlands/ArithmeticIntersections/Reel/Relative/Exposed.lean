module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Track
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Probability.Langlands.Call

/-!
# Crop criterion for relative comparison

* Static fit: cap, strict mass bounds, agreement to the
  required width. Uses only width H.
* Exposure: deformations with continuous return of the width-H
  crop, local constancy on terminal branches, and the bill
  estimates there and at the center.

Together give a Track, at that same rate and cost (in original
total length units).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open Geometry.Langlands Probability.Langlands

open BLine Set Filter Topology _root_.MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}


def topPart (w : ℝ) (r x : S A) := x ⊔ shift r (-w)

lemma topPart_mass (w : ℝ) (r x : S A) :
    (displacement r (topPart w r x)).real (Ioi (-w)) =
    (displacement r x).real (Ioi (-w)) := by
  have d (y : S A) := (callSecants_callPayoff (integrable_displacement r y)).right (-w)
  have e (t : ℝ) (ht : -w ≤ t) :
      callPayoff (displacement r (topPart w r x)) t = callPayoff (displacement r x) t := by
    rw [callPayoff_displacement, callPayoff_displacement, gap_eq, gap_eq, topPart,
      sup_assoc, sup_of_le_right (shift_mono_right _ ht)]
  apply neg_injective
  rw [← (d _).derivWithin (uniqueDiffWithinAt_Ioi _),
    ← (d _).derivWithin (uniqueDiffWithinAt_Ioi _)]
  exact derivWithin_congr (fun _ h => e _ (le_of_lt h)) (e _ le_rfl)

lemma topPart_rdist {w t : ℝ} (h : w ≤ t) (r x y : S A) :
    rdist (topPart w r x) (topPart w r y) ≤ rdist (topPart t r x) (topPart t r y) := by
  have e (z : S A) : topPart w r z = topPart t r z ⊔ shift r (-w) := by
    rw [topPart, topPart, sup_assoc, sup_of_le_right (shift_mono_right _ (neg_le_neg h))]
  rw [e x, e y]
  simpa only [rdist_self, add_zero] using
    (le_add_of_nonneg_right (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf (topPart t r x) (shift r (-w)) (topPart t r y) (shift r (-w)))


/-- To compute to width w from a cap, one can truncate factors at
that same width, then truncate again. In particular the clipped
tensor recipe for one-sided lattice data. -/
lemma topPart_tensor {w : ℝ} (hw : 0 ≤ w) {a r : S A} {b t : S B}
    (ha : a ≤ r) (hb : b ≤ t) :
    topPart w (S.mul r t) (S.mul (topPart w r a) (topPart w t b)) =
      topPart w (S.mul r t) (S.mul a b) := by
  unfold topPart
  refine le_antisymm (sup_le ?_ le_sup_right)
    (sup_le_sup (S.mul_mono le_sup_left le_sup_left) le_rfl)
  rw [S.mul_sup_left, S.mul_sup_right, S.mul_shift, S.shift_mul]
  refine sup_le (sup_le le_sup_left ?_) ?_
  · exact (shift_mono_left _ (S.mul_mono ha le_rfl)).trans le_sup_right
  · exact (shift_mono_left _ (S.mul_mono le_rfl (sup_le hb
      ((shift_mono_right _ (neg_nonpos.mpr hw)).trans (shift_zero _).le)))).trans le_sup_right

/-- At final cap (origin + w) only the clip at origin matters. -/
lemma gap_topPart (w : ℝ) (a : S A) {G} (hg : 0 ≤ G) :
    gap (topPart w (shift 0 w) a) G = gap a G := by
  rw [gap_eq, gap_eq, topPart, shift_shift, add_neg_cancel, shift_zero, sup_assoc, sup_of_le_right hg]

lemma gap_cap {a c : S A} (h : a ≤ c) (G : S A) :
    gap a (c ⊓ G) = gap a G := by
  rw [gap, gap, ← inf_assoc, inf_of_le_left h]

lemma Pack.topPart_site {s : Stage K S} (P : Pack s A) (q) (w : ℝ) (r x : S A) :
    topPart w (P.atSite q r) (P.atSite q x) = P.atSite q (topPart w r x) := by
  simp only [Pack.atSite, topPart, S.mul_sup_left, S.shift_mul, S.act_sup, S.act_shift]


lemma Pack.displacement_site {s : Stage K S} (P : Pack s A) (q) (r x : S A) :
    displacement (P.atSite q r) (P.atSite q x) = displacement r x := by
  refine displacement_eq _ _ (integrable_displacement ..) (fun t => ?_)
  rw [callPayoff_displacement]
  unfold atSite
  rw [← S.act_shift, ← S.shift_mul, S.gap_act, S.gap_mul_left]

structure Fit (d p c w : ℝ) (r e a : S A) : Prop where
  tail : e ≤ r
  crop : a ≤ r
  mass_tail : d * (displacement r e).real (Ioi (-w)) ≤ p
  mass_crop : d * (displacement r a).real (Ioi (-w)) ≤ p
  error : d * rdist (topPart w r a) (topPart w r e) ≤ c * w

namespace Fit

variable {d p c w : ℝ} (hd : 0 < d) {r e a : S A}
include hd

lemma pose (x : Fit d p c w r e a) : Pose w 0 (p / d) r e :=
  Relative.pose (by rw [shift_zero]; exact x.tail)
    (by rw [zero_sub]; exact (le_div_iff₀' hd).mpr x.mass_tail)

lemma error' (x : Fit d p c w r e a) :
    rdist (topPart w r a) (topPart w r e) ≤ c / d * w := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hd).mpr x.error

lemma proxy (x : Fit d p c w r e a) (hw : 0 ≤ w) :
    Error w 0 (p / d) (c / d) r e (topPart w r a) := by
  refine Error.clipped (Relative.pose ?_ ?_) ?_ ?_
  · exact sup_le (x.crop.trans (shift_zero r).ge) (shift_mono_right _ (neg_nonpos.mpr hw))
  · rw [zero_sub, topPart_mass]
    exact (le_div_iff₀' hd).mpr x.mass_crop
  · rw [zero_sub]; exact le_sup_right
  · rw [zero_sub]; exact (gap_le_rdist ..).trans (x.error' hd)

end Fit


/-- Common affine-in-height model for the bills. `m` normalized.
Allowance for each piece `c` per unit height, total units. -/
structure Billing (s : Stage K S) (d b c : ℝ) (m : ℕ × K → ℝ) : Prop where
  pay : High atTop (fun n => -(d * m (n, s.x))) (-((b - c) * s.H none))
  bill (v) : High (s.readout v) (fun i => d * m i) ((b + c) * s.H (some v))

def LC (u : ℕ × K → S A) (n : ℕ) :=
  {z | ∀ᶠ w in 𝓝 z, u (n, w) = u (n, z)}

/-- Exposure of the width-H crop. -/
structure Exposure (s : Stage K S) (r a : s.Site → S A) (R u : ℕ × K → S A)
    (m : ℕ × K → ℝ) : Prop where
  lit (n) : (s.T n).Lit (fun z => u (n, z))
  charge (n) : (s.T n).Money (fun z => u (n, z)) (fun z => m (n, z))
  locally_const : s.Reaches (LC u)
  center : Close atTop (fun _ => topPart (s.H none) (r none) (a none))
    (fun n => u (n, s.x))
  vertices (v) : 0 < s.H (some v) → Close (s.readout v) u
    (fun _ => topPart (s.H (some v)) (r (some v)) (a (some v)))
  zero (v) : s.H (some v) = 0 → Close (s.readout v) u R

variable [IsAlgClosed K] {s : Stage K S} (g : s.Good) {d b c p : ℝ}

include g

lemma Exposure.role {r E a : s.Site → S A} {R u m}
    (x : Exposure s r a R u m) (hd : 0 < d) (bill : Billing s d b c m)
    (fit : ∀ q, Fit d p c (s.H q) (r q) (E q) (a q)) :
    Role s 0 (p / d) (c / d) r E R := by
  refine Role.cropped g (b := b / d) (m := m) (fun q => (fit q).pose hd)
    x.lit (fun n => ⟨fun _ h _ => h, x.charge n⟩) x.locally_const ?_ ?_ ?_ ?_
  · have t := bill.pay.const_mul (inv_nonneg.mpr hd.le)
    simp only [mul_neg, inv_mul_cancel_left₀ hd.ne'] at t
    exact t.le (le_of_eq (by ring))
  · intro v
    have t := (bill.bill v).const_mul (inv_nonneg.mpr hd.le)
    simp only [inv_mul_cancel_left₀ hd.ne'] at t
    exact t.le (le_of_eq (by ring))
  · have t := (fit none).error' hd
    rw [rdist_comm] at t
    refine (((High.const _).add x.center).le ?_).mono (fun _ => gap_triangle ..)
    rw [add_zero]
    exact (gap_mono_left le_sup_left _).trans ((gap_le_rdist ..).trans t)
  · intro v
    refine ⟨fun h => ⟨_, (fit _).proxy hd h.le, x.vertices v h⟩, fun h => ?_⟩
    simp only [Pi.zero_apply, shift_zero]
    exact x.zero v h


/-- A crop input, width H. References may have auxiliary factors
(`Pack`). Fit and billing in **total length units of the original**. -/
theorem Track.crop {E : s.Site → S A} {P : Pack s A} (valid : P.Valid)
    {a : s.Site → S P.out} {u m}
    (exp : Exposure s (P.extend 0) a P.ref u m)
    (bill : Billing s A.dim b c m)
    (fit : ∀ q, Fit A.dim p c (s.H q) (P.extend 0 q) (P.extend E q) (a q)) :
    Track s E 0 p c :=
  ⟨P, valid, exp.role g A.dim_pos bill fit⟩

theorem Track.crop_origin {E a : s.Site → S A} {u m}
    (exp : Exposure s 0 a 0 u m)
    (bill : Billing s A.dim b c m)
    (fit : ∀ q, Fit A.dim p c (s.H q) 0 (E q) (a q)) :
    Track s E 0 p c :=
  .unpadded (exp.role g A.dim_pos bill fit)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
