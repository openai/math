module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.MeasAPI
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Scale
import OAI.NumberTheory.Langlands.CAT0Ray
import Mathlib.Tactic.LinearCombination

/-!
# Radial shade

A scalar J-based shade trapped sharply by solar angular squared distances.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  (R : Scope L W) (x y : Score2 L)

def sunspot (t : ℝ) := R.sun (dilate t x)

/-- Angular squared distance. -/
def beam (t : ℝ) := (dist (sunspot R x t) (sunspot R y t)/ t)^2

/-- J-based distance squared (times depth). -/
def shade (u : ℝ) := u*(dist x 0 ^ 2 + dist y 0 ^ 2) - 2 * R.J x (sunspot R y u)

theorem beam_nn (u : ℝ) : 0 ≤ beam R x y u := sq_nonneg _

theorem beam_sq {u : ℝ} (hu : 0 < u) :
    dist (sunspot R x u) (sunspot R y u) ^ 2 = u^2 * beam R x y u := by
  unfold beam
  field_simp

end OAI.NumberTheory.Langlands.BlochKato.Pump

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunFacts

open Pump

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  {R : Scope L W} (h : R.SunFacts) (x y : Score2 L) {t u : ℝ}

include h

theorem sunspot_norm (ht : 0 ≤ t) : dist (sunspot R x t) 0 = t * dist x 0 :=
  (h.sun_norm _).trans (dist_dilate_zero x ht)

theorem sunspot_interp (hu : 0 ≤ u) (h' : u ≤ t) :
    interp 0 (sunspot R x t) (u/t) = sunspot R x u := by
  simp only [sunspot, ← h.dir_ray]
  exact Tits.interp_ray_div _ _ hu h'

theorem beam_mono (hu : 0 < u) (h' : u ≤ t) : beam R x y u ≤ beam R x y t := by
  have ht := lt_of_lt_of_le hu h'
  unfold beam
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hu, div_mul_eq_mul_div, mul_comm _ u, ← div_mul_eq_mul_div,
    ← h.sunspot_interp x hu.le h', ← h.sunspot_interp y hu.le h']
  apply (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one ht).mpr h')).trans
  simp

theorem J_sunspot_ge (hu : 0 ≤ u) : u * pairing x y ≤ R.J x (sunspot R y u) := by
  rw [← pairing_dilate_right x y hu]
  exact h.J_sun ..

theorem shade_le (hu : 0 ≤ u) : shade R x y u ≤ u * dist x y ^ 2 := by
  have e := h.J_sunspot_ge x y hu
  unfold pairing at e
  unfold shade
  linear_combination 2 * e

theorem beam_le_shade (hu : 0 ≤ u) : u * beam R x y u ≤ shade R x y u := by
  rcases hu.eq_or_lt with rfl | hp
  · simp [shade, sunspot, zero_dilate, h.sun_zero, h.J_zero_right]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq, ← beam_sq _ _ _ hp]
  have e := h.J_pairing (dilate u x) (sunspot R y u)
  rw [h.J_dilate _ _ hu] at e
  change _ ≤ pairing (sunspot R x u) _ at e
  rw [pairing, h.sunspot_norm x hu, h.sunspot_norm y hu] at e
  unfold shade
  linear_combination 2 * e

theorem shade_nn (hu : 0 ≤ u) : 0 ≤ shade R x y u :=
  (mul_nonneg hu (beam_nn ..)).trans (h.beam_le_shade x y hu)

theorem beam_le (hu : 0 < u) : beam R x y u ≤ dist x y ^ 2 :=
  le_of_mul_le_mul_left ((h.beam_le_shade x y hu.le).trans (h.shade_le x y hu.le)) hu

/-- Sharp trap, no radial norms on rhs. -/
theorem shade_trap (ht : 0 < t) (hu : 0 ≤ u) (h' : u ≤ t) :
    (t-u)*shade R x y u ≤ t*u*beam R x y t := by
  have cat : dist (sunspot R x t) (sunspot R y u)^2 ≤
      (t-u)*(t*dist x 0^2-u*dist y 0^2) + t*u*beam R x y t := by
    rw [dist_comm, ← h.sunspot_interp y hu h']
    apply (dist_interp_sq_le _ _ _ (by positivity) ((div_le_one ht).mpr h')).trans
    rw [dist_comm 0 (sunspot R x t), dist_comm 0 (sunspot R y t), dist_comm (sunspot R y t) (sunspot R x t),
      h.sunspot_norm x ht.le, h.sunspot_norm y ht.le, beam_sq _ _ _ ht]
    apply le_of_eq
    field_simp
    ring
  have lip : t * dist x 0 ^ 2 - R.J x (sunspot R y u) ≤
      dist x 0 * dist (sunspot R x t) (sunspot R y u) := by
    rw [← pairing_self]
    exact (sub_le_sub (h.J_sunspot_ge x x ht.le) le_rfl).trans
      (le_trans (le_abs_self _) (h.abs_J_right ..))
  have hh := sub_nonneg.mpr h'
  unfold shade
  linear_combination 2 * (t-u) * lip + cat +
    sq_nonneg ((t-u)*dist x 0 - dist (sunspot R x t) (sunspot R y u))

theorem shade_half (ht : 0 < t) : shade R x y (t/2) ≤ t * beam R x y t := by
  apply le_of_mul_le_mul_left _ ht
  linear_combination 2 * h.shade_trap x y ht (u:=t/2) (by positivity) (by linarith)

end OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunFacts

/-!
## Haze in calibrated phases

Shade and its deficiency in deck units, and the lens trap.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

variable {W : Type} [Lattice W] (R : Scope F.Generic W) (X Y : Score2 F.Generic)

def flash (t : ℝ) : ℝ := beam R X Y (D.u⁻¹*t)

def tintSq (t : ℝ) : ℝ := D.u * shade R X Y (D.u⁻¹*t)

def haze (t : ℝ) : ℝ := t * dist X Y ^ 2 - D.tintSq R X Y t

theorem flash_nn (t) : 0 ≤ D.flash R X Y t := beam_nn ..

theorem tintSq_eq (t) : D.tintSq R X Y t = t*(dist X 0^2 + dist Y 0^2) -
    2*D.u * R.J X (sunspot R Y (D.u⁻¹*t)) := by
  unfold tintSq shade
  rw [mul_sub, ← mul_assoc, mul_inv_cancel_left₀ D.pos.ne']
  ring

variable {R} (h : R.Valid) [Scope.SunAPI]
include h
variable {t v : ℝ}

theorem flash_le (ht : 0 < t) : D.flash R X Y t ≤ dist X Y ^ 2 :=
  h.sf.beam_le X Y (mul_pos D.upos ht)

theorem flash_mono (ht : 0 < t) (e : t ≤ v) : D.flash R X Y t ≤ D.flash R X Y v :=
  h.sf.beam_mono X Y (mul_pos D.upos ht) (mul_le_mul_of_nonneg_left e D.upos.le)

theorem haze_nn (ht : 0 ≤ t) : 0 ≤ D.haze R X Y t := by
  apply sub_nonneg.mpr
  unfold tintSq
  apply (mul_le_mul_of_nonneg_left (h.sf.shade_le X Y (mul_nonneg D.upos.le ht)) D.pos.le).trans
  rw [← mul_assoc, mul_inv_cancel_left₀ D.pos.ne']

theorem tintSq_nn (ht : 0 ≤ t) : 0 ≤ D.tintSq R X Y t :=
  mul_nonneg D.pos.le (h.sf.shade_nn X Y (mul_nonneg D.upos.le ht))

theorem le_tintSq (ht : 0 < t) (e : t ≤ v) : v * D.flash R X Y t ≤ D.tintSq R X Y v := by
  have hv := ht.trans_le e
  apply (mul_le_mul_of_nonneg_left (D.flash_mono X Y h ht e) hv.le).trans
  have b := mul_le_mul_of_nonneg_left
    (h.sf.beam_le_shade X Y (mul_nonneg D.upos.le hv.le)) D.pos.le
  rw [← mul_assoc, mul_inv_cancel_left₀ D.pos.ne'] at b
  exact b

theorem tintSq_half (ht : 0 < t) : D.tintSq R X Y (t/2) ≤ t * D.flash R X Y t := by
  have b := mul_le_mul_of_nonneg_left (h.sf.shade_half X Y (mul_pos D.upos ht)) D.pos.le
  rw [← mul_assoc, mul_inv_cancel_left₀ D.pos.ne', mul_div_assoc] at b
  exact b

variable {X Y}

/-- Loss at depth t, from the sharper short-depth haze estimate. -/
theorem melt {s : Scale} (hdist : s.Cap 3 (dist X Y))
    (ht : 0 < t) (hv : 0 ≤ v) (e : v ≤ s (-30)*t) :
    v * (dist X Y^2 - D.flash R X Y t - s (-20)) ≤ D.haze R X Y v := by
  have vt : v ≤ t := e.trans (mul_le_of_le_one_left ht.le (s.zero ▸ s.mono))
  have tr : (t-v)*D.tintSq R X Y v ≤ t*v*D.flash R X Y t := by
    have b := mul_le_mul_of_nonneg_left
      (h.sf.shade_trap X Y (mul_pos D.upos ht) (mul_nonneg D.upos.le hv)
        (mul_le_mul_of_nonneg_left vt D.upos.le)) (sq_nonneg D.u)
    rw [← mul_sub] at b
    have ar (a b : ℝ) : D.u^2 * (D.u⁻¹ * a * b) = a * (D.u * b) := by
      have := D.pos
      field_simp
    rw [ar, mul_assoc _ _ (beam ..), ar, ← mul_assoc D.u, mul_inv_cancel_left₀ D.pos.ne',
      ← mul_assoc t] at b
    exact b
  have cost := ((s.cap (-30)).mul hdist.sq).atMost (-20)
  have hn := D.haze_nn X Y h hv
  apply le_of_mul_le_mul_left _ ht
  unfold haze at hn ⊢
  linear_combination tr + v * hn + v * dist X Y^2 * e + v*t * cost

omit h

open _root_.MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {S : Ω → Scope F.Generic W} {μ : Measure Ω}
  [Scope.MeasAPI] (recS : Scope.Recorded S μ) (X Y)

include recS

omit [Scope.SunAPI] in
theorem meas_flash (t) : AEMeasurable (fun z => D.flash (S z) X Y t) μ :=
  ((recS.obs.dist_sun ..).div_const _).pow_const _

omit [Scope.SunAPI] in
theorem meas_tintSq (t) : AEMeasurable (fun z => D.tintSq (S z) X Y t) μ := by
  simp only [tintSq_eq]; exact aemeasurable_const.sub (aemeasurable_const.mul (recS.obs.J_sun ..))

theorem int_flash (ht : 0 < t) {w : Ω → ℝ} (hw : Integrable w μ) :
    Integrable (fun z => w z * D.flash (S z) X Y t) μ :=
  hw.mul_bdd (D.meas_flash X Y recS t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (D.flash_nn ..)]
      exact D.flash_le X Y (recS.valid z) ht)

theorem int_tintSq (ht : 0 ≤ t) {w : Ω → ℝ} (hw : Integrable w μ) :
    Integrable (fun z => w z * D.tintSq (S z) X Y t) μ :=
  hw.mul_bdd (D.meas_tintSq X Y recS t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (D.tintSq_nn _ _ (recS.valid z) ht)]
      exact sub_nonneg.mp (D.haze_nn X Y (recS.valid z) ht))

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
