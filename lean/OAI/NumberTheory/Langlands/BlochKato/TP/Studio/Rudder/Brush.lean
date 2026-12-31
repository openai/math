module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Translate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Solid
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Fixed stencil strokes

A single fixed seam with a high all-color plateau. All translates/dilates
admit favorable one-ended bills with uniform constants, since we translate a
fixed bill along with it.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Rudder

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

structure Brush (e : Seam K) (s r : ℝ) : Prop where
  pos : 0 < s
  sash : e.Sash (-r) r 1
  full : ∀ z, |z.1.toAdd| ≤ s → e z = 1

lemma brush (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    {s r : ℝ} (hs : 0 < s) (hr : s < r) (h : r ≤ 0.17) :
    ∃ e : Seam K, Brush e s r := by
  let f : ContDiffBump (0 : ℝ) := ⟨s, r, hs, hr⟩
  obtain ⟨e, he, hf⟩ := Seam.place (coarse K) 1 (fun _ => f.nonneg) f.contDiff f.hasCompactSupport
  have eq (z) : e z = f z.1.toAdd := hf z trivial
  refine ⟨e, hs, ⟨he.nonneg, by linarith, zero_le_one, by linarith [palette_radius h], ?_, ?_⟩, ?_⟩
  · intro z
    rw [eq]
    apply f.le_one
  · intro z hz
    rw [eq] at hz
    change _ ∈ Function.support f at hz
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    exact abs_le.mp hz.le
  · intro z hz
    rw [eq]
    exact f.one_of_mem_closedBall (by simpa)

variable {e : Seam K} {r s : ℝ}

lemma Brush.strict (he : Brush e s r) : 0 < e := by
  refine lt_of_le_of_ne he.sash.nonneg fun h => ?_
  have hf := he.full 1 (by simpa using he.pos.le)
  rw [← h] at hf
  exact zero_ne_one hf

def stroke (e : Seam K) (c : HT I) (h : HB I) : HS I K :=
  (h * c.up) • (HS.const I e).translate c

private lemma dab_fill_real (he : Brush e s r) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let E := (h * Real.exp (c / 2)) • e.translate c
    E.Sash (c-r) (c+r) h ∧ ∀ z, |z.1.toAdd - c| ≤ s → h ≤ E z := by
  intro E
  have eq (z) : E z = h * e (advance (-c) z) := by
    rw [show E z = _ * e.translate c z from rfl, Seam.translate_apply,
      ← mul_assoc, mul_assoc h _ (Real.exp _), ← Real.exp_add, add_neg_cancel]
    simp
  refine ⟨⟨?_, by linarith [he.sash.lo_hi], hh, by linarith [he.sash.short], ?_, ?_⟩, ?_⟩
  · intro z
    rw [eq]
    exact mul_nonneg hh (he.sash.nonneg _)
  · intro z
    rw [eq]
    exact mul_le_of_le_one_right hh (he.sash.le _)
  · intro z hz
    rw [eq] at hz
    obtain ⟨hl,hu⟩ := he.sash.span _ (right_ne_zero_of_mul hz)
    rw [advance_time] at hl hu
    constructor <;> linarith
  · intro z hz
    rw [eq, he.full (advance (-c) z) (by simpa [sub_eq_add_neg]), mul_one]

variable {h : HB I} (c : HT I)

lemma Brush.dab (he : Brush e s r) (hh : 0 ≤ h) :
    (stroke e c h).Dab c r h := by
  unfold stroke
  ultra at hh
  ultra
  exact hh.mono fun _ hn i => (dab_fill_real he _ (hn i)).1

lemma Brush.filled (he : Brush e s r) (hh : 0 ≤ h) :
    (stroke e c h).Filled c s h := by
  unfold stroke
  ultra at hh
  ultra
  exact hh.mono fun _ hn i => (dab_fill_real he _ (hn i)).2

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (e h)

private lemma down_eq (a : HB I) : h*c.up*(c.down*a) = h*a := by
  rw [mul_assoc, ← mul_assoc c.up, c.up_down, one_mul]

private lemma up_eq (a : HB I) : h*c.up*(c.up*a) = c.front*h*a := by
  have hh : c.up*c.up = c.front := by
    ultra with n i
    rw [← Real.exp_add, add_halves]
  rw [← hh]
  ring

lemma mass_stroke : (stroke e c h).mass = h * HB.const I e.mass := by
  rw [stroke, map_smul, HS.mass_translate, HS.mass_const, smul_eq_mul, down_eq]

lemma turn_mass_stroke :
    (turn (stroke e c h)).mass = c.front * h * HB.const I e.flip.mass := by
  have ht (a : HB I) (x : HS I K) : turn (a • x) = a • turn x := by
    ultra with n i
    exact map_smul Seam.flip _ _
  rw [stroke, ht, map_smul, HS.turn_mass_translate, HS.turn_const, HS.mass_const,
    smul_eq_mul, up_eq]
  rfl

variable {e h}

private lemma allows {P : Packets K} {a b : ℝ} (hh : 0 ≤ h) (hab : P.Allows e a b) :
    P.HAllows (stroke e c h) (h*HB.const I a) (c.front*h*HB.const I b) := by
  simpa only [stroke, down_eq, up_eq] using
    (hab.lift.translate c).smul (mul_nonneg hh c.up_nonneg)

lemma brush_flip_pos (he : Brush e s r) : 0 < e.flip.mass := by
  apply Seam.mass_pos
  change 0 < turn e
  apply lt_of_le_of_ne (turn_nonneg.mpr he.sash.nonneg)
  intro h
  exact he.strict.ne (by simpa using congrArg turn h)

private lemma upper {x : HB I} (hx : 0 ≤ x) {m : ℝ} : x*HB.const I m ≪ₙ x :=
  (HB.const_nano_one m).mul_left_one hx

private lemma lower {x : HB I} (hx : 0 ≤ x) {m : ℝ} (hm : 0 < m) :
    x ≪ₙ x*HB.const I m := by
  simpa using (HB.nano_const 1 hm).mul_left hx

private lemma half (x : HB I) (m : ℝ) :
    2 * (x * HB.const I (m/2)) ≤ x * HB.const I m := by
  ultra with n i
  exact le_of_eq (by ring)

lemma Brush.stout (he : Brush e s r) (P : Packets K) (hh : 0 ≤ h) :
    (stroke e c h).Stout P c r h := by
  have hx := Seam.mass_pos he.strict
  have hy := brush_flip_pos he
  obtain ⟨_, hx'⟩ := P.allows e (half_pos hx)
  obtain ⟨a, ha⟩ := P.allows e.flip (half_pos hy)
  have hy' : P.Allows e a (e.flip.mass/2) := by simpa using ha.flip
  have hch := mul_nonneg c.front_nonneg hh
  exact {
    dab := he.dab c hh
    left := by rw [mass_stroke]; exact upper hh
    right := by rw [turn_mass_stroke]; exact upper hch
    allows := ⟨_,_,allows c hh hx', upper hh, upper hch⟩
    left_low := by rw [mass_stroke]; exact lower hh hx
    right_low := by rw [turn_mass_stroke]; exact lower hch hy
    rebate_left := by rw [mass_stroke]; exact ⟨_,_,allows c hh hx', half .., upper hch⟩
    rebate_right := by rw [turn_mass_stroke]; exact ⟨_,_,allows c hh hy', upper hh, half ..⟩
  }

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma stroke_flat {J : Batch} {ν : J.Mix} {c : HT J} {h : HB J} (e : Seam K)
    (hc : Batch.Flat ν (rows c)) (hh : Batch.Flat ν (rows h)) :
    Batch.Flat ν (rows (stroke e c h)) := by
  unfold stroke
  ultra [hc, hh] with n hc hh i j hij
  rw [hc i j hij, hh i j hij]

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
