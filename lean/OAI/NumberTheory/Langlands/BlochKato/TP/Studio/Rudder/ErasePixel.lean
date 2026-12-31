module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flywheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Helm
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era

/-!
# Pixel cash accounting

Use Era at a finite set of places. For a dab, with periods ≤ 2B (B≥1),
price 100 (B h + b exp(-c)) suffices. Gives in particular SharpSpray.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Rudder

open Pixel

lemma period_pv (q : Nat.Primes) : (pv q).period = Real.log q.val := by
  rw [pv, Place.finite_period, FinPlace.q_rat]
  simp

lemma span_pad {K : Type} [Group K] [TopologicalSpace K] {e : Seam K} {c h r s : ℝ}
    (he : e.Sash (c-r) (c+r) h) (hrs : r ≤ s) :
    Span e (c-s) (c+s) h := by
  refine ⟨by linarith [he.lo_hi], he.thick, he.nonneg, he.le, fun z hz => ?_⟩
  apply Set.Icc_subset_Icc ?_ ?_ (he.span z hz.ne')
  · linarith
  · linarith

private lemma debt_bound {v : Place ℚ} {B c r h b : ℝ} (hB : 1 ≤ B)
    (hv : v.period ≤ 2*B) (hr : 2*r < Real.log 2) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    debt (c-r) (c+r) h v b ≤ 100 * (B*h + Real.exp (-c)*b) := by
  have hu : c+r - (c-r) + v.period + 1 ≤ 10 * B := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : Real.exp r ≤ 2 := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log (by norm_num)
  have hr' : Real.exp (-(c-r)) ≤ 10 * Real.exp (-c) := by
    rw [show -(c-r) = r + -c by ring, Real.exp_add]
    gcongr
    linarith
  unfold debt
  calc
    _ ≤ 10 * (h * (10*B) + b * (10*Real.exp (-c))) := by gcongr
    _ = _ := by ring

lemma max_period (S : Finset (Place ℚ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v ∈ S, Place.period v ≤ 2*B := by
  obtain ⟨b, hb⟩ := (S.finite_toSet.image Place.period).bddAbove
  refine ⟨max 1 b, le_max_left .., fun v hv => ?_⟩
  have : v.period ≤ b := hb ⟨v, hv, rfl⟩
  linarith [le_max_left 1 b, le_max_right 1 b]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma erase_pixel (era : EraAPI K) {x y} {e : Seam K} {S : Finset (Place ℚ)}
    {B c r h a b : ℝ} (hxy : x ≠ y) (he : e.Sash (c-r) (c+r) h)
    (hB : 1 ≤ B) (hS : ∀ v ∈ S, Place.period v ≤ 2*B) (hb : 0 ≤ b)
    (ha : 100 * (B*h + Real.exp (-c)*b) ≤ a) :
    Eligible (seam x y e) (mark y (Pole.pin K (fares S b))) (mark x (Pole.pin K (fares S a))) := by
  have hh := he.thick
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  apply era.erase hxy (span_pad he le_rfl) (fares_nonneg hb) (fares_nonneg ha0)
  intro u hu v hv
  rw [fares_apply] at hu
  rw [fares_apply, fares_apply, hv]
  split at hu
  · rename_i hn
    simp only [hn, ite_true]
    exact le_trans (debt_bound hB (hS _ hn) (by linarith [he.short]) hh hb) ha
  · exact False.elim (lt_irrefl _ hu)

lemma sharp_pixel (era : EraAPI K) {I : ℕ → Type} {x y} {E : HS I K} {e r h}
    (hxy : x ≠ y) (he : E.Dab e r h) : SharpSpray x y E e h := by
  intro S
  obtain ⟨B, hB, hS⟩ := max_period S
  refine ⟨HB.const I (100*B), ?_, HB.const_nano_one _, ?_⟩
  · ultra with n i
    positivity
  intro a b hb ha
  ultra [he, hb, ha] with n he hb ha i
  apply erase_pixel era hxy (he i) hB hS (hb i)
  apply le_trans _ (ha i)
  have hx : 0 ≤ Real.exp (-reps e n i) * reps b n i := by specialize hb i; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) hx]

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
