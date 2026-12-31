module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAperture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Aperture with ordinary length; back to tests
-/

public section

open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
  {r w : ℝ} {P : Profile F.G → X.Cut} {v : FinPlace F}
  {f g a b : Profile F.G} {s t D H : ℝ}

lemma spCross_local :
    (A.place v).IsLocal (spCross A X P v s t f g).obj :=
  ((A.place v).isLocal_reduce ..).of_monic (spCross A X P v s t f g).incl_monic

namespace Aperture

variable (h : Aperture A X r w P v)
include h

lemma upper_len (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) (hst : s ≤ t) :
    (A.place v).len (spCross A X P v s t (f + a) (f + b)).obj ≤
      (t - s) * (r * f.mass) + r * overlap v a b := by
  rw [← (A.place v).integral_len spCross_local]
  simpa using integral_mono ((A.place v).integrable_len _) (integrable_const _)
    (h.upper · hab hw hst)

lemma formula_len (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w)
    (hD : DepthBound v a b D) (hst : s + D ≤ t) :
    (A.place v).len (spCross A X P v s t (f + a) (f + b)).obj =
      (t - s) * (r * f.mass) + r * overlap v a b := by
  rw [← (A.place v).integral_len spCross_local]
  simp [fun e => h.formula e hab hw hD hst]

lemma crossLen_le (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) (hH : 0 ≤ H) :
    crossLen A X P v H (f + a) (f + b) ≤ H * (r * f.mass) + r * overlap v a b := by
  have h' := h.upper_len hab hw hH
  rw [sub_zero] at h'
  exact h'

lemma crossLen_eq (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w)
    (hD : DepthBound v a b D) (hH : D ≤ H) :
    crossLen A X P v H (f + a) (f + b) = H * (r * f.mass) + r * overlap v a b := by
  have h' := h.formula_len hab hw hD (show 0 + D ≤ H by rwa [zero_add])
  rw [sub_zero] at h'
  exact h'

lemma eventually_crossLen (hab : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) :
    ∀ᶠ H in atTop,
      crossLen A X P v H (f + a) (f + b) = H * (r * f.mass) + r * overlap v a b := by
  obtain ⟨_, hD⟩ := exists_depthBound v a b
  exact (eventually_ge_atTop _).mono fun _ => h.crossLen_eq hab hw hD

lemma eventually_crossLen_inf (hw : (f ⊔ g).mass ≤ w) :
    ∀ᶠ H in atTop, crossLen A X P v H f g =
      H * (r * (f ⊓ g).mass) + r * overlap v (f - g) (g - f) := by
  have hf : (f ⊓ g) + (f - g) = f := by rw [add_comm, Profile.sub_add_inf]
  have hg : (f ⊓ g) + (g - f) = g := by rw [inf_comm, add_comm, Profile.sub_add_inf]
  have hfit : ((f ⊓ g) + (f - g) + (g - f)).mass ≤ w := by
    rwa [hf, add_comm, Profile.sub_add_eq_sup, sup_comm]
  have hz : (f - g) ⊓ (g - f) = 0 := by
    ext x
    simp only [Profile.inf_apply, Profile.sub_apply, Profile.zero_apply]
    rcases le_total (f x) (g x) with hl|hl
    · rw [max_eq_right (sub_nonpos.mpr hl), min_eq_left (le_max_right ..)]
    · rw [max_eq_right (sub_nonpos.mpr hl), min_eq_right (le_max_right ..)]
  simpa only [hf, hg] using h.eventually_crossLen (by simp [hz]) hfit

end Aperture

section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {m : ℝ → Profile Gal(K/ℚ) → Profile Gal(K/ℚ) → ℝ}
  {ok : Profile Gal(K/ℚ) → Prop} {u : FinPlace K}

/-- The upper bound plus depth tests suffice for `PairApex`. -/
theorem pairApex_of_upper (hr : 0 ≤ r)
    (h : ∀ a b : Profile Gal(K/ℚ), a.Step → b.Step → a ⊓ b = 0 →
      BoundTest r ok m a b (overlap u a b))
    (d : ∀ x ℓ g h (j : ℤ) a b, 0 < ℓ → ℓ ≤ logPrime u.p → (j ≠ 0 ∨ g ≠ h) → 0 ≤ a → a ≤ b →
      MatchTest r ok m (leg x ℓ g a) (leg (x + j * logPrime u.p) ℓ h b)
        ((b-a) * (Real.exp x * coeff u j g h))) :
    PairApex r (logPrime u.p) (coeff u) ok m where
  aligned x ℓ g g' j a b hl hs hn ha hb f hf ho H hH :=
    (h _ _ (step_leg ..) (step_leg ..) (aligned_leg_inf hs hn) f hf ho H hH).trans (by
      gcongr
      exact (aligned_overlap_bounds hl.le hs j g g' ha hb).2)
  separated x ℓ x' ℓ' g g' a b _ _ _ _ hs _ _ := by
    have hw : Away u (leg x ℓ g a) (leg x' ℓ' g' b) := hs.away g g'
    rw [← hw.overlap_zero]
    exact h _ _ (step_leg ..) (step_leg ..) hw.inf_zero
  depth := d

end

theorem IsSlots.crossLen_of_le (h : IsSlots X r w P) (hs : (A.spec v).Good)
    (hf : f.mass ≤ w) (hH : 0 ≤ H)
    (hle : A.sp v 0 H X (P f) ≤ A.sp v 0 H X (P g)) :
    crossLen A X P v H f g = H * (r * f.mass) := by
  rw [crossLen, inf_eq_left.mpr hle, Palette.sp, (A.spec v).len_sp,
    Arith.width, sub_zero, max_eq_left hH, h.slot_rank, min_eq_right hf]

theorem Aperture.pairApex (ha : Aperture A X r w P v)
    (h : IsSlots X r w P) (hs : (A.spec v).Good) :
    PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v) := by
  apply pairApex_of_upper h.mult_nonneg
  · exact fun _ _ _ _ hz _ _ ho _ hH => ha.crossLen_le (by simp [hz]) ho hH
  · intro x ℓ g g' j a b _ hl _ hn hab f _ hfa hfb H hH hd
    exact (h.crossLen_of_le hs hfa hH (ha.through hfa hfb (thinOrbits_leg hl)
      (fun y hy => by
        obtain ⟨z, hz⟩ := matchedThrough_leg j g g' hn hab y hy
        exact ⟨z, by rw [sub_zero]; exact hd.trans hz⟩))).ge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
