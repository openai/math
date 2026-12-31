module

import Mathlib.RingTheory.WittVector.Complete
import OAI.NumberTheory.Langlands.ValuationFraction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin
public import OAI.NumberTheory.Langlands.Study.StudyWittRect

/-!
# Uniform line approximation for rectangles

Twin parameters at a regularity point give eventual congruence mod
any fixed rectangle, by finite Witt approximation.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin

open ArithmeticGeometry.Langlands Langlands
open Langlands.BLine Langlands.Study Filter

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed (Tilt p (Cp p))]
  {ι : Type*} {l : Filter ι} {x : BLine (Tilt p (Cp p))}
  {a b : ι → Tilt p (Cp p)} (h : Twin l x a b)
  {V : Set (BLine (Tilt p (Cp p)))}

local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p

include h

lemma digit (hx : x ∈ V) {f : K → A} (hf : (line K).WRegOn V f) (d : ℚ) (n : ℕ) :
    ∀ᶠ i in l, boxTilt p d ∣ (f (a i) - f (b i)).digit n := by
  let t := boxTilt p d ^ p ^ n
  let I := Ideal.span {t}
  let m := WittVector.map (p := p) (Ideal.Quotient.mk I)
  have hp : 0 < ‖boxTilt p d‖ := by
    change 0 < ‖Tilt.scale p (max d 0)‖
    rw [Tilt.norm_scale]
    exact pRad_pos p _
  have ht : 0 < ‖t‖ := by unfold t; rw [norm_pow]; exact pow_pos hp _
  have each j : ∀ᶠ i in l, (m (f (a i))).coeff j = (m (f (b i))).coeff j := by
    filter_upwards [h.germ (hf j x hx) _ ht] with i hi
    rw [WittVector.map_coeff, WittVector.map_coeff, Ideal.Quotient.eq,
      Ideal.mem_span_singleton, unitBall.dvd_iff_norm_le]
    rwa [dist_eq_norm] at hi
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr (fun j _ => each j)]
    with i hi
  have := WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.mp
    (fun j hj => hi j (Finset.mem_range.mpr hj)) n n.lt_succ_self
  rw [← map_sub, WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, ← WittVector.digit_pow, unitBall.dvd_iff_norm_le] at this
  unfold t at this
  rw [norm_pow, norm_pow] at this
  exact unitBall.dvd_iff_norm_le.mpr (le_of_pow_le_pow_left₀ (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero) hp.le this)

lemma rect (hx : x ∈ V) {f : K → A} (hf : (line K).WRegOn V f) (n : ℕ) (d : ℚ) :
    ∀ᶠ i in l, f (a i) - f (b i) ∈ boxRect p n d := by
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr
    (fun j _ => h.digit hx hf d j)] with i hi
  have w := (f (a i) - f (b i)).dvd_sub_sum n
  rw [boxRect, boxPair, boxBracket_eq]
  have key {I : Ideal A} {x y : A} (hw : x - y ∈ I) (hy : y ∈ I) : x ∈ I := by
    simpa using add_mem hw hy
  exact key
    (Ideal.mem_of_dvd _ w (Ideal.subset_span (Set.mem_insert ..)))
    (sum_mem (fun j hj => Ideal.mul_mem_right _ _
      (Ideal.mem_of_dvd _ (map_dvd _ (hi j hj))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))

public lemma rectM (hx : x ∈ V) {M : Type*} [AddCommGroup M] [Module A M]
    {f : K → M} (hf : (line K).MRegOn V f) (n : ℕ) (d : ℚ) :
    ∀ᶠ i in l, f (a i) - f (b i) ∈ boxRect p n d • (⊤ : Submodule A M) := by
  induction hf with
  | atom hw m =>
    filter_upwards [h.rect hx hw n d] with i hi
    rw [← sub_smul]
    exact Submodule.smul_mem_smul hi trivial
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with i hi hj
    rw [add_sub_add_comm]
    exact add_mem hi hj
  | congr _ he ih =>
    filter_upwards [h.first.eventually (he x hx), h.second.eventually (he x hx), ih]
      with i hi hj hk
    rwa [← hi, ← hj]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin
