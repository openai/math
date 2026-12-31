module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Ink
public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

/-!
# Numerical behavior of the two specializations of Film
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist

open ArithmeticGeometry.Langlands Langlands

open Filter Topology Langlands.BLine Langlands.Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable [IsAlgClosed (Tilt p (Cp p))]
variable (d : Disk (Tilt p (Cp p)))

local notation "A" => AinfC p

abbrev blot (z : K) : Film d →ₐ[A] A :=
  stain (clearing d) z

lemma coeff_spec (t : Film d) (i : ℕ) :
    Tendsto (fun z => ‖(blot d z t).coeff i‖) d.fronds
      (𝓝 ‖(mistify d t).coeff i‖) :=
  altitude_observe d (t.coeff i).val

lemma coeff_exact (t : Film d) (i : ℕ) (h : ‖(mistify d t).coeff i‖ ≠ 0) :
    ∀ᶠ z in d.fronds, ‖(blot d z t).coeff i‖ = ‖(mistify d t).coeff i‖ :=
  observe_exact d (t.coeff i).val (mt norm_eq_zero.mpr h)

section

variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {n : ℕ} {r : ℚ}

omit [IsAlgClosed (Tilt p (Cp p))] in
-- As in StudyWittRect.
private lemma vanish (h : BoxBound p M n r) (a : A)
    (hp : 0 < ‖(boxTilt p r).val‖)
    (ha : ∀ i ∈ Finset.range n, ‖a.coeff i‖ ≤ ‖(boxTilt p r).val‖ ^ p ^ i)
    (x : M) : a • x = 0 := by
  obtain ⟨b,e⟩ := a.dvd_sub_sum n
  rw [sub_eq_iff_eq_add.mp e, add_smul, mul_smul, h.pow, zero_add, Finset.sum_smul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hs : ‖(a.digit i : K)‖ ≤ ‖(boxTilt p r).val‖ := by
    refine le_of_pow_le_pow_left₀ (pow_ne_zero i (Fact.out : p.Prime).ne_zero) hp.le ?_
    rw [← norm_pow]
    have h' := ha i hi
    rw [← WittVector.digit_pow] at h'
    exact h'
  have hd : boxBracket p r ∣ WittVector.teichmuller p (a.digit i) := by
    rw [boxBracket_eq]
    apply map_dvd
    refine ⟨⟨_,?_⟩,Subtype.ext (mul_div_cancel₀ (a.digit i : K)
      (norm_pos_iff.mp hp)).symm⟩
    rwa [mem_unitBall,norm_div,div_le_one hp]
  obtain ⟨_,he⟩ := hd
  rw [he, mul_smul, mul_smul, h.bracket]

lemma blot_vanish (h : BoxBound p M n r) (t : Film d) (ht : mistify d t = 0) :
    ∀ᶠ z in d.fronds, ∀ x : M, blot d z t • x = 0 := by
  have hp : 0 < ‖(boxTilt p r).val‖ := by
    rw [show (boxTilt p r).val = Tilt.scale p (max r 0) from rfl, Tilt.norm_scale]
    exact pRad_pos p _
  have key i : ∀ᶠ z in d.fronds,
      ‖(blot d z t).coeff i‖ ≤ ‖(boxTilt p r).val‖ ^ p ^ i :=
    (coeff_spec d t i).eventually (eventually_le_nhds (by
      rw [ht, WittVector.zero_coeff, norm_zero]
      exact pow_pos hp _))
  filter_upwards [eventually_all_finset (Finset.range n) |>.mpr
    (fun i _ => key i)] with z hz using vanish h _ hp hz

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist
