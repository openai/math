module
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

/-!
# Real parts in infinite phase groups
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QGroup

variable {G : QGroup}

lemma re_le_one (g : G) : (g : ℍ).re ≤ 1 :=
  le_trans (le_abs_self _) (by simpa using qRe_le (g : ℍ))

lemma re_lt_one (g : G) (h : g ≠ 1) : (g : ℍ).re < 1 := by
  have hp : 0 < ‖(g : ℍ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e))
  have hp' := sq_pos_of_pos hp
  rw [norm_sub_sq_real, qRe_inner, norm_coe, norm_one] at hp'
  linarith

lemma re_mul_pair (x : ℍ) (g : G) :
    (x * (g : ℍ)).re + (x * (g : ℍ)⁻¹).re = 2 * (g : ℍ).re * x.re := by
  rw [inv_coe_eq_star]
  simp
  ring

/-- In an infinite phase group one can move continuously *in real part* towards zero.
No Lie group structure theory is needed. -/
lemma exists_re_mul [Infinite G] (x : ℍ) {a : ℝ} (ha : 0 ≤ a) (hx : a ≤ x.re) :
    ∃ g : G, (x * (g : ℍ)).re = a := by
  let f (g : G) := (x * (g : ℍ)).re
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨g, hg, hmin⟩ := (isClosed_le continuous_const hf).isCompact.exists_isMinOn
    (show {g | a ≤ f g}.Nonempty from ⟨1, by simpa [f]⟩) hf.continuousOn
  refine ⟨g, ?_⟩
  by_contra h
  have hlt : a < f g := lt_of_le_of_ne hg (Ne.symm h)
  let U := {k | a < f (g * k) ∧ a < f (g * k⁻¹)}
  have ho : IsOpen U := by
    rw [show U = _ from ofPred_and]
    apply IsOpen.inter <;> exact isOpen_lt continuous_const (by fun_prop)
  have eq : U = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (by simp [U, hlt]))
    rintro k ⟨h₁,h₂⟩
    by_contra hk
    have p : f (g*k) + f (g*k⁻¹) = 2 * (k : ℍ).re * f g := by
      simpa only [mul_assoc] using! re_mul_pair (x * (g : ℍ)) k
    have H₁ : f g ≤ f (g*k) := hmin h₁.le
    have H₂ : f g ≤ f (g*k⁻¹) := hmin h₂.le
    linarith [mul_lt_mul_of_pos_right (re_lt_one k hk) (lt_of_le_of_lt ha hlt)]
  have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton_one.mpr (eq ▸ ho)
  exact (not_finite_iff_infinite.mpr ‹Infinite G›) finite_of_compact_of_discrete

lemma exists_re_mul_zero [Infinite G] (x : ℍ) :
    ∃ g : G, (x * (g : ℍ)).re = 0 := by
  rcases le_total 0 x.re with h|h
  · exact exists_re_mul x le_rfl h
  · obtain ⟨g, hg⟩ := exists_re_mul (G := G) (-x) le_rfl (by simpa)
    refine ⟨g, ?_⟩
    rwa [neg_mul, Quaternion.re_neg, neg_eq_zero] at hg

lemma exists_re [Infinite G] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ g : G, (g : ℍ).re = a := by
  simpa using exists_re_mul (G := G) 1 ha ha'

lemma sq_of_re_zero (g : G) (h : (g : ℍ).re = 0) : (g : ℍ)^2 = -1 := by
  have e := Quaternion.star_mul_self (g : ℍ)
  rw [Quaternion.star_eq_neg.mpr h, neg_mul, ← pow_two, normSq_coe,
    Quaternion.coe_one, neg_eq_iff_eq_neg] at e
  exact e

lemma neg_one_mem_of_infinite (G : QGroup) [Infinite G] : (-1 : ℍ) ∈ G := by
  obtain ⟨g, hg⟩ := exists_re (G := G) le_rfl zero_le_one
  rw [← sq_of_re_zero g hg]
  exact pow_mem g.property _

end OAI.NumberTheory.BSD.RADCOM.QGroup
