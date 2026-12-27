module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Course
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Cost estimates from a course weight
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.Bound

/-- Any polynomial growth is bounded by an arbitrarily slow exponential. -/
theorem Growth.bound_exp_rate (P : Growth) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → P t ≤ K * Real.exp (a*t) := by
  have h : Poly (fun t => |(0:ℝ)| + ell t) (fun t => ell (P t)) := by growth_bound
  obtain ⟨Q,hQ⟩ := h.absorb_log ha
  refine ⟨Real.exp (Q |0|), Real.exp_pos _, fun t ht => ?_⟩
  specialize hQ t
  rw [abs_of_nonneg ht] at hQ
  rw [← Real.exp_add]
  refine le_trans ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans hQ))
  rw [exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

end BSD.Bound

namespace BSD.P3.Vol.Soft

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y : ℤ × ℂ → C} {f : ∀ i, X i ⟶ Y i} {b : ℝ}

theorem course_growth_weighted (hb : 0 ≤ b)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|) f) (m : Growth) :
    ∃ P : Growth, ∀ z : ℂ, ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t) * ENNReal.ofReal (m |(n:ℝ)|)) ≤ ENNReal.ofReal (P (‖z‖+t)) := by
  obtain ⟨P,hP⟩ := profile_int (f := f) (u := fun z => ‖z‖)
    (d := fun _ => 0) (w := fun z => ‖z‖ ^ 2)
    ((hf.mono (by growth_bound)).of_le (fun i => by simpa using Course.le_sq hb i.2)) 1 m
  refine ⟨P.comp (Growth.id + Growth.id ^ 2), fun z t ht => ?_⟩
  specialize hP z (t + ‖z‖ ^ 2) (by positivity)
  rw [show ‖z‖ ^ 2 - (t + ‖z‖ ^ 2) = -t by ring, Growth.one_apply,
    ENNReal.ofReal_one,mul_one,abs_norm] at hP
  refine hP.trans (ENNReal.ofReal_le_ofReal (P.mono ?_))
  rw [Growth.add_apply,Growth.pow_apply,Growth.id_apply,max_eq_right (by positivity),
    ← add_assoc]
  gcongr
  simp [ht]

theorem course_growth (hb : 0 ≤ b)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|) f) :
    ∃ P : Growth, ∀ z : ℂ, ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t)) ≤ ENNReal.ofReal (P (‖z‖+t)) := by
  simpa using course_growth_weighted hb hf 1

private theorem sector_param (c : ℝ) (hc : 0 < c) (S : ℂ → Prop) :
    Poly (fun i : ℤ × Subtype S =>
      |(0:ℝ)| + ell (|c * ‖i.2.val‖| + |(i.1:ℝ)|))
      (fun i => ell ‖i.2.val‖) := by
  let D (i : ℤ × Subtype S) := |c * ‖i.2.val‖| + |(i.1:ℝ)|
  have h : Moderate (fun i => |(0:ℝ)| + ell (D i)) (fun i => D i / c) := by growth_bound
  refine (h.of_le' (g := fun i => ‖i.2.val‖) (fun i => ?_)).ell
  rw [abs_norm,le_div_iff₀ hc,mul_comm]
  exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- Rapid decay in any closed right subsector. -/
theorem course_sector_weighted {δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|) f) (q : Growth) (m : Growth) :
    ∃ P : Growth, ∀ z : ℂ, δ * ‖z‖ ≤ z.re → ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t) * ENNReal.ofReal (m |(n:ℝ)|)) * ENNReal.ofReal (q ‖z‖) ≤ ENNReal.ofReal (P t) := by
  let S (z : ℂ) := δ * ‖z‖ ≤ z.re
  let r (i : ℤ × Subtype S) := (i.1,i.2.val)
  let c := b*δ
  have hc : 0 < c := mul_pos hb hδ
  have h (z : ℂ) (hz : S z) : Course b z ≤ 0 - |c * ‖z‖| := by
    change δ * ‖z‖ ≤ z.re at hz
    rw [Course.right b (le_trans (by positivity) hz),zero_sub,
      abs_of_nonneg (by positivity),neg_mul]
    unfold c
    rw [mul_assoc]
    gcongr
  obtain ⟨P,hP⟩ := profile_int (f := fun i => f (r i)) (u := fun _ => 0)
    (d := fun z => c * ‖z.val‖) (w := fun _ => 0)
    (((hf.reindex r).mono (sector_param c hc S)).of_le
      (fun i => sub_le_sub_right (h i.2.val i.2.property) _))
    (q.comp (Growth.const c⁻¹ * Growth.id)) m
  refine ⟨P, fun z hz t ht => ?_⟩
  specialize hP ⟨z,hz⟩ t ht
  rw [Growth.comp_apply,Growth.mul_apply,Growth.const_apply,Growth.id_apply,
    max_eq_right (abs_nonneg _),abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), inv_mul_cancel_left₀ hc.ne',
    zero_sub,abs_zero,zero_add] at hP
  exact hP

theorem course_sector {δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|) f) (q : Growth) :
    ∃ P : Growth, ∀ z : ℂ, δ * ‖z‖ ≤ z.re → ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t)) * ENNReal.ofReal (q ‖z‖) ≤ ENNReal.ofReal (P t) := by
  simpa using course_sector_weighted hb hδ hf q 1

theorem course_decay (hb : 0 < b)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|) f) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, |z.im| ≤ z.re → ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t)) ≤
        ENNReal.ofReal (K * Real.exp (t/4) / (1 + ‖z‖)^6) := by
  obtain ⟨P,hP⟩ := course_sector (δ := 1/2) hb (by norm_num) hf ((1 + Growth.id)^6)
  obtain ⟨K,hK,h⟩ := P.bound_exp_rate (a := 1/4) (by norm_num)
  refine ⟨K,hK, fun z hz t ht => ?_⟩
  have hz' : (1/2) * ‖z‖ ≤ z.re := by
    have he := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg ((abs_nonneg _).trans hz)] at he
    linarith
  specialize hP z hz' t ht
  rw [Growth.pow_apply,Growth.add_apply,Growth.one_apply,Growth.id_apply,
    max_eq_right (norm_nonneg _)] at hP
  rw [ENNReal.ofReal_div_of_pos (by positivity), show t/4 = 1/4*t by ring]
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top)]
  exact hP.trans (ENNReal.ofReal_le_ofReal (h t ht))

end BSD.P3.Vol.Soft

end OAI.NumberTheory.BirchSwinnertonDyer
