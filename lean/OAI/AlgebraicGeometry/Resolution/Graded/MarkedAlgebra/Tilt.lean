module

public import Mathlib.Algebra.Algebra.Operations
public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic

/-!
# Tilting by the grading

Refine the grading valuation by a valuation at strictly smaller scale, applied to
leading parts. Centeredness of the latter ensures the refinement can only decrease
values on `A`.

We also include a Lipschitz comparison lemma for the grading valuation.
-/

open OAI.RingTheory

public section

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (s : MarkedAlgebra k K) (x : s.CenteredValuation) {f g : K}

theorem lt_add_small {a b : K} (h : s.weight.valuation f < s.weight.valuation g) (hb : b ≠ 0) :
    s.weight.valuation f + x.valuation a < s.weight.valuation g + x.valuation b := by
  have hg := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt h).ne'
  rw [s.weight.valuation.eq_value hg] at h ⊢
  rw [x.valuation.eq_value hb, ← WithBot.coe_add]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hf : f = 0
  · simp [hf]
  rw [s.weight.valuation.eq_value hf] at h ⊢
  rw [x.valuation.eq_value ha, ← WithBot.coe_add, WithBot.coe_lt_coe]
  obtain ⟨r, hr⟩ := s.weight.value_real f
  obtain ⟨t, ht⟩ := s.weight.value_real g
  have hrt : r < t := (algebraMap_strictMono ValueField).lt_iff_lt.mp
    (hr.trans_lt ((WithBot.coe_lt_coe.mp h).trans_eq ht.symm))
  have hh := (abs_lt.mp (x.infinitesimal (a / b) (t - r) (sub_pos.mpr hrt))).2
  rw [x.valuation.value_div ha hb, map_sub, hr, ht] at hh
  calc
    _ = s.weight.valuation.value f +
        (x.valuation.value a - x.valuation.value b + x.valuation.value b) := by
      rw [sub_add_cancel]
    _ < s.weight.valuation.value f +
      (s.weight.valuation.value g - s.weight.valuation.value f + x.valuation.value b) :=
      by gcongr
    _ = _ := by rw [← add_assoc, add_sub_cancel]

private theorem tilt_add_aux (f g : K) :
    s.weight.valuation (f + g) + x.valuation (s.weight.lead (f + g)) ≤
      max (s.weight.valuation f + x.valuation (s.weight.lead f))
        (s.weight.valuation g + x.valuation (s.weight.lead g)) := by
  by_cases hf : s.weight.valuation (f + g) < s.weight.valuation f
  · have hne := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt hf).ne'
    exact le_max_of_le_left (s.lt_add_small x hf (s.weight.lead_ne_zero hne)).le
  by_cases hg : s.weight.valuation (f + g) < s.weight.valuation g
  · have hne := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt hg).ne'
    exact le_max_of_le_right (s.lt_add_small x hg (s.weight.lead_ne_zero hne)).le
  by_cases h : f + g = 0
  · rw [h, s.weight.valuation.map_zero, WithBot.bot_add]; exact bot_le
  let d := s.weight.valuation.value (f + g)
  have hd : s.weight.valuation (f + g) = ↑d := s.weight.valuation.eq_value h
  have aux (a : K) (ha : s.weight.valuation a ≤ s.weight.valuation (f + g)) :
      s.weight.valuation (f + g) + x.valuation (s.weight.coeff d a) ≤
        s.weight.valuation a + x.valuation (s.weight.lead a) := by
    rcases ha.eq_or_lt with he|hl
    · rw [s.weight.coeff_eq_lead (he.trans hd), he]
    · rw [s.weight.coeff_of_lt (hl.trans_eq hd), x.valuation.map_zero,
        WithBot.add_bot]; exact bot_le
  rw [← s.weight.coeff_eq_lead hd, map_add (s.weight.coeff d)]
  refine (add_le_add le_rfl (x.valuation.map_add _ _)).trans ?_
  rw [add_max]
  exact max_le_max (aux _ (not_lt.mp hf)) (aux _ (not_lt.mp hg))

/-- The valuation refining degree by `x` of the leading part. -/
def tilt : LogValuation K ValueField where
  toFun f := s.weight.valuation f + x.valuation (s.weight.lead f)
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by
    rw [map_mul s.weight.lead, x.valuation.map_mul, s.weight.valuation.map_mul, add_add_add_comm]
  map_add' := s.tilt_add_aux x

theorem tilt_apply (f : K) :
    s.tilt x f = s.weight.valuation f + x.valuation (s.weight.lead f) := by rfl

instance : (s.tilt x).Trivial k where
  eq_zero' a ha := by
    rw [s.tilt_apply, s.weight.lead_algebraMap, s.weight.valuation.trivial ha,
      x.valuation.trivial ha, zero_add]

theorem tilt_value (f : K) :
    (s.tilt x).value f = s.weight.valuation.value f + x.valuation.value (s.weight.lead f) := by
  by_cases hf : f = 0
  · simp [hf]
  apply LogValuation.value_eq
  rw [s.tilt_apply, s.weight.valuation.eq_value hf,
    x.valuation.eq_value (s.weight.lead_ne_zero hf), WithBot.coe_add]

theorem tilt_value_le (hf : f ∈ s.A) :
    (s.tilt x).value f ≤ s.weight.valuation.value f := by
  rw [s.tilt_value, add_le_iff_nonpos_right]
  exact x.nonpos (s.weight.lead_mem hf)

theorem tilt_le (hf : f ∈ s.A) : s.tilt x f ≤ s.weight.valuation f := by
  by_cases h : f = 0
  · simp [h]
  rw [s.weight.valuation.eq_value h, (s.tilt x).eq_value h, WithBot.coe_le_coe]
  exact s.tilt_value_le x hf

theorem lt_tilt (h : s.weight.valuation f < s.weight.valuation g) :
    s.weight.valuation f < s.tilt x g := by
  have hg := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt h).ne'
  rw [s.tilt_apply]
  simpa using s.lt_add_small x (a := 1) h (s.weight.lead_ne_zero hg)

/-- Valuations between the tilt and the degree are determined on `A` by leading parts. -/
theorem valuation_lead_of_bounds (g : LogValuation K ValueField)
    (hl : ∀ f ∈ s.A, s.tilt x f ≤ g f) (hu : ∀ f ∈ s.A, g f ≤ s.weight.valuation f) (hf : f ∈ s.A) :
    g (s.weight.lead f) = g f := by
  by_cases h : f = 0
  · simp [h]
  apply g.map_eq_of_sub_lt
  rw [g.map_sub_swap]
  refine (hu _ (s.A.sub_mem hf (s.weight.lead_mem hf))).trans_lt ?_
  exact (s.lt_tilt x (s.weight.sub_lead h)).trans_le (hl f hf)

/-! ### Comparison via homogeneous generators -/

open scoped Pointwise

private theorem comparison (m : LogValuation K ValueField) [m.Trivial k]
    (δ : ValueField) {S : Set K}
    (hS : ∀ a ∈ S, a ∈ s.A ∧ s.weight.Homogeneous a ∧ m a ≤ s.weight.valuation a + ↑δ)
    (hf : f ∈ Submodule.span k S) : m f ≤ s.weight.valuation f + ↑δ := by
  have hfA : f ∈ s.A := by
    have hle : Submodule.span k S ≤ s.A.toSubmodule :=
      Submodule.span_le.mpr fun a ha => (hS a ha).1
    exact hle hf
  have hc (d : ValueField) : m (s.weight.coeff d f) ≤ ↑d + ↑δ := by
    clear hfA
    induction hf using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨-, ha, hma⟩ := hS a ha
      rw [ha.coeff]
      split
      next he => exact he ▸ hma
      next => simp
    | zero => simp
    | add _ _ _ _ h g =>
      rw [map_add (s.weight.coeff d)]
      exact m.map_add_le h g
    | smul c _ _ h =>
      rw [map_smul]
      exact (m.map_smul_le _ _).trans h
  obtain ⟨t, ht⟩ := s.weight.exists_sum_coeff hfA
  conv_lhs => rw [← ht]
  refine m.map_sum_le fun d _ => ?_
  rcases lt_or_ge (s.weight.valuation f) ↑d with h | h
  · rw [s.weight.coeff_of_lt h, m.map_zero]
    exact bot_le
  · exact (hc d).trans (add_le_add h le_rfl)

theorem le_weight (v : LogValuation K ValueField) (htr : v.Trivial k)
    (hv : ∀ f ∈ s.generators, v f ≤ s.weight.valuation f) (hf : f ∈ s.A) : v f ≤
      s.weight.valuation f := by
  have h : f ∈ Submodule.span k (Submonoid.closure (s.generators : Set K) : Set K) := by
    rw [← Algebra.adjoin_eq_span, s.adjoin_generators]
    exact hf
  refine (s.comparison v 0 ?_ h).trans ?_
  · intro a ha
    simp only [WithBot.coe_zero, add_zero]
    induction ha using Submonoid.closure_induction with
    | mem a ha => exact ⟨s.generator_mem ha, s.generator_homogeneous ha, hv a ha⟩
    | one => simp
    | mul _ _ _ _ ih1 ih2 =>
      refine ⟨s.A.mul_mem ih1.1 ih2.1, ih1.2.1.mul ih2.2.1, ?_⟩
      rw [v.map_mul, s.weight.valuation.map_mul]
      exact add_le_add ih1.2.2 ih2.2.2
  · simp

/-- If slightly above the weight bound on homogeneous generators, then the excess
on degree `d` polynomials is bounded linearly in `d`. -/
theorem le_weight_add (v : LogValuation K ValueField) (htr : v.Trivial k) (ε : ValueField)
    (hv : ∀ f ∈ s.generators, v f ≤ s.weight.valuation f + ↑ε)
    {d : ℕ} (hf : f ∈ Submodule.span k (s.generators : Set K) ^ d) :
    v f ≤ s.weight.valuation f + ↑((d : ValueField) * ε) := by
  rw [Submodule.span_pow] at hf
  refine s.comparison v _ ?_ hf
  clear hf
  induction d with
  | zero =>
    intro a ha
    have : a = 1 := by simpa using ha
    simp [this]
  | succ d ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    obtain ⟨hbA, hbH, hbv⟩ := ih b hb
    refine ⟨s.A.mul_mem hbA (s.generator_mem hc), hbH.mul (s.generator_homogeneous hc), ?_⟩
    rw [v.map_mul, s.weight.valuation.map_mul, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      add_add_add_comm (s.weight.valuation b)]
    exact add_le_add hbv (hv c hc)

end OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra
