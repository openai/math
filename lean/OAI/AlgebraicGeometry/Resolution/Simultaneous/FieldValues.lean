module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.PiecewiseLinear
public import OAI.RingTheory.Dimension.FiniteType
public import OAI.RingTheory.LogValuation.Basic
public import OAI.RingTheory.LogValuation.Residue
public import OAI.RingTheory.LogValuation.Subalgebra
import OAI.RingTheory.LogValuation.Center

/-!
# Piecewise linear comparisons and ultralimits of field valuations

It suffices to check piecewise linear dependence on the coordinate ring:
the value of a nonzero quotient is the difference of the values of its
numerator and denominator. Over a finitely generated field, `exists_ultralimit`
realizes the eventual comparisons between piecewise linear expressions in these
values by a single valuation.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

/-- Piecewise linear dependence on the coordinate ring extends to the fraction field. -/
theorem piecewiseLinear_of_valueOn {k K X : Type*} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsFractionRing A K] {s : Set X} {D} {v : X → LogValuation K ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s D (fun x => (v x).value f)) (f : K) :
    PiecewiseLinear s D (fun x => (v x).value f) := by
  by_cases hf : f = 0
  · exact h f (hf ▸ A.zero_mem)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A f
  change (a : K) / b ≠ 0 at hf
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hf
  exact ((h a a.property).sub (h b b.property)).congr fun x _ => ((v x).value_div ha hb).symm

/-- Numerical entries for piecewise linear and common-max formulas (default zero on zero). -/
noncomputable abbrev entries {k K Γ X : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (A : Subalgebra k K) (m : X → LogValuation K Γ) (f : A) (x : X) : Γ :=
  (m x).value f

noncomputable section

/-- All evaluation maps on the space of field valuations. -/
def valuationFunctions (K : Type*) [Field K] : Set (LogValuation K ValueField → ValueField) :=
  Set.range (fun f : K => fun v => v.value f)

lemma piecewiseLinear_value {K : Type*} [Field K] (f : K) {s} :
    PiecewiseLinear s (valuationFunctions K) (fun v => v.value f) :=
  .param ⟨f, rfl⟩

lemma PiecewiseLinear.valuationFunctions_map {K : Type*} [Field K] {e}
    (h : PiecewiseLinear Set.univ (valuationFunctions K) e)
    (v : LogValuation K ValueField)
    (g : ValueField →+o ValueField) :
    e (v.map g) = g (e v) := by
  induction h with
  | zero => rw [map_zero]
  | param h =>
    obtain ⟨f, rfl⟩ := h
    exact LogValuation.map_value ..
  | add _ _ ih ih' => simp only [ih, ih', map_add]
  | max _ _ ih ih' => simp only [ih, ih', (OrderHomClass.monotone g).map_max]
  | smul _ _ ih => simp only [ih, map_rat_smul]
  | congr _ h ih =>
    rw [← h (Set.mem_univ (v.map g)), ← h (Set.mem_univ v)]
    exact ih

end

/-!
## Ultralimits of valuations for piecewise linear comparisons

Take the ultralimit of the valuation rings and realize it by a valuation into
`ValueField`. Membership tests determine all comparisons. Indeed, locally in the
filter, a positive integer multiple of each expression is the value of a single
nonzero field element.
-/

open OAI.RingTheory.Dimension Filter

variable {k K I : Type*} [Field K]

section

variable {F : Filter (LogValuation K ValueField)}
  {a b : LogValuation K ValueField → ValueField}

/-- Represented by one field element after clearing denominators. -/
private def LocallyRepresented (F : Filter (LogValuation K ValueField))
    (a : LogValuation K ValueField → ValueField) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ ∀ᶠ v in F, n • a v = v.value x

private lemma LocallyRepresented.zero : LocallyRepresented F (fun _ => 0) :=
  ⟨1, one_pos, 1, one_ne_zero, Eventually.of_forall fun _ => by simp⟩

private lemma LocallyRepresented.congr (ha : LocallyRepresented F a) (h : ∀ᶠ v in F, a v = b v) :
    LocallyRepresented F b := by
  obtain ⟨n, hn, x, hx, he⟩ := ha
  exact ⟨n, hn, x, hx, (he.and h).mono fun v ⟨hv, hv'⟩ => by rwa [← hv']⟩

private lemma LocallyRepresented.add (ha : LocallyRepresented F a) (hb : LocallyRepresented F b) :
    LocallyRepresented F (fun v => a v + b v) := by
  obtain ⟨m, hm, x, hx, ha⟩ := ha
  obtain ⟨n, hn, y, hy, hb⟩ := hb
  refine ⟨m * n, mul_pos hm hn, x ^ n * y ^ m,
    mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy), ?_⟩
  filter_upwards [ha, hb] with v hv hv'
  rw [mul_smul, smul_add, smul_add, smul_comm m n, hv, hv',
    v.value_mul (pow_ne_zero _ hx) (pow_ne_zero _ hy), v.value_pow, v.value_pow]

private lemma LocallyRepresented.smul (ha : LocallyRepresented F a) (q : ℚ) :
    LocallyRepresented F (fun v => q • a v) := by
  obtain ⟨n, hn, x, hx, ha⟩ := ha
  refine ⟨q.den * n, mul_pos q.den_pos hn, x ^ q.num, zpow_ne_zero _ hx, ?_⟩
  filter_upwards [ha] with v hv
  rw [mul_smul, smul_comm n q, hv, ← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num,
    Int.cast_smul_eq_zsmul, v.value_zpow]

-- Suppose the filter decides ring membership pointwise.
variable (hF : ∀ x : K, (∀ᶠ v in F, x ∈ v.ring) ∨ (∀ᶠ v in F, x ∉ v.ring))
include hF

private lemma eventually_comparable (ha : LocallyRepresented F a) (hb : LocallyRepresented F b) :
    (∀ᶠ v in F, a v ≤ b v) ∨ (∀ᶠ v in F, ¬ a v ≤ b v) := by
  have hs : LocallyRepresented F (fun v => a v - b v) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using ha.add (hb.smul (-1))
  obtain ⟨n, hn, x, hx, he⟩ := hs
  have hh : ∀ᶠ v in F, x ∈ v.ring ↔ a v ≤ b v := by
    filter_upwards [he] with v hv
    rw [v.mem_ring, v.eq_value hx, ← WithBot.coe_zero, WithBot.coe_le_coe, ← hv,
      ← not_lt, nsmul_pos_iff hn.ne', not_lt, sub_nonpos]
  exact (hF x).imp (fun h => h.congr hh) (fun h => h.congr (hh.mono fun _ h => h.not))

private lemma locallyRepresented_of_piecewiseLinear
    (ha : PiecewiseLinear Set.univ (valuationFunctions K) a) :
    LocallyRepresented F a := by
  induction ha with
  | zero => exact LocallyRepresented.zero
  | param h =>
    obtain ⟨x, rfl⟩ := h
    by_cases hx : x = 0
    · simp only [hx, LogValuation.value_zero]; exact LocallyRepresented.zero
    · exact ⟨1, one_pos, x, hx, Eventually.of_forall fun _ => one_smul ..⟩
  | add _ _ ih ih' => exact ih.add ih'
  | max _ _ ih ih' =>
    rcases eventually_comparable hF ih ih' with h | h
    · exact ih'.congr (h.mono fun _ hv => (max_eq_right hv).symm)
    · exact ih.congr (h.mono fun _ hv => (max_eq_left (le_of_not_ge hv)).symm)
  | smul _ q ih => exact ih.smul q
  | congr _ h ih => exact ih.congr (Eventually.of_forall fun _ => h (Set.mem_univ _))

end

/-- Realization of an ultralimit, with simultaneous transfer for all piecewise linear comparisons. -/
lemma exists_ultralimit [Field k] [Algebra k K] [Algebra.EssFiniteType k K]
    (v : I → LogValuation K ValueField) (ht : ∀ i, (v i).Trivial k) (l : Ultrafilter I) :
    ∃ w : LogValuation K ValueField, w.Trivial k ∧
      ∀ a b, PiecewiseLinear Set.univ (valuationFunctions K) a →
        PiecewiseLinear Set.univ (valuationFunctions K) b →
        (a w ≤ b w ↔ ∀ᶠ i in l, a (v i) ≤ b (v i)) := by
  -- Form and realize the ultralimit valuation ring.
  let R : ValuationSubring K := {
    carrier := {x | ∀ᶠ i in l, x ∈ (v i).ring}
    zero_mem' := Eventually.of_forall fun i => zero_mem _
    one_mem' := Eventually.of_forall fun i => one_mem _
    add_mem' hx hy := Eventually.mono (eventually_and.mpr ⟨hx, hy⟩)
      (fun _ h => add_mem h.1 h.2)
    neg_mem' hx := Eventually.mono hx (fun _ h => neg_mem h)
    mul_mem' hx hy := Eventually.mono (eventually_and.mpr ⟨hx, hy⟩)
      (fun _ h => mul_mem h.1 h.2)
    mem_or_inv_mem' x := Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun i => (v i).ring.mem_or_inv_mem x) }
  have hr (x : k) : algebraMap k K x ∈ R :=
    Eventually.of_forall fun i => (v i).trivial_le x
  obtain ⟨w, hw, he⟩ := LogValuation.exists_of_subring R k hr (enatTrdeg_lt_top k K)
  -- This filter sees both the limit and the approximants.
  let F : Filter (LogValuation K ValueField) := pure w ⊔ map v l
  have hF (x : K) : (∀ᶠ u in F, x ∈ u.ring) ∨ (∀ᶠ u in F, x ∉ u.ring) := by
    simp only [F, eventually_sup, eventually_pure, eventually_map, he]
    by_cases hx : x ∈ R
    · exact .inl ⟨hx, hx⟩
    · exact .inr ⟨hx, Ultrafilter.eventually_not.mpr hx⟩
  refine ⟨w, hw, fun a b ha hb => ?_⟩
  have h := eventually_comparable hF
    (locallyRepresented_of_piecewiseLinear hF ha) (locallyRepresented_of_piecewiseLinear hF hb)
  simp only [F, eventually_sup, eventually_pure, eventually_map, Ultrafilter.eventually_not] at h
  exact h.elim (fun h => iff_of_true h.1 h.2) (fun h => iff_of_false h.1 h.2)

end OAI.AlgebraicGeometry.Resolution.Simultaneous
