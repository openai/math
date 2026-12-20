module

public import OAI.AlgebraicGeometry.Resolution.Graded.HomogeneousGenerators
public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Tilt
public import OAI.AlgebraicGeometry.Resolution.Graded.Presentation
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax
import Mathlib.Tactic.Linarith

/-!
# Families of valuations over a marked algebra

A refined valuation is bounded below by the tilt of a centered valuation and above by the
grading valuation. Their difference, `residualValue`, bounds the centered valuation of the
leading term. On homogeneous generators we compare the maximum of these residual values
with the value of the ideal.

Common maximum formulas and a finite cover by Cartier frames give the degree
bounds for a scalar presentation.
-/

open OAI.RingTheory

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- A family of valuations bounded below by the tilted valuations and above by
the grading. Each marked element retains a gap of at least the boundary depth. -/
structure ValuationFamily (s : MarkedAlgebra k K) where
  valuation : s.CenteredValuation → LogValuation K ValueField
  trivial : ∀ x, (valuation x).Trivial k
  tilt_le : ∀ x {f}, f ∈ s.A → (s.tilt x).value f ≤ (valuation x).value f
  le_weight : ∀ x {f}, f ∈ s.A → (valuation x).value f ≤ s.weight.valuation.value f
  eq_weight_of_depth_zero : ∀ x : s.CenteredValuation, x.depth = 0 → ∀ {f}, f ∈ s.A →
    (valuation x).value f = s.weight.valuation.value f
  mark_gap : ∀ x {f}, f ∈ s.mark → (valuation x).value f - s.weight.valuation.value f ≤ -x.depth

namespace ValuationFamily

variable (c : ValuationFamily s) (x : s.CenteredValuation) {f h : K}

/-- Difference between the refined and grading valuations. -/
def residualValue (f : K) : ValueField :=
  (c.valuation x).value f - s.weight.valuation.value f

lemma residualValue_nonpos (hf : f ∈ s.A) : c.residualValue x f ≤ 0 :=
  sub_nonpos.mpr (c.le_weight x hf)

lemma residualValue_eq_zero (hx : x.depth = 0) (hf : f ∈ s.A) : c.residualValue x f = 0 :=
  sub_eq_zero.mpr (c.eq_weight_of_depth_zero x hx hf)

lemma lead_le_residualValue (hf : f ∈ s.A) :
    x.valuation.value (s.weight.lead f) ≤ c.residualValue x f := by
  rw [residualValue, le_sub_iff_add_le', ← s.tilt_value]
  exact c.tilt_le x hf

lemma le_residualValue (hf : f ∈ s.A) (hh : s.weight.Homogeneous f) :
    x.valuation.value f ≤ c.residualValue x f := by
  have H := c.lead_le_residualValue x hf
  rw [hh.lead_eq] at H
  exact H

lemma residualValue_zero : c.residualValue x 0 = 0 := by simp [residualValue]

lemma residualValue_one : c.residualValue x 1 = 0 := by simp [residualValue]

lemma residualValue_mul (hf : f ≠ 0) (hh : h ≠ 0) :
    c.residualValue x (f * h) = c.residualValue x f + c.residualValue x h := by
  rw [residualValue, residualValue, residualValue, (c.valuation x).value_mul hf hh,
    s.weight.valuation.value_mul hf hh]
  exact add_sub_add_comm _ _ _ _

lemma residualValue_pow (f : K) (n : ℕ) : c.residualValue x (f ^ n) = n • c.residualValue x f := by
  simp [residualValue, smul_sub]

lemma residualValue_div (hf : f ≠ 0) (hh : h ≠ 0) :
    c.residualValue x (f / h) = c.residualValue x f - c.residualValue x h := by
  rw [residualValue, residualValue, residualValue, (c.valuation x).value_div hf hh,
    s.weight.valuation.value_div hf hh]
  exact sub_sub_sub_comm _ _ _ _

lemma residualValue_laurentMonomial {J : Type u} [Fintype J] {z : J → K}
    (hz : ∀ j, z j ≠ 0) (a : J → ℤ) :
    c.residualValue x (laurentMonomial z a) = Cox.dot a (fun j => c.residualValue x (z j)) := by
  rw [residualValue, value_laurentMonomial _ hz,
    value_laurentMonomial _ hz, ← Cox.dot_sub]
  rfl

/-- The residual value is infinitesimal, even on arbitrary rational functions. -/
lemma residualValue_small (f : K) (a : ℝ) (ha : 0 < a) :
    |c.residualValue x f| < algebraMap ℝ ValueField a := by
  by_cases hf : f = 0
  · rw [hf, residualValue_zero, abs_zero]
    exact algebraMap_pos _ ha
  obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective s.A f
  change (p : K) / (q : K) = f at hpq
  rw [← hpq] at hf ⊢
  have hp : (p : K) ≠ 0 := fun h => hf (by rw [h, zero_div])
  have hq : (q : K) ≠ 0 := fun h => hf (by rw [h, div_zero])
  have bd (y : s.A) : -algebraMap ℝ ValueField a < c.residualValue x y :=
    lt_of_lt_of_le (abs_lt.mp (x.infinitesimal _ a ha)).1 (c.lead_le_residualValue x y.property)
  rw [residualValue_div _ _ hp hq, abs_lt]
  constructor
  · apply (bd p).trans_le
    rw [le_sub_iff_add_le]
    exact add_le_of_nonpos_right (c.residualValue_nonpos x q.property)
  · apply (sub_le_sub_right (c.residualValue_nonpos x p.property) (c.residualValue x q)).trans_lt
    rw [zero_sub]
    exact neg_lt.mp (bd q)

lemma value_lt_of_lt (hlt : s.weight.valuation.value f < s.weight.valuation.value h) :
    (c.valuation x).value f < (c.valuation x).value h := by
  obtain ⟨a, ha⟩ := s.weight.value_real f
  obtain ⟨b, hb⟩ := s.weight.value_real h
  rw [← ha, ← hb] at hlt
  have he : 0 < (b - a) / 2 := half_pos (sub_pos.mpr ((algebraMap_strictMono _).lt_iff_lt.mp hlt))
  have hf := (abs_lt.mp (c.residualValue_small x f _ he)).2
  have hh := (abs_lt.mp (c.residualValue_small x h _ he)).1
  rw [residualValue, map_div₀, map_sub, map_ofNat, ha, hb] at hf hh
  linarith only [hf, hh]

lemma valuation_lt_of_lt (hlt : s.weight.valuation f < s.weight.valuation h) :
    (c.valuation x) f < (c.valuation x) h := by
  have hh : h ≠ 0 := s.weight.valuation.ne_bot_iff.mp (bot_lt_of_lt hlt).ne'
  by_cases hf : f = 0
  · rw [hf, (c.valuation x).map_zero]
    exact bot_lt_iff_ne_bot.mpr ((c.valuation x).ne_bot hh)
  rw [s.weight.valuation.eq_value hf, s.weight.valuation.eq_value hh, WithBot.coe_lt_coe] at hlt
  rw [(c.valuation x).eq_value hf, (c.valuation x).eq_value hh, WithBot.coe_lt_coe]
  exact c.value_lt_of_lt x hlt

lemma valuation_lead (f : K) : (c.valuation x) (s.weight.lead f) = (c.valuation x) f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  apply (c.valuation x).map_eq_of_sub_lt
  rw [(c.valuation x).map_sub_swap]
  exact c.valuation_lt_of_lt x (s.weight.sub_lead hf)

lemma value_lead (f : K) : (c.valuation x).value (s.weight.lead f) = (c.valuation x).value f := by
  rw [LogValuation.value, LogValuation.value, c.valuation_lead]

lemma residualValue_lead (f : K) : c.residualValue x (s.weight.lead f) = c.residualValue x f := by
  rw [residualValue, residualValue, value_lead, s.weight.value_lead]

/-- Taking leading parts preserves the value bound on the contributing terms.
On terms of top degree the grading offsets cancel. -/
lemma lead_mem_span {S : Set K} (hf : f ∈ Submodule.span k S)
    (hb : ∀ t ∈ S, c.valuation x t ≤ c.valuation x f) :
    s.weight.lead f ∈ Submodule.span k
      (s.weight.lead '' {t ∈ S | c.residualValue x t ≤ c.residualValue x f}) := by
  have hb' : ∀ t ∈ S, s.weight.valuation t ≤ s.weight.valuation f := by
    intro t ht
    exact le_of_not_gt fun h => (hb t ht).not_gt (c.valuation_lt_of_lt x h)
  apply Submodule.span_mono _ (s.weight.lead_mem_span_tight hf hb')
  apply Set.image_mono
  rintro t ⟨ht, he⟩
  refine ⟨ht, ?_⟩
  by_cases hf0 : f = 0
  · rw [hf0, s.weight.valuation.map_zero, s.weight.valuation.eq_bot_iff] at he
    rw [hf0, he]
  have ht0 : t ≠ 0 := s.weight.valuation.ne_bot_iff.mp (he.symm ▸ s.weight.valuation.ne_bot hf0)
  rw [s.weight.valuation.eq_value ht0, s.weight.valuation.eq_value hf0, WithBot.coe_eq_coe] at he
  have H := hb t ht
  rw [(c.valuation x).eq_value ht0, (c.valuation x).eq_value hf0, WithBot.coe_le_coe] at H
  rw [residualValue, residualValue, he, sub_le_sub_iff_right]
  exact H

end ValuationFamily

namespace ValuationFamily

variable (c : ValuationFamily s)

/-- The original centered valuation and the residual value attain the same
maximum on this generating set. -/
def HasSharedMaximum (b : HomogeneousGenerators s) : Prop :=
  ∀ x, b.max (c.residualValue x) = b.value x

lemma value_le (b : HomogeneousGenerators s) (x : s.CenteredValuation) :
    b.value x ≤ b.max (c.residualValue x) :=
  b.max_le _ fun _ hf =>
    (c.le_residualValue x (b.mem hf) (b.homogeneous hf)).trans (b.le_max _ hf)

lemma mark_shared : c.HasSharedMaximum (HomogeneousGenerators.boundary s) := by
  intro x
  refine le_antisymm ?_ (c.value_le _ _)
  rw [HomogeneousGenerators.value_boundary]
  exact (HomogeneousGenerators.boundary s).max_le _ fun _ hf => c.mark_gap x hf

lemma HasSharedMaximum.value_eq_zero {c : ValuationFamily s} {b : HomogeneousGenerators s}
    (h : c.HasSharedMaximum b)
    (x : s.CenteredValuation) (hx : x.depth = 0) : b.value x = 0 := by
  rw [← h x]
  exact b.max_const _ fun _ hf => c.residualValue_eq_zero x hx (b.mem hf)

/-- Every residual value is expressed as a rational difference of shared maxima. -/
def HasIdealValues (c : ValuationFamily s) : Prop :=
  ∀ f ∈ s.A, ∃ M : ℤ, 0 < M ∧ ∃ b b', c.HasSharedMaximum b ∧ c.HasSharedMaximum b' ∧ ∀ x,
    M • c.residualValue x f = b.value x - b'.value x

/-- A presentation which records the residual values of the given generators exactly. -/
structure CoversGenerators (c : ValuationFamily s) (Z : HomogeneousGenerators s) (P : Presentation s)
    {T : Type u} [Fintype T] (F : P.Frame T) : Prop where
  le_weight : ∀ x j, c.residualValue x (P.coord j) ≤ F.weight x j
  covers : ∀ f ∈ Z.elems, ∃ j, P.coord j = f ∧ ∀ x, c.residualValue x f = F.weight x j

/-- Some finite set of generators forces uniform scalar bounds for all presentations covering it. -/
def AdmitsScalarBounds (c : ValuationFamily s) : Prop :=
  ∃ Z : HomogeneousGenerators s, ∀ (P : Presentation s) {T : Type u} [Fintype T] (F : P.Frame T),
    c.CoversGenerators Z P F → P.ScalarBounds F

end ValuationFamily

/-- A simultaneous extension has common maximum formulas and a finite cover by Cartier frames. -/
structure ValuationFamily.HasFiniteCover (c : ValuationFamily s) : Prop where
  commonMax : ∀ {f}, f ∈ s.A → Simultaneous.CommonMax Set.univ s.parameters
    (fun (h : s.A) (x : s.CenteredValuation) => (s.tilt x).value (h : K))
    (fun (h : s.A) (x : s.CenteredValuation) => (c.valuation x).value (h : K))
    (fun x => (c.valuation x).value f)
  frames : ∃ Z : Set (Simultaneous.CartierFrame s.A), Z.Finite ∧
    ∀ x, ∃ F ∈ Z, F.IsAdaptedPair (s.tilt x) (c.valuation x)

end OAI.AlgebraicGeometry.Resolution.Graded
