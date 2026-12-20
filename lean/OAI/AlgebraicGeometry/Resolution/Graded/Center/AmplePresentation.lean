module

public import OAI.AlgebraicGeometry.Resolution.Graded.Center.CharacterLift
public import OAI.AlgebraicGeometry.Resolution.Graded.Presentation
import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Refinement

/-!
# Ample presentations and homogeneous Cartier expansions

After subdividing the Cox frame, adjoin a copy of the constant function one for each
basis character. This converts the componentwise inequality on each Laurent exponent
to equality of characters.
Here we also establish the basic valuation estimates leading to the construction of a center
from ample-character monomials.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

noncomputable section

open Cox

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A homogeneous presentation with a common negative degree admitting an ample monomial
at every centered valuation. The Cartier bounds used to prove regularity depend on the
coefficient field and are imposed separately. -/
structure AmplePresentation (s : MarkedAlgebra k K) where
  presentation : Presentation s
  Axis : Type u
  [finite : Fintype Axis]
  frame : presentation.Frame Axis
  compatible : presentation.Compatible frame
  ampleDegree : Axis → ℤ
  degree_neg : ∀ t, ampleDegree t < 0
  monomial (x : s.CenteredValuation) : frame.AmpleMonomial presentation.value x ampleDegree

namespace AmplePresentation

attribute [instance] finite

variable {s : MarkedAlgebra k K} (c : AmplePresentation s)

/-- Refining the Cox frame makes the Laurent degree bounds componentwise while
preserving active entries. A common ample degree supplies monomials at every center. -/
theorem exists_of_anchored {P : Presentation s} (h : P.AdmitsAnchoredFrame) :
    ∃ c : AmplePresentation s, c.presentation.VectorBounds c.frame := by
  obtain ⟨T, _, F, hv, ⟨D, hD, hcert⟩, ha⟩ := h
  -- Move one exponent of a certificate to the left of a comparison.
  let D' := Set.image2 (fun j a => unit j - a) Set.univ D
  have hD' : D'.Finite := Set.finite_univ.image2 _ hD
  obtain ⟨T', _, G, hb, hr, hu, hgc⟩ :=
    Cox.Frame.exists_ample_refinement P.value F hv.bounds ha D' hD'
  -- Active entries remain active.
  have stays {x : s.CenteredValuation} {j : P.Index} (hj : P.value x j =
    F.weight x j) : P.value x j = G.weight x j :=
    (hb.le_weight x j).antisymm ((hr.weight_le x j).trans_eq hj.symm)
  obtain ⟨θ, hθ, hc⟩ := hgc
  refine ⟨{ presentation := P, Axis := T', frame := G, compatible := ?_,
            ampleDegree := θ, degree_neg := hθ, monomial := fun x => (hc x).some }, ?_⟩
  · refine {
      bounds := hb
      base_zero := fun i hi => hr.degree_zero i (hv.base_zero i hi)
      marked := ?_
      exists_active := ?_
      outside := fun x hx => hr.radius_zero x (hv.outside x hx)
    }
    · obtain ⟨b, hlo, he⟩ := hv.marked
      obtain ⟨j, hj⟩ := P.mark_nonempty
      exact ⟨G.degree j, hr.degree_nonpos j ((he j hj).trans_le hlo),
        fun i hi => hr.degree_eq i j ((he i hi).trans (he j hj).symm)⟩
    · intro x
      obtain ⟨j, hj, eq⟩ := hv.exists_active x
      exact ⟨j, hj, stays eq⟩
  · intro x
    obtain ⟨Y, hY, hc⟩ := hcert x
    refine ⟨Y, hY, fun j => ?_⟩
    refine Submodule.span_mono (Set.image_mono ?_) (hc j)
    rintro a ⟨hn, hp, hm, hw⟩
    refine ⟨fun i hi => hn i (mt stays hi), hp, fun t ht => ?_⟩
    -- This comparison has at most a single positive occurrence in inactive slots.
    have he : F.AdmissibleComparison P.value x (unit j - a) :=
      ⟨j, fun i hi => sub_le_self _ (hn i hi)⟩
    have hm' : unit j - a ∈ D' := ⟨j, Set.mem_univ j, a, hm, rfl⟩
    have hw' : 0 ≤ dot (unit j - a) (F.weight x) := by
      rwa [sub_dot, unit_dot, sub_nonneg]
    have le := hu x _ hm' he hw' t ht
    rwa [sub_dot, unit_dot, Pi.sub_apply, sub_nonneg] at le

abbrev Index := c.presentation.Index ⊕ c.Axis

/-- Extend the tuple by a copy of the unit of each basis character. -/
def coordinates : Coordinates K c.Index c.Axis where
  coord := Sum.elim c.presentation.coord 1
  ne_zero i := by
    cases i with
    | inl j => exact c.presentation.coord_ne_zero j
    | inr t => exact one_ne_zero
  degree := c.frame.character

def active (x : s.CenteredValuation) : Set c.Index := c.frame.active c.presentation.value x

def characterLift (x : s.CenteredValuation) : c.coordinates.CharacterLift (c.active x) where
  basisLift := (c.monomial x).lift
  supported := (c.monomial x).lift_supported
  weight_basisLift := (c.monomial x).lift_degree

def pivot (x : s.CenteredValuation) := (c.monomial x).pivot

lemma pivot_nonneg (x : s.CenteredValuation) : 0 ≤ c.pivot x := (c.monomial x).pivot_nonneg

lemma pivot_supported (x : s.CenteredValuation) : SupportedOn (c.pivot x) (c.active x) :=
  (c.monomial x).pivot_supported

lemma pivot_weight (x : s.CenteredValuation) : c.coordinates.weight (c.pivot x) = c.ampleDegree :=
  (c.monomial x).pivot_degree

lemma shift_nonneg (x : s.CenteredValuation) (i : c.Index) :
    0 ≤ c.pivot x + (c.characterLift x).exponent i :=
  (c.monomial x).shifted_nonneg i

/-! ### Ring membership -/

lemma monomial_mem {a : c.Index → ℤ} (ha : 0 ≤ a) : c.coordinates.monomial a ∈ s.A := by
  refine prod_mem fun i _ => zpow_mem_of_nonneg ?_ (ha i)
  cases i with
  | inl j => exact c.presentation.coord_mem j
  | inr t => exact s.A.one_mem

lemma monomial_homogeneous (a : c.Index → ℤ) : s.weight.Homogeneous (c.coordinates.monomial a) := by
  refine s.weight.homogeneous_prod fun i _ => Weight.Homogeneous.zpow ?_ _
  cases i with
  | inl j => exact c.presentation.coord_homogeneous j
  | inr t => exact s.weight.homogeneous_one

lemma algebra_le_of_invariant_mem (x : s.CenteredValuation) {U : Subalgebra k K}
    (h : ∀ a, Admissible a (c.active x) → c.coordinates.weight a = 0 →
      c.coordinates.monomial a ∈ U) :
    s.A ≤ U := by
  rw [← s.adjoin_generators, Algebra.adjoin_le_iff, ← c.presentation.image_base]
  rintro _ ⟨j, hj, rfl⟩
  change c.coordinates.coord (.inl j) ∈ U
  rw [← Coordinates.monomial_unit]
  apply h _ (fun i _ => unit_nonneg _ i)
  rw [Coordinates.weight_unit]
  exact c.compatible.base_zero j hj

/-! ### Values -/

/-- Dot inequality when negative entries occur only on an equality set. -/
private lemma dot_pair {I : Type u} [Fintype I] {a : I → ℤ} {v w : I → ValueField} {S : Set I}
    (hle : v ≤ w) (he : ∀ i, i ∈ S ↔ v i = w i) (ha : Admissible a S) :
    dot a v ≤ dot a w ∧ (dot a v = dot a w ↔ SupportedOn a S) := by
  have h (i : I) (_ : i ∈ Finset.univ) : a i • v i ≤ a i • w i := by
    by_cases hi : i ∈ S
    · rw [(he i).mp hi]
    · exact zsmul_le_zsmul_right (ha i hi) (hle i)
  refine ⟨Finset.sum_le_sum h, fun heq i hi => ?_, fun hs => ?_⟩
  · by_contra hne
    have hi' := (Finset.sum_eq_sum_iff_of_le h).mp heq i (Finset.mem_univ i)
    exact hi ((he i).mpr (smul_right_injective _ hne hi'))
  · refine dot_congr fun i hi => (he i).mp ?_
    by_contra hni
    exact hi (hs i hni)

private lemma value_monomial_pair {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) ≤ dot (c.coordinates.weight a) (c.frame.radius x) ∧
    (x.valuation.value (c.coordinates.monomial a) =
      dot (c.coordinates.weight a) (c.frame.radius x) ↔ SupportedOn a (c.active x)) := by
  have hv : (fun i => x.valuation.value (c.coordinates.coord i)) =
    Sum.elim (c.presentation.value x) 0 := by
    funext i
    cases i with
    | inl j => rfl
    | inr t => exact x.valuation.value_one
  rw [Coordinates.monomial, value_laurentMonomial x.valuation c.coordinates.ne_zero,
    hv, Coordinates.weight, dot_assoc]
  exact dot_pair (c.compatible.bounds.le_dot x) (fun i => c.frame.mem_active) ha

lemma value_monomial_le {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) ≤
      dot (c.coordinates.weight a) (c.frame.radius x) :=
  (c.value_monomial_pair ha).1

lemma value_monomial_eq_iff {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) =
      dot (c.coordinates.weight a) (c.frame.radius x) ↔ SupportedOn a (c.active x) :=
  (c.value_monomial_pair ha).2

lemma dot_zero_iff (x : s.CenteredValuation) :
    dot c.ampleDegree (c.frame.radius x) = 0 ↔ x.depth = 0 := by
  constructor
  · intro h
    apply (c.compatible.radius_eq_zero_iff x).mp
    have hnonpos (t) (_ : t ∈ Finset.univ) : c.ampleDegree t • c.frame.radius x t ≤ 0 :=
      smul_nonpos_of_nonpos_of_nonneg (c.degree_neg t).le (c.compatible.bounds.radius_nonneg x t)
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp h
    funext t
    exact (smul_eq_zero.mp (hzero t (Finset.mem_univ _))).resolve_left (c.degree_neg t).ne
  · intro h
    rw [c.compatible.outside x h, Cox.dot_zero]

/-! ### Extending to exact character -/

lemma weight_elim (a : c.presentation.Index → ℤ) (b : c.Axis → ℤ) :
    c.coordinates.weight (Sum.elim a b) = dot a c.frame.degree + b := by
  rw [Coordinates.weight, dot_sum_type]
  exact congrArg (dot a c.frame.degree + ·) (dot_units b)

lemma monomial_elim (a : c.presentation.Index → ℤ) (b : c.Axis → ℤ) :
    c.coordinates.monomial (Sum.elim a b) = laurentMonomial c.presentation.coord a := by
  rw [Coordinates.monomial, laurentMonomial, Fintype.prod_sum_type]
  simp only [coordinates, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, one_zpow, Finset.prod_const_one, mul_one]
  rfl

/-- The auxiliary exponents correct any discrepancy between the target and actual character;
on inactive auxiliary coordinates those exponents must be nonnegative, precisely as supplied by
the componentwise degree bounds. -/
lemma exists_cartierExpansion_of_degree_le {E : Type*} [Field E] [Algebra E K]
    {x : s.CenteredValuation} {p n : ℕ} {Y : Set c.presentation.Index} (hY : Y.ncard ≤ n)
    (hspan : ∀ j, c.presentation.coord j ∈
      Submodule.span E (laurentMonomial c.presentation.coord '' {a |
        (∀ i, c.presentation.value x i ≠ c.frame.weight x i → 0 ≤ a i) ∧
        (∀ i ∉ Y, (p : ℤ) ∣ a i) ∧
        ∀ t, c.frame.radius x t ≠ 0 → dot a c.frame.degree t ≤ c.frame.degree j t})) :
    ∃ P : Set c.Index, (∀ t, Sum.inr t ∈ P) ∧ P.ncard ≤ n + Fintype.card c.Axis ∧
      c.coordinates.CartierExpansion E p (c.active x) P := by
  let P : Set c.Index := Sum.inl '' Y ∪ Sum.inr '' Set.univ
  have hr (t) : Sum.inr t ∈ P := Or.inr ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨P, hr, ?_, ?_⟩
  · refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    exact Nat.add_le_add_right hY _
  · rintro (j | t)
    · refine Submodule.span_mono ?_ (hspan j)
      rintro _ ⟨a, ⟨ha, hp, hw⟩, rfl⟩
      refine ⟨Sum.elim a (c.frame.degree j - dot a c.frame.degree), ?_, ?_, ?_,
        (c.monomial_elim ..).symm⟩
      · rintro (i | t) hi
        · exact ha i hi
        · exact sub_nonneg.mpr (hw t hi)
      · rw [weight_elim, add_sub_cancel]
        rfl
      · rintro (i | t) hi
        · exact hp i (fun h => hi (Or.inl ⟨i, h, rfl⟩))
        · exact (hi (hr t)).elim
    · refine Submodule.subset_span
        ⟨unit _, fun _ _ => unit_nonneg _ _, c.coordinates.weight_unit _, ?_,
          (c.coordinates.monomial_unit _).symm⟩
      intro i hi
      have hne : i ≠ Sum.inr t := fun h => hi (h.symm ▸ hr t)
      rw [unit_of_ne hne]
      exact dvd_zero _

lemma exists_cartierExpansion (h : c.presentation.VectorBounds c.frame)
    (x : s.CenteredValuation) :
    ∃ P : Set c.Index, (∀ t, Sum.inr t ∈ P) ∧
      P.ncard ≤ (enatTrdeg k K).toNat + Fintype.card c.Axis ∧
      c.coordinates.CartierExpansion k (ringChar k) (c.active x) P := by
  obtain ⟨Y, hY, hspan⟩ := h x
  exact c.exists_cartierExpansion_of_degree_le hY hspan

end AmplePresentation

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
