module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.EssentialFiniteness
public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Tilt
public import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.Weight.Motion
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.FrameCover
import OAI.AlgebraicGeometry.Resolution.Graded.Weight.BasisShift
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.OrbitTransfer
import OAI.AlgebraicGeometry.Resolution.Simultaneous.Extension
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
import OAI.RingTheory.Dimension.FiniteType
import OAI.RingTheory.LogValuation.AbhyankarExtension
import OAI.RingTheory.LogValuation.GradedPRank

/-!
# A finite cover by frames of the refined valuations

For each centered valuation, subtract its depth in the boundary from the degrees of the
shifts attached to the finite cover. The resulting orbit stays at least this far below
the grading valuation on the boundary generators.

At depth zero the denominator of one frame already attains its degree. Contraction
of every shift in that frame forces the orbit valuation to equal the grading valuation.
Applying simultaneous refinement to these orbits and marking the algebra generators
preserves the grading bounds. We transfer the common maximum formulas and the finite
cover by adapted pairs back to the tilted valuations.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra

open Simultaneous Simultaneous.FormalMotion Simultaneous.CartierFrame

section InitialOrbit

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (s : MarkedAlgebra k K)

private lemma tilt_leOn (x : s.CenteredValuation) : (s.tilt x).LeOn s.A s.weight.valuation :=
  fun _ hf => s.tilt_le x hf

-- Gap with respect to grading on boundary marks.
private lemma mark_gap {ι : Type u} {σ : ι → FormalMotion s.A} {c : ι → ValueField}
    (hc : ∀ i, (σ i).Contracts s.weight.valuation (c i))
    {x : s.CenteredValuation} {m : LogValuation K ValueField}
    (ho : IsOrbit σ (s.tilt x) (fun i => c i - x.depth) m)
    (f : K) (hf : f ∈ s.mark) :
    m.value f - s.weight.valuation.value f ≤ -x.depth := by
  have hf0 := s.mark_ne_zero hf
  rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le,
    ← WithBot.coe_le_coe, WithBot.coe_add, ← m.eq_value hf0, ← s.weight.valuation.eq_value hf0]
  obtain ⟨w, hw⟩ := (ho (s.mark_mem hf)).exists_eq
  rw [← hw]
  by_cases h : w = .nil
  · rw [h, Word.weightedValue_nil, s.tilt_apply, (s.mark_homogeneous hf).lead_eq,
      x.valuation.eq_value hf0,
      add_assoc, ← WithBot.coe_add]
    exact add_le_of_nonpos_right (WithBot.coe_le_coe.mpr
      (le_neg_iff_add_nonpos_right.mp (x.le_neg_depth hf)))
  · have hd : x.depth ≤ w.degree • x.depth := by
      simpa only [one_smul] using nsmul_le_nsmul_left x.depth_nonneg
        (show 1 ≤ w.degree from w.degree_pos.mpr h)
    refine (add_le_add le_rfl (WithBot.coe_le_coe.mpr hd)).trans ?_
    rw [Word.weightedValue_sub_const_add]
    exact (w.weightedValue_mono_valuation σ c (s.tilt_leOn x) (s.mark_mem hf)).trans
      (w.weightedValue_le_of_contracts hc f)

/-! ## Shift degree and rigidity -/

local notation "N" => 2 * ringChar k

private def shiftDegree (F : CartierFrame s.A) (i : Fin (enatTrdeg k K).toNat) : ValueField :=
  s.weight.valuation.value (F.coord i) - s.weight.valuation.value (F.denominator ^ N)

variable [Fact (ringChar k).Prime]

private lemma shiftDegree_eq (F : CartierFrame s.A) (i : Fin (enatTrdeg k K).toNat) :
    s.weight.valuation (F.denominator ^ N) + ↑(s.shiftDegree F i) =
      s.weight.valuation (F.coord i) := by
  rw [shiftDegree, s.weight.valuation.eq_value (pow_ne_zero _ F.denominator_ne_zero),
    s.weight.valuation.eq_value (F.coord_ne_zero i),
    ← WithBot.coe_add, add_sub_cancel]

variable [CharP K (ringChar k)] [PerfectField k] [Algebra.EssFiniteType k K]

private lemma rigid (F : CartierFrame s.A)
    {m : LogValuation K ValueField} (hm : m.LeOn s.A s.weight.valuation)
    (hd : m F.denominator = s.weight.valuation F.denominator)
    (hc : ∀ i, (F.shift i).Contracts m (s.shiftDegree F i)) :
    m = s.weight.valuation := by
  -- All coordinates are pinched. Since m contracts the shifts
  -- at the full shift degrees, the frame is orthogonal for m.
  have he (i) : m (F.denominator ^ N) + ↑(s.shiftDegree F i) = s.weight.valuation (F.coord i) := by
    rw [m.map_pow, hd, ← s.weight.valuation.map_pow, s.shiftDegree_eq]
  have hx (i) : m (F.coord i) = s.weight.valuation (F.coord i) :=
    (hm (F.coord_mem i)).antisymm ((he i).ge.trans ((hc i).shift_le (F.isShift i)))
  have hg : m.OrthogonalPMonomials (ringChar k) F.coord := by
    apply (logVolumeBound_zero_iff F.basis).mp
    have hb (i) : m (F.coord i) ≤ m (F.denominator ^ N) + ↑(s.shiftDegree F i + 0) := by
      rw [add_zero, he, hx]
    simpa using logVolumeBound_of_shift F.basis F.isShift hc hb
  -- Thus the pinched symbols capture the dimension.
  have := hm.trivial_iff.mpr inferInstance
  refine m.eq_of_independent_symbols_on s.A s.weight.valuation (fun _ hf => hm hf) F.coord_mem hx
    (hg.algebraicIndependent k F.coord_ne_zero) ?_
  simpa [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne] using s.weight.valuation.enatTrdeg_graded_le k

/-! ## Alphabet and orbit -/

/-- Shifts in a homogeneous Cartier frame define a finite orbit between the tilted
and grading valuations. Away from the boundary this orbit equals the grading valuation. -/
private theorem exists_graded_orbit :
    ∃ (ι : Type u) (_ : Finite ι) (σ : ι → FormalMotion s.A) (c : ι → ValueField)
      (m : s.CenteredValuation → LogValuation K ValueField),
      (∀ i, ∃ f, c i = s.weight.valuation.value f) ∧
      (∀ i, (σ i).IsAlgebraic) ∧
      (∀ i, s.weight.GradedMotion (σ i) (c i)) ∧
      OrbitOn Set.univ σ s.tilt (fun x i => c i - x.depth) m ∧
      (∀ x, (m x).LeOn s.A s.weight.valuation) ∧
      (∀ x : s.CenteredValuation, x.depth = 0 → m x = s.weight.valuation) ∧
      ∀ x, ∀ f ∈ s.mark, (m x).value f - s.weight.valuation.value f ≤ -x.depth := by
  obtain ⟨S, hS, hcover⟩ := s.exists_frame_cover_off_boundary
  let ι := S × Fin (enatTrdeg k K).toNat
  let σ (i : ι) := i.1.val.shift i.2
  let c (i : ι) := s.shiftDegree i.1.val i.2
  have hg (i) : s.weight.GradedMotion (σ i) (c i) :=
    s.weight.gradedMotion_of_shift i.1.val.basis (hS _ i.1.prop).1
      ((hS _ i.1.prop).2.1.pow _) (i.1.val.isShift i.2)
  have hc (i) : (σ i).Contracts s.weight.valuation (c i) :=
    contracts_shift_of_orthogonalPMonomials i.1.val.basis (hS _ i.1.prop).2.2
      (i.1.val.isShift i.2) (s.shiftDegree_eq _ _).le

  -- Graded cutoff supplies the uniform orbit.
  let cost (x : s.CenteredValuation) i := c i - x.depth
  let m x := orbit σ (s.tilt x) (cost x)
  have hm : OrbitOn Set.univ σ s.tilt cost m := by
    apply orbitOn_of_cutoff
    intro f hf
    obtain ⟨d, hd⟩ := s.weight.word_cutoff hg f hf
    exact ⟨d, fun x _ => hd _ (s.tilt_leOn x) x.depth x.depth_nonneg⟩
  have ho (x) := hm.isOrbit (Set.mem_univ x)
  have hle (x) : (m x).LeOn s.A s.weight.valuation :=
    (ho x).least (s.tilt_leOn x) (fun i => (hc i).mono (sub_le_self _ x.depth_nonneg))

  have hp (i) : (σ i).IsAlgebraic :=
    (σ i).isAlgebraic_of_cutoff i.1.val.basis (i.1.val.isShift i.2).taylor_eq_zero_of_one_lt
  refine ⟨ι, inferInstance, σ, c, m, ?_, hp, hg, hm,
    hle, ?_, fun x => s.mark_gap hc (ho x)⟩
  · rintro ⟨⟨F, _⟩, i⟩
    exact ⟨F.coord i / (F.denominator ^ N),
      (s.weight.valuation.value_div (F.coord_ne_zero i) (pow_ne_zero _ F.denominator_ne_zero)).symm⟩
  · intro x hx
    obtain ⟨F, hF, hd⟩ := hcover x hx
    apply s.rigid F (hle x) ((ho x).leOn.sandwich (hle x) F.denominator_mem hd).2
    intro i
    simpa only [cost, hx, sub_zero] using (ho x).contracts (⟨F, hF⟩, i)

end InitialOrbit

/-! ## Simultaneous refinement of the tilted valuations -/

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [PerfectField k] [Fact (ringChar k).Prime] [CharP K (ringChar k)]
  [Algebra.EssFiniteType k K]

/-- The grading-compatible valuation family with common-max formulas and frames. -/
public theorem exists_finite_frame_cover (s : MarkedAlgebra k K) :
    ∃ c : ValuationFamily s, c.HasFiniteCover := by
  obtain ⟨ι, hfin, σ, shiftDegree, m, degrees, poly, graded, orb, upper, zero, mark⟩ :=
    s.exists_graded_orbit
  have triv (x) := (upper x).trivial_iff.mpr inferInstance
  -- Marking the homogeneous generators preserves the bound by degree.
  have pin (x) (v) (hv : (m x).LeOn s.A v)
      (he : Set.EqOn (m x) v s.generators) : v.LeOn s.A s.weight.valuation := by
    intro f hf
    apply s.le_weight _ (hv.trivial (triv x)) _ hf
    intro t ht
    rw [← he ht]
    exact upper x (s.generator_mem ht)
  let b : Simultaneous.ExtensionData s.A ι s.CenteredValuation :=
    { valuation := m
      marks := s.generators
      letters := σ
      cost := fun x i => shiftDegree i - x.depth
      trivial := triv
      marks_finite := s.generators.finite_toSet
      marks_sub := fun _ h => s.generator_mem h
      contracts := fun x => (orb.isOrbit (Set.mem_univ x)).contracts
      algebraic := poly
      cutoff := by
        intro i n f hf
        obtain ⟨N, hN⟩ := (graded i).coefficient_cutoff f hf
        exact ⟨N, fun x _ v hv he j _ => hN v (pin x v hv he) x.depth x.depth_nonneg j⟩ }

  obtain ⟨g, sol, Z, finite, frames⟩ := Simultaneous.exists_refinement b
  have le (x) : (m x).LeOn s.A (g x) := sol.leOn x
  have exact_gen (x) : Set.EqOn (m x) (g x) s.generators := sol.eqOn_marks x
  have upper' (x) := pin x _ (le x) (exact_gen x)
  let c : ValuationFamily s :=
    { valuation := g
      trivial := sol.trivial
      tilt_le := by
        intro x f hf
        exact ((orb.leOn (Set.mem_univ x)).value_le hf).trans ((le x).value_le hf)
      le_weight := fun x {_} hf => (upper' x).value_le hf
      eq_weight_of_depth_zero := by
        intro x hx f hf
        apply ((upper' x).value_le hf).antisymm
        rw [← zero x hx]
        exact (le x).value_le hf
      mark_gap := by
        intro x f hf
        have he := exact_gen x (s.mark_subset hf)
        rw [(m x).eq_value (s.mark_ne_zero hf), (g x).eq_value (s.mark_ne_zero hf),
          WithBot.coe_eq_coe] at he
        rw [← he]
        exact mark x f hf }

  refine ⟨c, ?_, ?_⟩
  · intro f hf
    -- The common maximum formula uses orbits in its entries and costs as parameters.
    -- Re-express using tilted entries and the original parameters.
    have cost (i) : CommonMax Set.univ s.parameters (entries s.A s.tilt) (entries s.A g)
        (fun x => shiftDegree i - x.depth) := by
      obtain ⟨a, ha⟩ := degrees i
      rw [ha]
      exact (TropicalBounds.param (s.weight_mem_parameters a)).sub
        (TropicalBounds.param s.depth_mem_parameters)
    apply (sol.commonMax ⟨f, hf⟩).rebase
    · rintro p ⟨i, rfl⟩
      exact cost i
    · exact orb.tropicalBounds cost (fun x _ => sol.contracts x)
  · obtain ⟨Z', hZ', hall⟩ := CartierFrame.exists_finite_adaptedPairs_of_orbitOn orb
      (fun x _ => le x) (fun x _ => sol.contracts x)
      ⟨Z, finite, fun x _ => frames x⟩
    exact ⟨Z', hZ', fun x => hall x (Set.mem_univ _)⟩

end OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra
