module

public import Mathlib.FieldTheory.Perfect
public import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic
import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.CartierExpansion
import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.IdealValues

/-!
# A scalar presentation from shared maxima

Express the residual values of finitely many chosen elements as rational differences
of shared maxima. Clear denominators to obtain integral characters. Use three kinds of
coordinates in the presentation.

* Algebra generators have weight zero.
* The chosen elements have weight equal to their residual value.
* Auxiliary ideal generators have weight equal to the maximum on their list.

Each list attains its maximum at every centered valuation, providing the anchors for the
Cox frame. The finite frame cover supplies Cartier expansions for the resulting tuple.
-/

open OAI.RingTheory

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily

open Cox

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}
  (c : ValuationFamily s)

/-- Clear denominators in the expressions for the chosen residual values. -/
private lemma exists_common_denominator (hb : c.HasIdealValues) (Z : HomogeneousGenerators s) :
    ∃ (T : Type u) (_ : Fintype T) (t₀ : T) (b : T → HomogeneousGenerators s)
      (N : ℤ) (d : Z.elems → T → ℤ),
      b t₀ = HomogeneousGenerators.boundary s ∧ (∀ t, c.HasSharedMaximum (b t)) ∧ 0 < N ∧
        ∀ x z, dot (d z) (fun t => -(b t).value x) = N • c.residualValue x z := by
  choose M hM ideals using fun z : Z.elems => hb z (Z.mem z.property)
  choose bp bm hp hm eq using ideals
  let T := Option (Z.elems ⊕ Z.elems)
  let b (t : T) := t.elim (HomogeneousGenerators.boundary s) (Sum.elim bp bm)
  let N := ∏ z, M z
  have dvd (z : Z.elems) : M z ∣ N := Finset.dvd_prod_of_mem M (Finset.mem_univ z)
  choose a ha using dvd
  let d (z : Z.elems) : T → ℤ :=
    a z • (unit (some (.inr z)) - unit (some (.inl z)))
  refine ⟨T, inferInstance, none, b, N, d, rfl, ?_, Finset.prod_pos (fun z _ => hM z), ?_⟩
  · rintro (_ | z | z)
    · exact c.mark_shared
    · exact hp z
    · exact hm z
  · intro x z
    unfold d
    rw [smul_dot, sub_dot, unit_dot, unit_dot, neg_sub_neg]
    rw [ha z, mul_comm, mul_smul, eq]
    rfl

/-- Residual values written as differences of ideal values give radii and integral
degrees. The homogeneous generators of the ideals provide anchors. -/
public theorem exists_anchored_presentation_of_idealValues (hb : c.HasIdealValues)
    (hl : c.AdmitsScalarBounds) :
    ∃ P : Presentation s, P.AdmitsAnchoredFrame := by
  obtain ⟨Z, hZ⟩ := hl
  obtain ⟨T, _, t₀, b, N, d, mark, shared, hN, hd⟩ := exists_common_denominator c hb Z
  -- Radii and weights.
  let radius (x : s.CenteredValuation) (t : T) := -(b t).value x / (N : ValueField)
  let e (t : T) := (-N) • unit t
  have hN' : 0 < (N : ValueField) := Int.cast_pos.mpr hN
  have scale (x : s.CenteredValuation) : N • radius x = fun t => -(b t).value x := by
    funext t
    rw [Pi.smul_apply, zsmul_eq_mul]
    exact mul_div_cancel₀ _ hN'.ne'
  have eq_weight (x : s.CenteredValuation) (z : Z.elems) : c.residualValue x z = dot (d z) (radius x) := by
    rw [← zsmul_right_inj hN.ne', ← dot_smul, scale, hd]
  have weight (x : s.CenteredValuation) (t : T) : (b t).value x = dot (e t) (radius x) := by
    unfold e
    rw [smul_dot, neg_smul, ← dot_smul, scale, unit_dot, neg_neg]
  -- Slots and their degrees.
  let J := s.generators ⊕ Z.elems ⊕ (Σ t, (b t).elems)
  let slot (t : T) (f : (b t).elems) : J := .inr (.inr ⟨t, f⟩)
  let coord : J → K := Sum.elim Subtype.val (Sum.elim Subtype.val (fun p => p.2))
  let degree : J → T → ℤ := Sum.elim 0 (Sum.elim d (fun p => e p.1))
  have hcoord : ∀ j, coord j ≠ 0 ∧ coord j ∈ s.A ∧ s.weight.Homogeneous (coord j) ∧
      ∀ x, c.residualValue x (coord j) ≤ dot (degree j) (radius x) := by
    rintro (⟨g, hg⟩ | z | ⟨t, f, hf⟩)
    · exact ⟨s.generator_ne_zero hg, s.generator_mem hg, s.generator_homogeneous hg, fun x =>
        (c.residualValue_nonpos x (s.generator_mem hg)).trans_eq (zero_dot (radius x)).symm⟩
    · exact ⟨Z.ne_zero z.property, Z.mem z.property, Z.homogeneous z.property, fun x => (eq_weight x z).le⟩
    · exact ⟨(b t).ne_zero hf, (b t).mem hf, (b t).homogeneous hf, fun x =>
        ((b t).le_max (c.residualValue x) hf).trans_eq ((shared t x).trans (weight x t))⟩
  -- Presentation.
  let P : Presentation s :=
    { Index := J
      coord := coord
      coord_ne_zero := fun j => (hcoord j).1
      coord_mem := fun j => (hcoord j).2.1
      coord_homogeneous := fun j => (hcoord j).2.2.1
      base := Set.range Sum.inl
      mark := Set.range (slot t₀)
      image_base := by rw [← Set.range_comp]; exact Subtype.range_val
      image_mark := by
        rw [← Set.range_comp]
        refine Eq.trans (b := ((b t₀).elems : Set K)) Subtype.range_val ?_
        rw [mark]
        rfl }
  let F : P.Frame T := ⟨degree, radius⟩
  have complete : c.CoversGenerators Z P F :=
    { le_weight := fun x j => (hcoord j).2.2.2 x
      covers := fun f hf => ⟨.inr (.inl ⟨f, hf⟩), rfl, fun x => eq_weight x ⟨f, hf⟩⟩ }
  have active (x : s.CenteredValuation) (t : T) :
      ∃ j ∈ Set.range (slot t), P.value x j = F.weight x j := by
    obtain ⟨f, hf, eq⟩ := (b t).exists_eq_max x.valuation.value
    exact ⟨_, ⟨⟨f, hf⟩, rfl⟩, eq.trans (weight x t)⟩
  refine ⟨P, T, inferInstance, F, ?_, hZ P F complete, ?_⟩
  · have he : e t₀ ≤ 0 := by
      unfold e
      rw [neg_smul, neg_nonpos]
      exact zsmul_nonneg (unit_nonneg t₀) hN.le
    refine {
      bounds := {
        radius_nonneg := fun x t => div_nonneg (neg_nonneg.mpr ((b t).value_nonpos x)) hN'.le
        le_weight := fun x j =>
          (c.le_residualValue x (P.coord_mem j) (P.coord_homogeneous j)).trans
            (complete.le_weight x j)
      }
      base_zero := by rintro _ ⟨g, rfl⟩; rfl
      marked := ⟨e t₀, he, by rintro _ ⟨f, rfl⟩; rfl⟩
      exists_active := fun x => active x t₀
      outside := ?_
    }
    intro x hx
    funext t
    change -(b t).value x / (N : ValueField) = 0
    rw [(shared t).value_eq_zero x hx, neg_zero, zero_div]
  · refine ⟨N, hN, fun x t => ?_⟩
    obtain ⟨_, ⟨f, rfl⟩, eq⟩ := active x t
    exact ⟨slot t f, rfl, eq⟩

/-- A finite frame cover yields a presentation with scalar bounds. -/
public theorem exists_anchored_presentation [PerfectField k] [Fact (ringChar k).Prime]
    (hc : c.HasFiniteCover) : ∃ P : Presentation s, P.AdmitsAnchoredFrame :=
  c.exists_anchored_presentation_of_idealValues (c.hasIdealValues_of_commonMax hc.commonMax)
    (c.admitsScalarBounds_of_frames hc.frames)

end OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily
