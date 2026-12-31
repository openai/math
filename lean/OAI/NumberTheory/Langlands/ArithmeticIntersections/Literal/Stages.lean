module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.SheetAPI
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Field stage helpers

Use `stages_mem` for each algebraic scalar, `stages_poly` for all coefficients
of a fixed polynomial at once, `stages_closed` for completeness of the subfield.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]
open Polynomial

lemma stageImage_le (E : IntermediateField ℚ_[p] (QpBar p)) :
    stageImage E ≤ algField p := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

@[simp] lemma mem_stageImage (E : IntermediateField ℚ_[p] (QpBar p)) (x : QpBar p) :
    algebraMap (QpBar p) (Cp p) x ∈ stageImage E ↔ x ∈ E := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  rwa [← (algebraMap (QpBar p) (Cp p)).injective he]

instance : (stages p).NeBot := by unfold stages; infer_instance

lemma stages_mem {x : Cp p} (hx : x ∈ algField p) : ∀ᶠ E in stages p, x ∈ E := by
  obtain ⟨x, rfl⟩ := hx
  simpa [stages] using OC.stages_eventually_mem p x

lemma stages_le : ∀ᶠ E in stages p, E ≤ algField p :=
  eventually_map.mpr (.of_forall stageImage_le)

lemma stages_closed : ∀ᶠ E : Subfield (Cp p) in stages p, IsClosed (E : Set (Cp p)) := by
  rw [stages, eventually_map]
  filter_upwards [OC.stages_eventually_finite p] with E hE
  let f (x : E) := algebraMap (QpBar p) (Cp p) x.val
  have := FiniteDimensional.complete ℚ_[p] E
  have i : Isometry f := fun x y => algebraMap_isometry _ _ x.val y.val
  have eq : (stageImage E : Set (Cp p)) = Set.range f := by
    ext
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
  rw [eq]
  exact i.isClosedEmbedding.isClosed_range

lemma dense_alg : Dense (algField p : Set (Cp p)) := Cp.denseRange p

lemma exists_alg (x : Cp p) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ algField p, dist x y < ε :=
  Metric.mem_closure_iff.mp (dense_alg x) ε hε

lemma alg_of_root {P : (Cp p)[X]} (hp : ∀ i, P.coeff i ∈ algField p) (h : P ≠ 0)
    {x : Cp p} (hx : P.eval x = 0) : x ∈ algField p := by
  have hl : P ∈ lifts (algebraMap (QpBar p) (Cp p)) := (lifts_iff_coeff_lifts P).mpr hp
  obtain ⟨Q, rfl⟩ := hl
  change (Polynomial.map _ Q).IsRoot x at hx
  exact (IsAlgClosed.splits Q).mem_range_of_isRoot (by rintro rfl; exact h (map_zero _)) hx

lemma eventually_coeff {R : Type*} [Semiring R] {ι : Type*} {l : Filter ι}
    {q : ι → R → Prop} {P : R[X]}
    (h0 : ∀ a, q a 0) (h : ∀ i, ∀ᶠ a in l, q a (P.coeff i)) :
    ∀ᶠ a in l, ∀ i, q a (P.coeff i) := by
  have hs : ∀ᶠ a in l, ∀ i ∈ P.support, q a (P.coeff i) :=
    (eventually_all_finset _).mpr (fun i _ => h i)
  filter_upwards [hs] with a ha i
  by_cases h : P.coeff i = 0
  · exact h.symm ▸ h0 a
  · exact ha i (mem_support_iff.mpr h)

lemma stages_poly {P : (Cp p)[X]} (h : ∀ i, P.coeff i ∈ algField p) :
    ∀ᶠ E in stages p, ∀ i, P.coeff i ∈ E :=
  eventually_coeff (q := fun E x => x ∈ E) (fun E => E.zero_mem) (fun i => stages_mem (h i))

lemma stages_poly₂ {P : Polynomial (Cp p)[X]} (h : ∀ i j, (P.coeff i).coeff j ∈ algField p) :
    ∀ᶠ E in stages p, ∀ i j, (P.coeff i).coeff j ∈ E :=
  eventually_coeff (q := fun E (Q : (Cp p)[X]) => ∀ j, Q.coeff j ∈ E)
    (by simp) (fun i => stages_poly (h i))

section
variable {K : Type*} [Field K] {E : Subfield K}

lemma eval_mem {P : K[X]} (hp : ∀ i, P.coeff i ∈ E) {x : K} (hx : x ∈ E) :
    P.eval x ∈ E := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => E.mul_mem (hp _) (E.pow_mem hx _)

lemma coeff_baseEval_mem {P : Polynomial K[X]} (hp : ∀ i j, (P.coeff i).coeff j ∈ E)
    {x : K} (hx : x ∈ E) (i) : (Study.baseEval P x).coeff i ∈ E := by
  rw [Study.baseEval, coeff_map, coe_evalRingHom]
  exact eval_mem (hp i) hx

end

variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}

lemma Sheet.Coord.stages {x} (h : L.Coord (algField p) x) :
    ∀ᶠ E in stages p, L.Coord E x := (stages_mem h.1).and (stages_mem h.2)

lemma Sheet.coord_alg {x} (h : L.z x ∈ algField p) : L.Coord (algField p) x :=
  ⟨h, alg_of_root (coeff_baseEval_mem L.alg h) (L.monic.map _).ne_zero (L.equation x)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
