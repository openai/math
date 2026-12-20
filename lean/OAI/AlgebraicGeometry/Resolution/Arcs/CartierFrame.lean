module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.Plucker
public import OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.AlgebraicGeometry.Resolution.Arcs.MonomialGrid
import OAI.RingTheory.Frobenius.ResidueBasis

/-!
# Cartier frames and their existence

A Cartier frame consists of an initial family of polynomial vectors, a unitriangular
change to an orthonormal family and integral coordinates encoding relations among the
new vectors. Elements of the unit ball of their span admit Cartier presentations after
clearing a denominator of norm one.

For a complete coordinate basis, `CartierFrame.exists_cover_of_finite` constructs
a frame covering any prescribed finite set of coordinate polynomials. It uses
a large monomial window and the integral Plücker coordinates of its relations.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean NormedSpace Unramified Plucker

universe u

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type} (X : ι → Z) (D : Subfield Z)

/-- Membership in the span with coefficients in the coordinate ring. -/
def CartierFrame.InSpan {m : ℕ} (y : Fin m → s.completedField D) (x : Z) : Prop :=
  ∃ c : Fin m → D, (∀ i, (c i : Z) ∈ s.coordinateRing X) ∧
    (↑(∑ i, s.inclusion D (c i) * y i) : Z) = x

/-- A unitriangular change of basis with integral Plücker data and Cartier
presentations of the integral vectors. The original vectors cover the
coordinates and the constant one over the coordinate ring. -/
structure CartierFrame where
  /-- Number of vectors in each frame. -/
  size : ℕ
  /-- Length of the words encoding monomials in the vectors. -/
  degree : ℕ
  /-- Number of slots of the tensor of polynomial relations. -/
  rank : ℕ
  degree_ge : n * p + p + 1 ≤ degree
  /-- Unitriangular matrix taking the original family to the orthonormal family. -/
  basisChange : Unitriangular size D
  original : Fin size → s.completedField D
  vectors : Fin size → s.completedField D
  /-- Relation tensor and marked linear forms in the original coordinates. -/
  originalData : Coordinate size degree rank (Fin s.residueRank) → D
  /-- The p-basis used for the Cartier expansions. -/
  axis : Fin n → s.completedField D
  original_mem : ∀ i, (original i : Z) ∈ s.allCoordinateRing
  frame : vectors = (Unitriangular.map (s.inclusion D) basisChange).actVec original
  orthonormal : OrthonormalFamily D vectors
  pBasis : IsOrthonormalPBasis p axis
  axis_mem_span : ∀ i, axis i ∈ Submodule.span D (Set.range vectors)
  coordinate_cover : ∀ i, CartierFrame.InSpan s X D original (s.coordinates i)
  one_cover : CartierFrame.InSpan s X D original 1
  originalData_mem : ∀ i, (originalData i : Z) ∈ s.coordinateRing X
  /-- In the new coordinates the Plücker data are integral and recover all
  relations and the chosen lifts of a residue p-basis. -/
  encoded :
    let data := (action size degree rank (Fin s.residueRank)).act basisChange originalData
    ‖data‖ ≤ 1 ∧
      (∀ i, (↑(mark (s.inclusion D ∘ data) vectors i) : Z) = s.marker i) ∧
      SatisfiesEquations (s.inclusion D ∘ data) vectors ∧ SpansRelations data (s.inclusion D) vectors
  /-- Multiplication by the p-th power of a norm-one denominator gives
  Cartier coefficients inside the unit ball of the same span. -/
  cartier (x : s.completedField D) (hx : x ∈ Submodule.span D (Set.range vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
      j ∈ Submodule.span D (Set.range vectors) ∧ ‖j‖ = 1 ∧
      (∀ i, l i ∈ Submodule.span D (Set.range vectors)) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
      j ^ p * x = ∑ i, (∏ t, axis t ^ (i t).val) * l i ^ p

variable {s X D}

namespace CartierFrame

variable (P : CartierFrame s X D)

abbrev action := Plucker.action.{u} P.size P.degree P.rank (Fin s.residueRank)

/-- The Plücker coordinates of the frame after its unitriangular basis change. -/
abbrev data := P.action.act P.basisChange P.originalData

/-- Membership in the span of the original family over the chosen coordinate ring. -/
abbrev Covers := InSpan s X D P.original

theorem norm_data : ‖P.data‖ ≤ 1 := P.encoded.1

theorem mark_vectors_eq (i) : (↑(mark (s.inclusion D ∘ P.data) P.vectors i) : Z) = s.marker i :=
  P.encoded.2.1 i

theorem equations : SatisfiesEquations (s.inclusion D ∘ P.data) P.vectors :=
  P.encoded.2.2.1

theorem spansRelations : SpansRelations P.data (s.inclusion D) P.vectors :=
  P.encoded.2.2.2

theorem vectors_mem_span (i) : P.vectors i ∈ Submodule.span D (Set.range P.vectors) :=
  Submodule.subset_span (Set.mem_range_self _)

theorem frame_inv :
    P.original = (Unitriangular.map (s.inclusion D) P.basisChange⁻¹).actVec P.vectors := by
  rw [P.frame, ← Unitriangular.actVec_mul, ← map_mul, inv_mul_cancel, map_one, Unitriangular.actVec_one]

theorem original_mem_span (i) : P.original i ∈ Submodule.span D (Set.range P.vectors) := by
  rw [P.frame_inv, Unitriangular.actVec_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (P.basisChange⁻¹ i j) (P.vectors_mem_span j)

theorem one_mem_span : (1 : s.completedField D) ∈ Submodule.span D (Set.range P.vectors) := by
  obtain ⟨c, -, hc⟩ := P.one_cover
  rw [← show ∑ i, s.inclusion D (c i) * P.original i = 1 from Subtype.ext hc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (P.original_mem_span i)

theorem inclusion_mem_span (x : D) : s.inclusion D x ∈ Submodule.span D (Set.range P.vectors) := by
  rw [← mul_one (s.inclusion D x)]
  exact Submodule.smul_mem _ x P.one_mem_span

/-- Integral vectors in the span have integral coordinates in the new basis. -/
theorem exists_integral_coordinates (x : s.completedField D)
    (hx : x ∈ Submodule.span D (Set.range P.vectors)) (hn : ‖x‖ ≤ 1) :
    ∃ c : Fin P.size → D, (∑ i, s.inclusion D (c i) * P.vectors i) = x ∧ ∀ i, ‖c i‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hx
  exact ⟨c, rfl, fun i => le_trans (P.orthonormal.coeff_le_univ c i) hn⟩

/-!
## Constructing a frame

Choose a monomial grid from the powered coordinates and an orthonormal
p-basis of grid polynomials. A single window must contain the prescribed
polynomials and the residue markers, and be stable under the Cartier operators
after clearing their common denominator.
-/

open Reduction Filter

private abbrev coefficientRing (s : DefectField p n Z) (X : ι → Z) (D : Subfield Z) : Subring D :=
  (s.coordinateRing X).comap D.subtype

variable [Finite ι]

private lemma polynomial_eq_coordinateRing (h : s.CoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    t.polynomial (coefficientRing s X D) = s.allCoordinateRing.comap (s.completedField D).subtype := by
  apply le_antisymm
  · exact t.polynomial_le (fun c => h.powered.coordinateRing_le c.2) s.coordinates_mem_allCoordinateRing
  have hle : s.allCoordinateRing ≤ (t.polynomial (coefficientRing s X D)).map
      (s.completedField D).subtype := by
    apply Subring.closure_le.mpr
    rintro x (hx | ⟨i, rfl⟩)
    · let c : coefficientRing s X D := ⟨⟨x, h.ground_le hx⟩, s.ground_le_coordinateRing X hx⟩
      exact ⟨_, t.algebraMap_mem_polynomial _ c, rfl⟩
    · exact ⟨_, t.variable_mem_polynomial _ i, rfl⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hle hx
  exact (show y = x from Subtype.ext he) ▸ hy

private lemma scales (h : s.CoordinateBasis X D) (u : ℝ) (hu : 0 ≤ u) :
    ∃ c ∈ coefficientRing s X D, c⁻¹ ∈ coefficientRing s X D ∧ ‖c‖ = u := by
  rcases hu.eq_or_lt with he | hp
  · exact ⟨0, zero_mem _, by rw [inv_zero]; exact zero_mem _, norm_zero.trans he⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) _ hp
  exact ⟨Subfield.inclusion h.ground_le x, s.ground_le_coordinateRing X x.2,
    s.ground_le_coordinateRing X (x⁻¹).2, hx⟩

variable [Fact p.Prime] [CharP Z p]

private lemma exists_polynomial_basis (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ ∀ i, b i ∈ t.polynomial D := by
  let R := (t.polynomial D).map (s.completedField D).subtype
  have hd : (Subfield.closure (R : Set Z)).topologicalClosure = s.completedField D := by
    apply le_antisymm
    · refine Subfield.topologicalClosure_minimal _ (Subfield.closure_le.mpr ?_) (s.isClosed_completedField D)
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    apply s.completedField_le
    · exact fun x hx => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.algebraMap_mem_polynomial D ⟨x, hx⟩, rfl⟩)
    · exact fun i => (Subfield.closure _).le_topologicalClosure (Subfield.subset_closure
        ⟨_, t.variable_mem_polynomial D i, rfl⟩)
    · exact Subfield.isClosed_topologicalClosure _
  have hr : AllRadii R := by
    refine ⟨fun u hu => ?_⟩
    have := h.radii
    obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ hu
    exact ⟨⟨_, _, t.algebraMap_mem_polynomial D c, rfl⟩, hc⟩
  obtain ⟨b, hb, hm⟩ := exists_isOrthonormalPBasis_dense hd hr ⟨_, t.pBasis⟩ h.full
  refine ⟨b, hb, fun i => ?_⟩
  obtain ⟨x, hx, he⟩ := hm i
  exact (show x = b i from Subtype.ext he) ▸ hx

private lemma exists_grid [CompleteSpace Z] (h : s.CoordinateBasis X D) :
    ∃ t : MonomialGrid p D (s.completedCoordinate D), ∀ i, t.parameter i ∈ coefficientRing s X D := by
  obtain ⟨e, a, he⟩ := h.powered
  have at_axis (i) :
      ∃ (m : ℕ) (x : D), (m = 0 ∨ ∃ k, m = p ^ k) ∧
        s.completedCoordinate D i ^ m = algebraMap D (s.completedField D) x ∧
        x ∈ coefficientRing s X D ∧ ∀ j, e j = i → (x : Z) = X j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨p ^ a j, ⟨_, h.mem j⟩, Or.inr ⟨_, rfl⟩, Subtype.ext (he j).symm,
        s.mem_coordinateRing X j, fun k hk => congrArg X (e.injective hk.symm)⟩
    exact ⟨0, 1, Or.inl rfl, by rw [pow_zero, map_one], one_mem _,
      fun _ hj => False.elim (hi ⟨_, hj⟩)⟩
  choose m x hm hr hx he using at_axis
  refine ⟨⟨m, hm, x, hr, .of_subfamily e e.injective ?_, h.pBasis_completedField⟩, hx⟩
  have heq : x ∘ e = (fun j => ⟨_, h.mem j⟩) :=
    funext fun j => Subtype.ext (he _ j rfl)
  rw [heq]
  exact h.pBasis.spanning

/-- Integral vectors have Cartier presentations within the subspace after
clearing a denominator of norm one. -/
private def HasCartierPresentations (s : DefectField p n Z) (D : Subfield Z)
    (V : Submodule D (s.completedField D)) : Prop :=
  ∃ b : Fin n → s.completedField D, IsOrthonormalPBasis p b ∧ (∀ i, b i ∈ V) ∧
    ∀ x ∈ V, ‖x‖ ≤ 1 →
      ∃ (j : s.completedField D) (l : (Fin n → Fin p) → s.completedField D),
        j ∈ V ∧ ‖j‖ = 1 ∧
        (∀ i, l i ∈ V) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
        j ^ p * x = ∑ i, (∏ t, b t ^ (i t).val) * l i ^ p

private lemma eventually_hasCartierPresentations (h : s.CompleteCoordinateBasis X D)
    (t : MonomialGrid p D (s.completedCoordinate D)) :
    ∀ᶠ N in atTop, HasCartierPresentations s D (t.window D (p * N)) := by
  obtain ⟨b, hb, hm⟩ := exists_polynomial_basis h t
  obtain ⟨J, hJ, hn, clear⟩ := t.exists_cartier_denominator hb.pBasis hm
  have := h.radii
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := D) _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  let j := c • J
  have hj : ‖j‖ = 1 := by
    rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  simp only [t.mem_polynomial] at hm hJ
  filter_upwards [clear, eventually_all.mpr hm, hJ] with N hclear hbN hJN
  have le := t.window_mono D (Nat.le_mul_of_pos_left N (NeZero.pos p))
  refine ⟨b, hb, fun i => le (hbN i), fun x hx hx' =>
    ⟨j, hb.pBasis.coeff (j ^ p * x), le (Submodule.smul_mem _ _ hJN), hj,
      fun i => ?_, fun i => ?_, ?_⟩⟩
  · rw [hb.pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hclear x hx i)
  · apply hb.coeff_le_one
    rwa [norm_mul, norm_pow, hj, one_pow, one_mul]
  · simpa only [pSum_eq, pMonomial_eq, mul_comm] using (hb.pBasis.pSum_coeff (j ^ p * x)).symm

/-- Any finite set of coordinate polynomials lies in the span of the original
vectors of a Cartier frame, with coefficients in the selected coordinate ring. -/
theorem exists_cover_of_finite [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D)
    (T : Set Z) (hfin : T.Finite) (hT : T ⊆ s.allCoordinateRing) :
    ∃ P : CartierFrame s X D, ∀ x ∈ T, P.Covers x := by
  obtain ⟨t, ht⟩ := exists_grid h.toCoordinateBasis
  let R := coefficientRing s X D
  let μ (i : Fin s.residueRank) : s.completedField D :=
    ⟨_, h.allCoordinateRing_le (s.marker_mem_allCoordinateRing i)⟩
  let lift (z : T) : s.completedField D := ⟨z.1, h.allCoordinateRing_le (hT z.2)⟩
  have := hfin.fintype
  have catch_all : ∀ᶠ N in atTop,
      (∀ i, s.completedCoordinate D i ∈ t.window R N) ∧
      (∀ i, μ i ∈ t.window R N) ∧
      (∀ z, lift z ∈ t.window R N) := by
    simp only [eventually_and, eventually_all, ← t.mem_polynomial, R,
      polynomial_eq_coordinateRing h.toCoordinateBasis]
    exact ⟨s.coordinates_mem_allCoordinateRing, s.marker_mem_allCoordinateRing, fun z => hT z.2⟩
  obtain ⟨N, hc, hr, hμ, hz⟩ := ((eventually_hasCartierPresentations h t).and catch_all).exists
  have := h.sphericallyComplete
  obtain ⟨m, y, Y, g, frame, orth, hy, hY⟩ := t.exists_orthonormal_frame R ht
    (fun _ hu => scales h.toCoordinateBasis _ hu.le) (p * N)
  rw [hY] at hc
  obtain ⟨b, hb, hbY, cartier⟩ := hc
  have ypoly (i) : y i ∈ t.polynomial R :=
    t.window_mem_polynomial (hy.symm ▸ Submodule.subset_span (Set.mem_range_self i))
  have cover (x) (hx : x ∈ t.window R N) : InSpan s X D y (x : Z) := by
    have hx' := t.window_mono _ (Nat.le_mul_of_pos_left N (NeZero.pos p)) hx
    rw [hy] at hx'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
    exact ⟨_, fun i => (c i).2, rfl⟩
  let d := n * p + p + 1
  obtain ⟨r, u, coordinateRing, integral, mark_eq, eqns, full⟩ :=
    Plucker.exists_integral_coordinates d (s.inclusion D) R
    (fun c => by
      obtain ⟨a, ha, -, he⟩ := scales h.toCoordinateBasis _ (norm_nonneg c)
      exact ⟨a, ha, he⟩)
    y Y g frame (fun c hc i => le_trans (orth.coeff_le_univ c i) hc)
    (t.mem_span_relations R ht (word y) (fun a => by
      apply prod_mem
      intro j _
      cases a j
      · exact one_mem _
      · exact ypoly _))
    μ s.norm_marker (fun i => by
      obtain ⟨c, hc, he⟩ := cover _ (hμ i)
      exact ⟨c, hc, Subtype.ext he⟩)
  rw [polynomial_eq_coordinateRing h.toCoordinateBasis] at ypoly
  exact ⟨
    { size := m, degree := d, rank := r, degree_ge := le_rfl
      basisChange := g, original := y, vectors := Y, originalData := u, axis := b
      original_mem := ypoly
      frame, orthonormal := orth
      pBasis := hb
      axis_mem_span := hbY
      coordinate_cover := fun i => cover _ (hr i)
      one_cover := cover 1 (t.one_mem R N)
      originalData_mem := coordinateRing
      encoded :=
        ⟨integral, fun i => congrArg Subtype.val (congrFun mark_eq i), eqns, full⟩
      cartier },
    fun x hx => cover _ (hz ⟨x, hx⟩)⟩

/-- A complete coordinate basis admits a Cartier frame. -/
theorem nonempty [CompleteSpace Z] (h : s.CompleteCoordinateBasis X D) :
    Nonempty (CartierFrame s X D) := by
  obtain ⟨P, -⟩ := exists_cover_of_finite h ∅ Set.finite_empty (Set.empty_subset _)
  exact ⟨P⟩

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Arcs
