module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
public import OAI.Analysis.Nonarchimedean.Unramified.Trace
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.AlgebraicGeometry.Resolution.Arcs.NontrivialShift
import OAI.AlgebraicGeometry.Resolution.Arcs.Oscillation
import OAI.AlgebraicGeometry.Resolution.Arcs.RankDescent
import OAI.AlgebraicGeometry.Resolution.Arcs.RigidBasis
import OAI.Analysis.Nonarchimedean.Saturation.PBasis
import OAI.RingTheory.Frobenius.AlmostOrthogonal
import OAI.RingTheory.Frobenius.Reindex
import OAI.RingTheory.Frobenius.ResidueBasis
import OAI.RingTheory.Frobenius.Span

/-!
# Descent on the size of an admissible p-basis

`DefectField.exists_admissibleBasis_tail` removes one coordinate from a rigid
admissible basis. Iterating it proves `DefectField.isEmpty`, which rules out
residue p-rank defect in the absence of a potent arc.

## Separation of centers by marked embeddings
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

section Separation

variable {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
variable {p : ℕ} [Fact p.Prime] [CharP Z p]
variable {D E : Subfield Z} [CompleteSpace D]
variable {ι : Type*} [Finite ι] {R S : Set Z}

/-- Rigidity descends along a power of Frobenius if the new marks contain
the corresponding powers of all the original marks. -/
private theorem isRigid_of_frobenius (he : E ≤ D) (m : ℕ) (h : MarkedEmbedding.IsRigid R D)
    (hp : ∀ x ∈ D, x ^ p ^ m ∈ E)
    {y : ι → D} (hy : IsPBasis p y) (hyR : ∀ i, (y i : Z) ∈ R)
    (hs : ∀ x ∈ R, x ^ p ^ m ∈ S) : MarkedEmbedding.IsRigid S E := by
  intro σ hσ
  let i := (iterateFrobenius Z p m).comp D.subtype
  let j := i.codRestrict E (fun x => hp _ x.property)
  let e := iterateFrobeniusEquiv Z p m
  let τ := e.symm.toRingHom.comp (σ.comp j)
  have eq (x) : τ x ^ p ^ m = σ (j x) := e.apply_symm_apply _
  have fixed (x : D) (hx : (x : Z) ∈ R) : τ x = x :=
    e.injective ((eq x).trans (hσ.fixed _ (hs _ hx)))
  have level : Unramified.InLevel D τ := by
    obtain ⟨M, inst, hM, hσM⟩ := hσ.level.mono he
    have hmem : pSpan (p ^ m) y ≤ M.toSubring.comap τ :=
      pSpan_le.mpr ⟨fun x => by
        change τ _ ∈ M
        rw [map_pow, eq]
        exact hσM _, fun k => by
        change τ _ ∈ M
        rw [fixed _ (hyR k)]
        exact inst.out (y k).property⟩
    exact ⟨M, inst, hM, fun x => hmem (mem_pSpan.mpr ((hy.pow m).spanning x))⟩
  have q : MarkedEmbedding.IsClose τ := by
    obtain ⟨c, ⟨hc, hc'⟩, hb⟩ := hσ.close
    have hp := Nat.pos_of_ne_zero (NeZero.ne (p ^ m))
    have ht : 0 < c ^ ((p ^ m : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos hc _
    refine ⟨_, ⟨ht, Real.rpow_lt_one hc.le hc' (by positivity)⟩, fun x =>
      le_of_pow_le_pow_left₀ hp.ne' (mul_nonneg ht.le (norm_nonneg _)) ?_⟩
    rw [← norm_pow, sub_pow_char_pow, eq, mul_pow,
      Real.rpow_inv_natCast_pow hc.le hp.ne', ← norm_pow]
    exact hb (j x)
  have heq := h τ ⟨q, fixed, level⟩
  refine RingHom.ext fun x => e.injective ?_
  have h' := eq (Subfield.inclusion he x)
  rw [heq, show j _ = x ^ p ^ m from Subtype.ext rfl, map_pow] at h'
  exact h'.symm

/-- Every nontrivial marked embedding displaces the center `a` by at least one.
Otherwise it would lift to an embedding fixing the marked element `z + a`. -/
private theorem one_le_norm_displacement (he : E ≤ D) (hR : R ⊆ E)
    {b : ι → E} (hb : IsOrthonormalPBasis p b) (z : D)
    (hz : IsOrthonormalPBasis p (Option.elim' z (Subfield.inclusion he ∘ b)))
    (a : E) (h : MarkedEmbedding.IsRigid (Subring.closure (insert ((z : Z) + (a : Z)) R)) D)
    (σ : E →+* Z) (hσ : MarkedEmbedding R σ) (hne : σ ≠ E.subtype) : 1 ≤ ‖σ a - (a : Z)‖ := by
  by_contra! hlt
  obtain ⟨M, hm, hM, hσM⟩ := hσ.level.mono he
  let i := Subfield.inclusion he
  let j := Subfield.inclusion hm.out
  let σ' := σ.codRestrict M hσM
  let y := Option.elim' (j z - (σ' a - j (i a))) (σ' ∘ b)
  obtain ⟨c, hc, hc'⟩ := hσ.close
  let u := max c ‖σ a - (a : Z)‖
  have hu : 0 < u := lt_max_of_lt_left hc.1
  have hu' : u < 1 := max_lt hc.2 hlt
  have := hM.complete
  obtain ⟨g, hg, eg⟩ := hz.pBasis.exists_perturbation hz.bound hu.le (by simpa using hu')
    (f := j) (fun _ => le_rfl) (Y := y) (by
      rintro (_ | k)
      · rw [hz.unit, mul_one, norm_sub_rev]
        change ‖j z - (j z - _)‖ ≤ _
        rw [sub_sub_cancel]
        exact le_max_right c ‖σ a - (a : Z)‖
      · exact (hc' (b k)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
  rw [one_mul] at hg
  let τ := M.subtype.comp g
  have q : MarkedEmbedding.IsClose τ := ⟨u, ⟨hu, hu'⟩, hg⟩
  have eq (x : E) : τ (i x) = σ x :=
    DFunLike.congr_fun ((q.restrict he).ext hσ.close hb.pBasis hb.bound
      (fun k => congrArg Subtype.val (eg (some k)))) x
  have fixz : τ (z + i a) = (z : Z) + a := by
    rw [map_add, eq,
      show τ z = (z : Z) - (σ a - a) from congrArg Subtype.val (eg none)]
    rw [sub_sub_eq_add_sub, sub_add_cancel]
  have incl : Subring.closure (insert ((z : Z) + (a : Z)) R) ≤
      (τ.eqLocus D.subtype).map D.subtype := by
    refine Subring.closure_le.mpr ?_
    rintro _ (rfl | hx)
    · exact ⟨z + i a, fixz, rfl⟩
    · exact ⟨i ⟨_, hR hx⟩, (eq _).trans (hσ.fixed _ hx), rfl⟩
  have et : τ = D.subtype := by
    refine h τ ⟨q, ?_, M, hm, hM, fun x => (g x).property⟩
    intro x hx
    obtain ⟨y, hy, e⟩ := incl hx
    rw [← (Subtype.ext e : y = x)]
    exact hy
  rw [et] at eq
  exact hne (RingHom.ext (fun x => (eq x).symm))

end Separation

namespace DefectField

/-!
## Eliminating one coordinate

Given an admissible basis `(x, Y)` with trivial marked embeddings, form the
Frobenius tower in `x`. Oscillation of a translation with nontrivial reduction
provides an element at some stage whose residue is missing at the next one.
It is a scaled power of `x` minus a center in the intersection field.

Adjoining this element to an orthonormal p-basis of the intersection gives a
basis at that stage. Full residue rank therefore descends to the intersection.
Separation of the center allows descent to a field over which `Y` is admissible
and the marked embeddings are again trivial.
-/

section Tower

variable {p n d : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z]
    [IsUltrametricDist Z] [CharP Z p]
    {s : DefectField p n Z} {X : Fin (d+1) → Z} {A : ℕ → Subfield Z}
    (h : s.AdmissibleBasis X (A 0)) (l : FrobeniusTower p (Fin.tail X) A)

include h l

private theorem diagonalStable_stage (j) : s.saturation.DiagonalStable (A j) := by
  induction j with
  | zero => exact h.diagonalStable
  | succ j ih =>
    let F := (A j).map (frobenius Z p)
    have : Fact (F ≤ A (j+1)) := by
      constructor; rintro _ ⟨x, hx, rfl⟩; exact (l.step j).pow_mem hx
    have := (l.step (j+1)).finiteDimensional_of_pow_mem (E := F) fun x hx => ⟨x, (l.step j).le hx, rfl⟩
    exact (ih.pow_image F p fun _ => Iff.rfl).of_finite_extension _

private theorem coordinateBasis_iInf : s.CoordinateBasis (Fin.tail X) (⨅ j, A j) where
  powered := by
    obtain ⟨e, b, hb⟩ := h.powered
    exact ⟨⟨e ∘ Fin.succ, e.injective.comp (Fin.succ_injective _)⟩, Fin.tail b, fun i => hb i.succ⟩
  mem := l.mem
  pBasis := l.pBasis_iInf
  le := (iInf_le A 0).trans h.le
  ground_le := le_iInf fun j x hx => by
    have := s.perfect
    obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv s.ground p j).surjective ⟨x, hx⟩
    rw [← show (y : Z) ^ p ^ j = x from congrArg Subtype.val hy]
    exact l.pow_mem (h.ground_le y.property) j

private theorem infinite_residueRing (j : ℕ) : Infinite (ResidueRing (A j)) := by
  have : Fact (A j ≤ A 0) := ⟨l.antitone (Nat.zero_le _)⟩
  have := l.finiteDimensional j
  exact (FiniteSubfieldExtension.mk _ _).reduction_infinite h.infinite

variable [CompleteSpace Z]

private theorem basis_at_stage {j : ℕ} (hx : X 0 ^ p ^ j ∉ A (j+1)) :
    s.CompleteCoordinateBasis (Option.elim' (X 0 ^ p ^ j) (Fin.tail X)) (A j) where
  powered := by
    obtain ⟨e, b, hb⟩ := h.powered
    let f := finSuccEquiv d
    refine ⟨⟨e ∘ f.symm, e.injective.comp f.symm.injective⟩,
      Option.elim' (b 0 + j) (Fin.tail b), ?_⟩
    rintro (_ | i)
    · change X 0 ^ p ^ j = s.coordinates (e 0) ^ p ^ (b 0 + j)
      rw [hb, pow_add, pow_mul]
    · exact hb i.succ
  mem := by
    rintro (_ | i)
    exacts [l.pow_mem (h.mem 0) j, (l.step j).mem i]
  pBasis := by
    convert (l.step j).pBasis ⟨_, l.pow_mem (h.mem 0) j⟩ hx using 1
    funext i; cases i <;> rfl
  ground_le := (coordinateBasis_iInf h l).ground_le.trans (iInf_le A j)
  le := (l.antitone (Nat.zero_le _)).trans h.le
  full := by
    have : Fact (A j ≤ A 0) := ⟨l.antitone (Nat.zero_le _)⟩
    have := l.finiteDimensional j
    exact h.full.of_finite_extension
  sphericallyComplete := (diagonalStable_stage h l j).sphericallyComplete
  infinite := infinite_residueRing h l j

variable [IsAlgClosed Z]

open BoundedSeries in
private theorem exists_center (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∃ c ∈ s.ground, c ≠ 0 ∧ ∃ a ∈ ⨅ j, A j, ResidueWitness (A m) (A (m + 1)) (X 0 ^ p ^ m / c - a) := by
  obtain ⟨c, τ, -, hc, hb, he, hg⟩ := exists_shift_nontrivial_reduction h.toCompleteCoordinateBasis hd
  obtain ⟨o, lower, eq⟩ := exists_oscillation (p := p) τ
  refine o.exists_residueWitness l ?_ ?_ (diagonalStable_stage h l) (coordinateBasis_iInf h l).ground_le
    (h.mem 0) (norm_pos_iff.mpr hc)
    (by simpa using eq _ _ _ (he 0))
  · rintro (_|k) i
    · exact o.base _
    · simpa [Fin.tail] using eq _ _ _ (he i.succ) k
  · by_contra! fail
    refine hg fun x hx => PowerSeries.ext fun i => ?_
    rw [coeff_reduceCoeff, PowerSeries.coeff_C]
    split
    next hi => subst i; rw [coeff_zero_eq, hb]
    next hi =>
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt i (Fact.out : p.Prime).one_lt
      have hs := (lower m x _ (Nat.pos_of_ne_zero hi) hm).trans_lt (fail m _ x.property hx)
      exact (residue_eq_zero hs.le).mpr hs
    exact (τ.norm_le x).trans hx

omit [CompleteSpace Z] in
private theorem powered (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) (m : ℕ)
    {c : Z} (hc : c ∈ s.ground) (hne : c ≠ 0) :
    MarkedEmbedding.IsRigid (Subring.closure (insert (X 0 ^ p ^ m / c) (s.coordinateRing (Fin.tail X) :
        Set Z))) (A m) := by
  have := h.sphericallyComplete
  refine isRigid_of_frobenius (l.antitone (Nat.zero_le _)) m hd (fun x hx => l.pow_mem hx m)
    h.pBasis (s.mem_coordinateRing X) ?_
  let S := Subring.closure (insert (X 0 ^ p ^ m / c) (s.coordinateRing (Fin.tail X) : Set Z))
  have hS : s.coordinateRing (Fin.tail X) ≤ S := fun _ hx => Subring.subset_closure (.inr hx)
  have hk := (s.ground_le_coordinateRing _).trans hS
  suffices s.coordinateRing X ≤ S.comap (iterateFrobenius Z p m) from fun _ hx => this hx
  refine Subring.closure_le.mpr (Set.union_subset (fun _ hx => S.pow_mem (hk hx) _)
    (Set.range_subset_iff.mpr ?_))
  intro i
  change X i ^ p ^ m ∈ S
  cases i using Fin.cases with
  | zero =>
    rw [← div_mul_cancel₀ (X 0 ^ p ^ m) hne]
    exact S.mul_mem (Subring.subset_closure (.inl rfl)) (hk hc)
  | succ i => exact S.pow_mem (hS (s.mem_coordinateRing _ i)) _

private theorem step
    (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) :
    ∃ B, s.AdmissibleBasis (Fin.tail X) B ∧ MarkedEmbedding.IsRigid (s.coordinateRing (Fin.tail X)) B := by
  let B := ⨅ j, A j
  have hB := coordinateBasis_iInf h l
  have haB := Saturation.DiagonalStable.iInf (diagonalStable_stage h l)
  have := haB.sphericallyComplete
  have := Saturation.DiagonalStable.infinite_residue_iInf (diagonalStable_stage h l) l.antitone (infinite_residueRing h l)
  have := hB.radii
  obtain ⟨m, ht, c, hc, hne, a, ha, hz⟩ := exists_center h l hd
  let u := X 0 ^ p ^ m / c
  have hu : u ∈ s.allCoordinateRing := by
    rw [show u = _ from div_eq_mul_inv ..]
    exact s.allCoordinateRing.mul_mem (s.allCoordinateRing.pow_mem (h.powered.mem_allCoordinateRing _) _)
      (s.ground_le_coordinateRing _ (s.ground.inv_mem hc))
  let z : A m := ⟨u - a, hz.mem⟩
  have ez : (z : Z) + a = X 0 ^ p ^ m / c := sub_add_cancel ..
  have hcB := hB.ground_le hc
  have hm := basis_at_stage h l (j := m) (fun hx => hz.notMem
    ((A _).sub_mem ((A _).div_mem hx (iInf_le A _ hcB)) (iInf_le A _ ha)))
  have := hm.sphericallyComplete
  have : Fact (B ≤ A m) := ⟨iInf_le A m⟩
  obtain ⟨b, hb⟩ := exists_isOrthonormalPBasis_spherical
    (show pRank p B = d by simpa using hB.pBasis.pRank_eq)
  let y := Option.elim' z (Subfield.inclusion (iInf_le A m) ∘ b)
  have hy : IsOrthonormalPBasis p y :=
    l.orthonormalPBasis (a := z) (g := Subfield.inclusion (iInf_le A m) ∘ b)
      hz ht hb.unit (fun j i => iInf_le A j (b i).property) fun r hr =>
      (Saturation.DiagonalStable.iInf_pMonomialBound (diagonalStable_stage h l) l.antitone hb hr).mono fun j hj =>
        (monomialNormBound_iff (g := Subfield.inclusion (iInf_le A j) ∘ b) hb.unit r).mpr hj
  have hfull : s.FullResidueRank B := by
    refine hm.fullResidueRank_of_extension B (iInf_le A m) hB.ground_le b hb.pBasis y hy
      (fun i => ⟨some i, rfl⟩) ?_ ?_
    · rintro (_|i)
      · exact (s.completedField B).sub_mem (hB.allCoordinateRing_le hu) (s.le_completedField B ha)
      · exact s.le_completedField B (b i).property
    let C := Subfield.closure (B ∪ Set.range ((A m).subtype ∘ y))
    have hC : B ≤ C := fun _ hx => Subfield.subset_closure (.inl hx)
    rintro (_|i)
    · change X 0 ^ p ^ m ∈ C
      rw [← div_mul_cancel₀ (X 0 ^ p ^ m) hne, ← ez]
      exact C.mul_mem (C.add_mem (Subfield.subset_closure (.inr ⟨none, rfl⟩)) (hC ha)) (hC hcB)
    · exact hC (hB.mem i)
  have cand : s.AdmissibleBasis (Fin.tail X) B :=
    ⟨⟨hB, hfull, inferInstance, inferInstance⟩, haB⟩
  refine MarkedEmbedding.exists_rigid_basis cand ⟨a, ha⟩ u hu hz.norm_le_one
    (one_le_norm_displacement (iInf_le A m) hB.coordinateRing_le hb z hy _ ?_)
  rw [ez]
  exact powered h l hd m hc hne

end Tower

/-- A rigid admissible basis over an intermediate field gives a rigid admissible
basis on the remaining coordinates over a possibly different intermediate field. -/
public theorem exists_admissibleBasis_tail
    {p n : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z] [CharP Z p]
    [IsUltrametricDist Z] [CompleteSpace Z] [IsAlgClosed Z]
    (s : DefectField p n Z) (d : ℕ) (X : Fin (d + 1) → Z)
    (h : ∃ D, s.AdmissibleBasis X D ∧ MarkedEmbedding.IsRigid (s.coordinateRing X) D) :
    ∃ B, s.AdmissibleBasis (Fin.tail X) B ∧ MarkedEmbedding.IsRigid (s.coordinateRing (Fin.tail X)) B := by
  obtain ⟨D, h, hd⟩ := h
  have stage : CodimensionOneBasis p (Fin.tail X) D := {
    mem := fun i => h.mem i.succ
    independent := h.pBasis.independent.subfamily Fin.succ (Fin.succ_injective _)
    rank := by simp [h.pBasis.pRank_eq]
  }
  obtain ⟨A, l, rfl⟩ := stage.exists_tower
  exact step h l hd

/-!
## Descent on the number of coordinates

The full coordinate family gives an admissible basis of the metric ultrapower.
Its close embeddings fixing the coordinate ring are trivial. Removing the first
coordinate preserves both properties over a smaller base. An empty basis would
force full residue p-rank over the original ground field, contradicting the defect.
-/

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {p n : ℕ} [Fact p.Prime] [CharP Z p] [CompleteSpace Z]
    (s : DefectField p n Z)

private theorem admissibleBasis_ultrapower : s.AdmissibleBasis s.coordinates s.ultrapower := by
  have pBasis := s.isMetricUltrapower.pBasis s.pBasis
  have full : pRank p (ResidueRing s.ultrapower) = n := by
    rw [pRank_residue_eq, pBasis.pRank_eq, Nat.card_fin]
  exact {
    powered := s.poweredCoordinates_self
    mem i := s.rational_le (s.coordinates_mem i)
    pBasis := pBasis
    ground_le := s.ground_le.trans s.rational_le
    le := le_rfl
    full := by
      rw [fullResidueRank_iff, (s.completedField_le_ultrapower _ le_rfl).antisymm (s.le_completedField _),
          ← pRank_residueSubfield, full]
    sphericallyComplete := inferInstance
    infinite := by
      -- A finite extension of residue fields preserves p-rank.
      refine ⟨fun hf ↦ s.defect (exists_isPIndependent ?_)⟩
      have : Finite (residueSubfield s.ultrapower) :=
        Finite.of_injective (residueSubfieldEquiv s.ultrapower).symm
          (residueSubfieldEquiv s.ultrapower).symm.injective
      have : Fact (residueSubfield s.rational ≤ residueSubfield s.ultrapower) := ⟨residueSubfield_mono s.rational_le⟩
      rw [pRank_residueSubfield, ← (FiniteSubfieldExtension.mk (residueSubfield s.rational)
          (residueSubfield s.ultrapower)).pRank, ← pRank_residueSubfield, full]
    diagonalStable := s.diagonalStable
  }

private theorem rigid_ultrapower : MarkedEmbedding.IsRigid (s.coordinateRing s.coordinates) s.ultrapower := by
  intro σ h
  -- A marked embedding fixes the rational field by continuity.
  let F := s.ultrapower.subtype.eqLocusField σ
  have hE : s.rational ≤ F.map s.ultrapower.subtype := by
    have hc : IsClosed (s.ultrapower : Set Z) := (completeSpace_coe_iff_isComplete.mp
      (inferInstanceAs (CompleteSpace s.ultrapower))).isClosed
    have hp (x : Z) (hx : x ∈ s.allCoordinateRing) : x ∈ F.map s.ultrapower.subtype :=
      ⟨⟨x, s.rational_le (s.allCoordinateRing_le hx)⟩, (h.fixed ⟨_,
          s.rational_le (s.allCoordinateRing_le hx)⟩ hx).symm, rfl⟩
    rw [← s.completedField_ground]
    exact s.completedField_le _ (fun x hx ↦ hp x (s.ground_le_coordinateRing _ hx))
      (fun i ↦ hp _ (s.coordinates_mem_allCoordinateRing i))
      (hc.isClosedEmbedding_subtypeVal.isClosedMap (F : Set s.ultrapower)
        (isClosed_eq continuous_subtype_val h.close.isometry.continuous))
  -- Uniqueness on a nearly orthogonal p-basis extends the equality to the ultrapower.
  obtain ⟨c, hc, hd⟩ := h.close
  obtain ⟨a, ha, hac⟩ := exists_between ((one_lt_div hc.1).mpr hc.2)
  obtain ⟨x, hx, hb⟩ := exists_isPBasis_pMonomialBound s.pBasis.pRank_eq ha
  symm
  refine (s.isMetricUltrapower.pBasis hx).perturb_unique (s.isMetricUltrapower.hasNormApproximation.monomialBound hb)
    ((lt_div_iff₀ hc.1).mp hac) (fun _ ↦ le_rfl) hd fun i ↦ ?_
  obtain ⟨y, hy, he⟩ := hE (x i).property
  exact (show y = (Subfield.inclusion s.rational_le ∘ x) i from Subtype.ext he) ▸ hy

/-- No residue rank defect without a potent arc survives in a complete,
algebraically closed ambient field. -/
public theorem isEmpty [IsAlgClosed Z] : IsEmpty (DefectField p n Z) := by
  constructor
  intro s
  suffices ∀ m (X : Fin m → Z), (∃ D, s.AdmissibleBasis X D ∧ MarkedEmbedding.IsRigid
      (s.coordinateRing X) D) → False
    from this n s.coordinates ⟨_, s.admissibleBasis_ultrapower, s.rigid_ultrapower⟩
  intro m
  induction m with
  | zero =>
    rintro X ⟨D, h, _⟩
    exact not_completeCoordinateBasis_empty h.toCompleteCoordinateBasis
  | succ m ih =>
    intro X h
    exact ih _ (exists_admissibleBasis_tail s m X h)

end DefectField
end OAI.AlgebraicGeometry.Resolution.Arcs
