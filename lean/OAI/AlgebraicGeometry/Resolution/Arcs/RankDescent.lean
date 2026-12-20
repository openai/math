module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.AlgebraicGeometry.Resolution.Arcs.AlgebraicFrames
import OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
import OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion
import OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction

/-!
# Descent of full residue p-rank

Algebraic descent of a Cartier frame lets us transfer full residue p-rank
through an elimination step. When no coordinates remain, it transfers the same
rank to the rational field, contradicting the residue rank defect.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Arcs.DefectField

open OAI.LinearAlgebra

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {ι : Type} [Finite ι] {s : DefectField p n Z} {X : ι → Z} {C D : Subfield Z}

/-- Let the new frame have integral ratio with the original frame and entries
in a finite extension `D'` of `D` algebraic over `s.completedField C`.
If the residue p-generators of `D'` come from `s.completedField C` as well,
then `C` has full residue p-rank. -/
private theorem fullResidueRank_of_frame (P : CartierFrame s X D)
    (h : s.CompleteCoordinateBasis X D) (hk : s.ground ≤ C) (hCD : C ≤ D)
    (D' : Subfield Z) (hD : FiniteSubfieldExtension D D')
    (hgen : ∀ Q : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield D', z ^ p ∈ Q) →
      residueSubfield (s.completedField C) ≤ Q → residueSubfield D' ≤ Q)
    (f : Unitriangular P.size Z)
    (hfg : ‖f / Unitriangular.map D.subtype P.basisChange‖ ≤ 1)
    (hf : ∀ i j, f i j ∈ D')
    (ha : ∀ i j, IsAlgebraic (s.completedField C) (f i j)) :
    s.FullResidueRank C := by
  let A := Set.range (fun ij : Fin P.size × Fin P.size ↦ f ij.1 ij.2)
  let T := s.completedField C ⊔ Subfield.closure A
  have hT : FiniteSubfieldExtension (s.completedField C) T :=
    .adjoin (Set.finite_range _) (Set.forall_mem_range.mpr fun _ ↦ ha _ _)
  refine DefectField.descend_fullResidueRank h.full hCD D' T hD hT hgen fun Q hp hD' hT' ↦ ?_

  -- Reframing, integrality, and fields of definition.
  let y := (s.completedField D).subtype ∘ P.original
  let Y := (s.completedField D).subtype ∘ P.vectors
  let g := Unitriangular.map D.subtype P.basisChange
  let Y' := (f / g).actVec Y
  have hY i : ‖Y i‖ ≤ 1 := (P.orthonormal.norm_eq_one i).le
  have hY' : ‖Y'‖ ≤ 1 :=
    Unitriangular.norm_actVec_le_one hfg ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hY)
  have hYg : Y = g.actVec y := by
    unfold Y
    rw [P.frame, ← Unitriangular.actVec_map]; rfl
  have hY'T i : Y' i ∈ T := by
    unfold Y'
    rw [hYg, ← Unitriangular.actVec_mul, div_mul_cancel, Unitriangular.actVec_apply]
    refine sum_mem fun j _ ↦ mul_mem ?_ (hT.le (s.rational_le_completedField C hk (s.allCoordinateRing_le
        (P.original_mem j))))
    exact SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨(i, j), rfl⟩)
  have hm i j : ((f / g)⁻¹) i j ∈ D' := by
    obtain ⟨f', hf'⟩ := Unitriangular.exists_map D'.subtype (g := f) (fun i j ↦ ⟨⟨_, hf i j⟩, rfl⟩)
    rw [← hf', show g = Unitriangular.map D'.subtype (Unitriangular.map
        (Subfield.inclusion hD.le) P.basisChange) from rfl,
      ← map_div, ← map_inv, Unitriangular.map_apply]
    exact Subtype.property _

  -- Therefore residues of Y lie in the residue compositum, as do residues
  -- of the elements in the orthonormal p-basis of the completed field over D.
  have hYQ i : residue (Y i) ∈ Q := by
    have he : Y = ((f / g)⁻¹).actVec Y' := by
      unfold Y'
      rw [← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one]
    change (residue ∘ Y) i ∈ Q
    rw [he, Unitriangular.residue_actVec (by rw [Unitriangular.norm_inv]; exact hfg) hY',
      Unitriangular.actVec_apply]
    exact sum_mem fun j _ ↦ mul_mem (hD' (residue_mem_residueSubfield (hm i j)))
      (hT' (residue_mem_residueSubfield (hY'T j)))
  refine P.pBasis.residueSubfield_le hp fun k ↦ ?_
  obtain ⟨c, he, hc⟩ := P.exists_integral_coordinates _ (P.axis_mem_span k) (P.pBasis.unit k).le
  have hc' i : ‖(c i : Z)‖ ≤ 1 := hc i
  change residue ((s.completedField D).subtype (P.axis k)) ∈ Q
  rw [← he, map_sum]
  simp only [map_mul]
  change residue (∑ i, (c i : Z) * Y i) ∈ Q
  rw [residue_sum (fun i _ ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc' i)).trans (hY i))]
  refine sum_mem fun i _ ↦ ?_
  rw [residue_mul (hc' i) (hY i)]
  exact mul_mem (hD' (residue_mem_residueSubfield (hD.le (c i).property))) (hYQ i)

/-- Full residue rank descends from `D` to a smaller base `C` when an
orthonormal p-basis `y` for `D` lies in `s.completedField C`, extends a
p-basis of `C`, and generates a field over `C` containing the coordinates. -/
public theorem CompleteCoordinateBasis.fullResidueRank_of_extension
    [CompleteSpace Z] [IsAlgClosed Z] {κ η : Type} [Finite κ] [Finite η]
    (h : s.CompleteCoordinateBasis X D) (C : Subfield Z) (hCD : C ≤ D) (hk : s.ground ≤ C)
    [SphericallyComplete C] [Infinite (ResidueRing C)]
    (b : κ → C) (hb : IsPBasis p b) (y : η → D) (hy : IsOrthonormalPBasis p y)
    (hby : ∀ i, Subfield.inclusion hCD (b i) ∈ Set.range y)
    (hmem : ∀ i, (y i : Z) ∈ s.completedField C)
    (hx : ∀ i, X i ∈ Subfield.closure (C ∪ Set.range (D.subtype ∘ y))) :
    s.FullResidueRank C := by
  let i : C →+*₁ D := ⟨Subfield.inclusion hCD, fun _ ↦ le_rfl⟩
  let H := Subfield.closure (Set.range i ∪ Set.range y)
  have he : H.map D.subtype = Subfield.closure (C ∪ Set.range (D.subtype ∘ y)) := by
    unfold H
    rw [RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      show Set.range (D.subtype ∘ i) = (C : Set Z) from Subtype.range_val]
  have hraw : s.coordinateRing X ≤ (H.map D.subtype).toSubring := by
    rw [he]
    exact Subring.closure_le.mpr (Set.union_subset
      (fun z hz ↦ Subfield.subset_closure (.inl (hk hz))) (Set.range_subset_iff.mpr hx))
  have hL : H.map D.subtype ≤ s.completedField C := by
    rw [he]
    exact Subfield.closure_le.mpr (Set.union_subset (s.le_completedField _) (Set.range_subset_iff.mpr hmem))

  -- A good frame over data in H admits a replacement algebraic over H.
  obtain ⟨P⟩ := CartierFrame.nonempty h
  have hu j : P.originalData j ∈ H := by
    obtain ⟨z, hz, heq⟩ := hraw (P.originalData_mem j)
    exact (show z = P.originalData j from Subtype.ext heq) ▸ hz
  have := h.sphericallyComplete
  have := s.radii_of_le C hk
  obtain ⟨f, hfg, ha⟩ := exists_algebraic_frame i hb.spanning hy (Set.range_subset_iff.mpr hby)
    rfl hu (P.woundReduction h)
  refine fullResidueRank_of_frame P h hk hCD D (.refl D) ?_ (Unitriangular.map D.subtype f) ?_
    (fun j k ↦ (f j k).property) ?_
  · intro Q hp hL
    exact hy.residueSubfield_le hp fun j ↦ hL (residue_mem_residueSubfield (hmem j))
  · rw [← map_div]
    exact (Unitriangular.norm_map_le ⟨D.subtype, fun _ ↦ le_rfl⟩ _).trans hfg
  · intro j k
    let φ := (D.subtype.comp H.subtype).codRestrict (s.completedField C)
      (fun z ↦ hL ⟨_, z.property, rfl⟩)
    exact ((ha j k).isIntegral.map_of_comp_eq φ D.subtype rfl).isAlgebraic

variable [CompleteSpace Z] [IsAlgClosed Z]

/-- An empty coordinate basis would force full residue p-rank over the
ground field by algebraic descent. This contradicts the original defect. -/
public theorem not_completeCoordinateBasis_empty {x : Fin 0 → Z} :
    ¬ s.CompleteCoordinateBasis x D := by
  intro h
  obtain ⟨P⟩ := CartierFrame.nonempty h
  have := h.sphericallyComplete
  have := h.infinite
  have := h.toCoordinateBasis.radii
  have : Fact (s.ground ≤ D) := ⟨h.ground_le⟩
  have hraw : s.coordinateRing x ≤ s.ground.toSubring :=
    Subring.closure_le.mpr (Set.union_subset le_rfl (Set.range_subset_iff.mpr fun i ↦ i.elim0))
  have hd : pRank p (ResidueRing D) = (↑(0 : ℕ) : ℕ∞) := by
    rw [pRank_residue_eq, h.pBasis.pRank_eq, Nat.card_fin]

  -- Perfection preserves wound reduction in the ambient field, where we can reframe.
  have hgood : P.action.WoundReduction (P.action.act (Unitriangular.map D.subtype P.basisChange)
      (D.subtype ∘ P.originalData)) := by
    obtain ⟨a, ha⟩ := exists_isPBasis hd
    rw [← P.action.map_act]
    exact (P.woundReduction h).map ⟨D.subtype, fun _ ↦ le_rfl⟩ ha (isPIndependent_field_empty p _)
  obtain ⟨f, hfg, ha⟩ := exists_algebraic_frame_of_isAlgClosed p
    (H := s.ground) (fun i ↦ hraw (P.originalData_mem i)) hgood
  let D' := D ⊔ Subfield.closure (Set.range (fun ij : Fin P.size × Fin P.size ↦ f ij.1 ij.2))
  have hD : FiniteSubfieldExtension D D' :=
    .adjoin (Set.finite_range _) (Set.forall_mem_range.mpr fun _ ↦ (ha ..).tower_top D)

  -- Perfection supplies the residue generation condition for rank descent.
  suffices hf : s.FullResidueRank s.ground by
    rw [DefectField.fullResidueRank_iff, s.completedField_ground, ← pRank_residueSubfield] at hf
    exact s.defect (exists_isPIndependent hf)
  refine fullResidueRank_of_frame P h le_rfl h.ground_le D' hD ?_ f hfg ?_ (fun i j ↦ (ha i j).tower_top _)
  · intro Q hp _
    rw [pRank_residueSubfield, ← hD.on_residue.pRank] at hd
    obtain ⟨a, ha⟩ := exists_isPBasis hd
    intro z hz
    exact ha.spanning.map_mem (residueSubfield D').subtype Q
      (fun y ↦ hp _ y.property) (fun i ↦ i.elim0) ⟨z, hz⟩
  · intro i j
    exact SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨(i, j), rfl⟩)

end OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
