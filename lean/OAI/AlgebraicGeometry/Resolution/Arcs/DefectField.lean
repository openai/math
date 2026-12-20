module

public import Mathlib.FieldTheory.Perfect
public import OAI.Analysis.Nonarchimedean.PotentArc
public import OAI.Analysis.Nonarchimedean.Reduction
public import OAI.Analysis.Nonarchimedean.Saturation.Ultrapower
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.RingTheory.Frobenius.PBasis
public import OAI.RingTheory.Frobenius.ResidueBasis
public import OAI.RingTheory.Frobenius.ResidueExtension
import OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach
import OAI.Analysis.Nonarchimedean.Saturation.PBasis
import OAI.RingTheory.Frobenius.Completion
import OAI.RingTheory.Frobenius.Field

/-!
# Residue p-rank defect and the coordinate fields

The rational field and its saturated extension are subfields of a common
ambient field. We track the residue p-rank after adjoining all the original
coordinates to successive base fields and completing. The induction removes a
coordinate while preserving full residue p-rank in this completion. At the
last step this would give full rank in the original field, contrary to the defect.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

/-- A field with residue rank defect and no potent arc, together with a saturated
extension. Both are represented as subfields of `Z`. -/
structure DefectField (p n : ℕ) (Z : Type u) [NormedField Z] [IsUltrametricDist Z] where
  /-- The perfect ground field containing elements of every positive norm. -/
  ground : Subfield Z
  /-- The rational field. -/
  rational : Subfield Z
  /-- Its metric ultrapower, stable under diagonalization. -/
  ultrapower : Subfield Z
  coordinates : Fin n → Z
  saturation : Saturation Z
  residueRank : ℕ
  /-- Integral lifts of a p-basis of the residue field. -/
  markers : Fin residueRank → UnitBall rational
  ground_le : ground ≤ rational
  coordinates_mem : ∀ i, coordinates i ∈ rational
  perfect : PerfectRing ground p
  radii : AllRadii ground
  dense_eq : (Subfield.closure (ground ∪ Set.range coordinates)).topologicalClosure = rational
  pBasis : IsPBasis p (fun i ↦ (⟨coordinates i, coordinates_mem i⟩ : rational))
  defect : ¬ ∃ a : Fin n → ResidueRing rational, IsPIndependent p a
  no_potent_arc : ¬ ∃ f : rational →+* PowerSeries rational, IsPotentArc 1 f
  rational_le : rational ≤ ultrapower
  diagonalStable : saturation.DiagonalStable ultrapower
  isMetricUltrapower : Saturation.IsMetricUltrapower (Subfield.inclusion rational_le)
  markers_mem : ∀ i, ((markers i : rational) : Z) ∈ Subring.closure (ground ∪ Set.range coordinates)
  markers_pBasis : IsPBasis p (fun i ↦ ResidueRing.mk (markers i))

namespace DefectField

section Coordinates

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type}

/-! ## Generated rings and fields -/

def marker (i : Fin s.residueRank) : Z :=
  (s.markers i : s.rational)

def coordinateRing (X : ι → Z) : Subring Z :=
  Subring.closure (s.ground ∪ Set.range X)

def allCoordinateRing : Subring Z :=
  s.coordinateRing s.coordinates

def coordinateField (X : ι → Z) : Subfield Z :=
  Subfield.closure (s.ground ∪ Set.range X)

def generatedField (D : Subfield Z) : Subfield Z :=
  Subfield.closure (D ∪ Set.range s.coordinates)

/-- Adjoin all the original coordinates to `D` and take the closure in `Z`. -/
def completedField (D : Subfield Z) : Subfield Z :=
  (s.generatedField D).topologicalClosure

/-- A subfamily of the original coordinates, raised individually to powers of Frobenius. -/
def PoweredCoordinates (X : ι → Z) : Prop :=
  ∃ (e : ι ↪ Fin n) (a : ι → ℕ), ∀ i, X i = s.coordinates (e i) ^ p ^ a i

/-- The intermediate field `D` has the powered coordinates `X` as p-basis. -/
structure CoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop where
  powered : s.PoweredCoordinates X
  mem : ∀ i, X i ∈ D
  pBasis : IsPBasis p (fun i ↦ (⟨X i, mem i⟩ : D))
  ground_le : s.ground ≤ D
  le : D ≤ s.ultrapower

/-- The completed field has residue p-rank at least the original dimension. -/
def FullResidueRank (D : Subfield Z) : Prop :=
  ∃ a : Fin n → ResidueRing (s.completedField D), IsPIndependent p a

/-- A coordinate basis in a spherically complete field with infinite residue field. -/
structure CompleteCoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CoordinateBasis X D where
  full : s.FullResidueRank D
  sphericallyComplete : SphericallyComplete D
  infinite : Infinite (ResidueRing D)

/-- A complete coordinate basis in a subfield closed under diagonalization. -/
structure AdmissibleBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CompleteCoordinateBasis X D where
  diagonalStable : s.saturation.DiagonalStable D

/-! ## Inclusions and completeness -/

variable (X : ι → Z) (D : Subfield Z)

theorem ground_le_coordinateRing : s.ground.toSubring ≤ s.coordinateRing X :=
  fun _ ha ↦ Subring.subset_closure (.inl ha)

theorem mem_coordinateRing (i : ι) : X i ∈ s.coordinateRing X :=
  Subring.subset_closure (.inr ⟨_, rfl⟩)

theorem coordinates_mem_allCoordinateRing (i : Fin n) : s.coordinates i ∈ s.allCoordinateRing :=
  s.mem_coordinateRing _ _

theorem marker_mem_allCoordinateRing (i : Fin s.residueRank) : s.marker i ∈ s.allCoordinateRing :=
  s.markers_mem i

theorem norm_marker (i : Fin s.residueRank) : ‖s.marker i‖ ≤ 1 :=
  (s.markers i).norm_le

theorem allCoordinateRing_le : s.allCoordinateRing ≤ s.rational.toSubring :=
  Subring.closure_le.mpr (Set.union_subset s.ground_le (Set.range_subset_iff.mpr s.coordinates_mem))

theorem coordinateRing_le_coordinateField : s.coordinateRing X ≤ (s.coordinateField X).toSubring :=
  Subring.closure_le.mpr Subfield.subset_closure

theorem coordinateField_le_iff : s.coordinateField X ≤ D ↔ s.coordinateRing X ≤ D.toSubring :=
  Subfield.closure_le.trans Subring.closure_le.symm

theorem le_generatedField : D ≤ s.generatedField D :=
  fun _ ha ↦ Subfield.subset_closure (.inl ha)

theorem coordinates_mem_generatedField (i : Fin n) : s.coordinates i ∈ s.generatedField D :=
  Subfield.subset_closure (.inr ⟨_, rfl⟩)

theorem generatedField_le_iff (H : Subfield Z) :
    s.generatedField D ≤ H ↔ D ≤ H ∧ ∀ i, s.coordinates i ∈ H :=
  Subfield.closure_le.trans <| Set.union_subset_iff.trans <|
    and_congr_right' Set.range_subset_iff

theorem generatedField_le_completedField : s.generatedField D ≤ s.completedField D :=
  (s.generatedField D).le_topologicalClosure

theorem le_completedField : D ≤ s.completedField D :=
  le_trans (s.le_generatedField D) (s.generatedField_le_completedField D)

theorem coordinates_mem_completedField (i : Fin n) : s.coordinates i ∈ s.completedField D :=
  s.generatedField_le_completedField D (s.coordinates_mem_generatedField D i)

theorem isClosed_completedField : IsClosed (s.completedField D : Set Z) :=
  (s.generatedField D).isClosed_topologicalClosure

theorem completedField_le {H : Subfield Z} (h : D ≤ H) (hr : ∀ i, s.coordinates i ∈ H)
    (hc : IsClosed (H : Set Z)) : s.completedField D ≤ H :=
  (s.generatedField D).topologicalClosure_minimal ((s.generatedField_le_iff D H).mpr ⟨h, hr⟩) hc

theorem completedField_mono : Monotone s.completedField :=
  fun _ _ h ↦ s.completedField_le _ (h.trans (s.le_completedField _))
      (s.coordinates_mem_completedField _) (s.isClosed_completedField _)

theorem completedField_ground : s.completedField s.ground = s.rational :=
  s.dense_eq

theorem rational_le_completedField (h : s.ground ≤ D) : s.rational ≤ s.completedField D :=
  s.completedField_ground ▸ s.completedField_mono h

def inclusion : D →+* s.completedField D :=
  Subfield.inclusion (s.le_completedField D)

def completedCoordinate (i : Fin n) : s.completedField D :=
  ⟨_, s.coordinates_mem_completedField D i⟩

instance : Fact (D ≤ s.completedField D) := ⟨s.le_completedField D⟩

instance : Fact (s.ground ≤ s.rational) := ⟨s.ground_le⟩
instance : Fact (s.rational ≤ s.ultrapower) := ⟨s.rational_le⟩

instance [CompleteSpace Z] : CompleteSpace (s.completedField D) :=
  (s.isClosed_completedField D).completeSpace_coe

instance [CompleteSpace Z] : CompleteSpace s.rational := by rw [← s.completedField_ground]; infer_instance

instance : SphericallyComplete s.ultrapower :=
  s.diagonalStable.sphericallyComplete

theorem completedField_le_ultrapower (h : D ≤ s.ultrapower) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le D h (fun i ↦ s.rational_le (s.coordinates_mem i))
    (completeSpace_coe_iff_isComplete.mp (inferInstanceAs (CompleteSpace s.ultrapower))).isClosed

instance : AllRadii s.ground := s.radii

theorem radii_of_le (h : s.ground ≤ D) : AllRadii D := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
  exact ⟨Subfield.inclusion h x, hx⟩

instance : AllRadii s.rational :=
  s.radii_of_le s.rational s.ground_le

instance : AllRadii s.ultrapower :=
  s.radii_of_le s.ultrapower (s.ground_le.trans s.rational_le)

instance [AllRadii D] : AllRadii (s.completedField D) := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := D) r hr
  exact ⟨s.inclusion D x, hx⟩

theorem poweredCoordinates_self : s.PoweredCoordinates s.coordinates :=
  ⟨.refl _, fun _ ↦ 0, by simp⟩

variable {s X D}

theorem PoweredCoordinates.mem_allCoordinateRing (h : s.PoweredCoordinates X) (i : ι) :
    X i ∈ s.allCoordinateRing := by
  obtain ⟨e, a, he⟩ := h
  rw [he]
  exact pow_mem (s.coordinates_mem_allCoordinateRing _) _

theorem PoweredCoordinates.coordinateRing_le (h : s.PoweredCoordinates X) :
    s.coordinateRing X ≤ s.allCoordinateRing :=
  Subring.closure_le.mpr (Set.union_subset (s.ground_le_coordinateRing _)
      (Set.range_subset_iff.mpr h.mem_allCoordinateRing))

variable [Finite ι]

theorem CoordinateBasis.coordinateField_le (h : s.CoordinateBasis X D) : s.coordinateField X ≤ D :=
  Subfield.closure_le.mpr (Set.union_subset h.ground_le (Set.range_subset_iff.mpr h.mem))

theorem CoordinateBasis.coordinateRing_le (h : s.CoordinateBasis X D) : s.coordinateRing X ≤ D.toSubring :=
  (s.coordinateField_le_iff X D).mp h.coordinateField_le

theorem CoordinateBasis.rational_le (h : s.CoordinateBasis X D) : s.rational ≤ s.completedField D :=
  s.rational_le_completedField D h.ground_le

theorem CoordinateBasis.allCoordinateRing_le (h : s.CoordinateBasis X D) :
    s.allCoordinateRing ≤ (s.completedField D).toSubring :=
  fun _ hx ↦ h.rational_le (s.allCoordinateRing_le hx)

theorem CoordinateBasis.completedField_le (h : s.CoordinateBasis X D) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le_ultrapower D h.le

theorem CoordinateBasis.radii (h : s.CoordinateBasis X D) : AllRadii D :=
  s.radii_of_le D h.ground_le

theorem CoordinateBasis.coordinateRing_ind (h : s.CoordinateBasis X D) (T : Subring D)
    (hk : ∀ x : D, (x : Z) ∈ s.ground → x ∈ T)
    (hX : ∀ x : D, (x : Z) ∈ Set.range X → x ∈ T)
    (x : D) (hx : (x : Z) ∈ s.coordinateRing X) : x ∈ T := by
  have H : s.coordinateRing X ≤ T.map D.subtype := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · exact fun a ha ↦ ⟨⟨a, h.ground_le ha⟩, hk _ ha, rfl⟩
    · exact Set.range_subset_iff.mpr fun i ↦ ⟨⟨_, h.mem i⟩, hX _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := H hx
  exact (show y = x from Subtype.ext he) ▸ hy

end Coordinates

/-! ## Extending p-bases to completed fields -/

section Bases

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {ι : Type} [Finite ι]
variable {s : DefectField p n Z} {X : ι → Z} {D : Subfield Z}
    {κ : Type} [Finite κ] {x : κ → s.rational}

theorem CoordinateBasis.monomialBound_map (h : s.CoordinateBasis X D) {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (Subfield.inclusion h.rational_le ∘ x) c :=
  .of_map (Subfield.inclusion h.completedField_le) (fun _ ↦ rfl)
      (s.isMetricUltrapower.hasNormApproximation.monomialBound hx)

theorem CoordinateBasis.iInf {D : ℕ → Subfield Z} (h : ∀ i, s.CoordinateBasis X (D i)) (ha : Antitone D) :
    s.CoordinateBasis X (⨅ i, D i) where
  powered := (h 0).powered
  mem i := Subfield.mem_iInf.mpr fun j ↦ (h j).mem i
  pBasis := isPBasis_iInf D ha.directed_ge X (fun j ↦ (h j).mem) (fun j ↦ (h j).pBasis)
  ground_le := le_iInf fun i ↦ (h i).ground_le
  le := iInf_le_of_le 0 (h 0).le

variable [Fact p.Prime] [CharP Z p]

theorem CoordinateBasis.exists_orthonormalPBasis [SphericallyComplete D] (h : s.CoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.radii
  exact exists_isOrthonormalPBasis_spherical h.pBasis.pRank_eq

theorem CompleteCoordinateBasis.exists_orthonormalPBasis (h : s.CompleteCoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.sphericallyComplete
  exact h.toCoordinateBasis.exists_orthonormalPBasis

variable [CompleteSpace Z]

theorem CoordinateBasis.pBasis_map (h : s.CoordinateBasis X D) (hx : IsPBasis p x) :
    IsPBasis p (Subfield.inclusion h.rational_le ∘ x) := by
  rw [isPBasis_iff]
  constructor
  · exact .of_map (Subfield.inclusion h.completedField_le) (s.isMetricUltrapower.pBasis hx).independent
      (RingHom.injective _)
  let u := Set.range (Subfield.inclusion h.rational_le ∘ x)
  have hclosed : IsClosed (pField p u : Set (s.completedField D)) := by
    have heq : (pField p u : Set (s.completedField D)) =
        Set.range (pSum p (Subfield.inclusion h.rational_le ∘ x)) := Set.ext fun _ ↦ mem_pField_range
    rw [heq]
    exact isClosed_range_pSum ..
  have hE : ∀ a : s.rational, Subfield.inclusion h.rational_le a ∈ pField p u :=
    hx.spanning.map_mem_pField _ (fun i ↦ subset_pField ⟨i, rfl⟩)
  have hD : ∀ a : D, s.inclusion D a ∈ pField p u :=
    h.pBasis.spanning.map_mem_pField _ (fun i ↦ hE ⟨_,
        s.allCoordinateRing_le (h.powered.mem_allCoordinateRing i)⟩)
  have H : s.completedField D ≤ (pField p u).map (s.completedField D).subtype :=
    s.completedField_le D (fun a ha ↦ ⟨_, hD ⟨a, ha⟩, rfl⟩)
      (fun i ↦ ⟨_, hE ⟨_, s.coordinates_mem i⟩, rfl⟩)
      ((s.isClosed_completedField D).isClosedEmbedding_subtypeVal.isClosedMap _ hclosed)
  intro a
  obtain ⟨z, hz, he⟩ := H a.property
  exact (show z = a from Subtype.ext he) ▸ mem_pField_range.mp hz

theorem CoordinateBasis.pBasis_completedField (h : s.CoordinateBasis X D) :
    IsPBasis p (s.completedCoordinate D) :=
  (show Subfield.inclusion h.rational_le ∘ (fun i ↦ ⟨_, s.coordinates_mem i⟩) = s.completedCoordinate D from rfl) ▸
    h.pBasis_map s.pBasis

end Bases

/-!
## Passing full residue rank to smaller subfields

A finite extension of bases gives a finite extension of their completed coordinate
fields. In particular full residue rank descends to a subfield of finite index.
More generally it descends if the old residue field is generated over its p-th
powers by residues from a finite extension of the new completed field.
-/

open OAI.Analysis.Nonarchimedean.NormedSpace

section Finite

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z] {p : ℕ}

variable {n : ℕ} {s : DefectField p n Z} {C D : Subfield Z}
    {ι : Type} [Finite ι] {X : ι → Z}
    [CompleteSpace Z]

theorem finiteExtension_completedField (h : FiniteSubfieldExtension C D) :
    FiniteSubfieldExtension (s.completedField C) (s.completedField D) := by
  have he : FiniteSubfieldExtension (s.completedField C) (s.completedField C ⊔ D) :=
      h.extend (s.le_completedField C)
  have hc : IsClosed (↑(s.completedField C ⊔ D) : Set Z) := by
    obtain ⟨_, _⟩ := he
    exact (completeSpace_coe_iff_isComplete.mp
      (finiteDimensional_complete (s.completedField C) (↥(s.completedField C ⊔ D)))).isClosed
  have heq : s.completedField D = s.completedField C ⊔ D := le_antisymm
    (s.completedField_le D le_sup_right (fun i ↦ he.le (s.coordinates_mem_completedField C i)) hc)
    (sup_le (s.completedField_mono h.le) (s.le_completedField D))
  rwa [heq]

variable [Fact p.Prime] [CharP Z p]

omit [CompleteSpace Z] in
theorem fullResidueRank_iff : s.FullResidueRank C ↔ n ≤ pRank p (residueSubfield (s.completedField C)) := by
  rw [← pRank_residueSubfield]
  exact ⟨fun ⟨_, ha⟩ ↦ by simpa only [Nat.card_fin] using ha.card_le_pRank,
    fun h ↦ exists_isPIndependent h⟩

variable [Fact (C ≤ D)] [FiniteDimensional C D]

theorem FullResidueRank.of_finite_extension (h : s.FullResidueRank D) : s.FullResidueRank C := by
  rwa [fullResidueRank_iff, ← (finiteExtension_completedField (s := s) (.mk C D)).on_residue.pRank,
    ← fullResidueRank_iff]

theorem AdmissibleBasis.of_finite_extension (h : s.AdmissibleBasis X D) (ha : s.saturation.DiagonalStable C)
    (hr : s.coordinateRing X ≤ C.toSubring) : s.AdmissibleBasis X C where
  powered := h.powered
  mem i := hr (s.mem_coordinateRing X i)
  ground_le := (s.ground_le_coordinateRing X).trans hr
  le := (Fact.out : C ≤ D).trans h.le
  pBasis := by
    apply IsPIndependent.isPBasis
    · exact .of_map (Subfield.inclusion (Fact.out : C ≤ D)) h.pBasis.independent
        (RingHom.injective _)
    · rw [← (FiniteSubfieldExtension.mk C D).pRank, h.pBasis.pRank_eq]
  full := h.full.of_finite_extension
  sphericallyComplete := ha.sphericallyComplete
  infinite := (FiniteSubfieldExtension.mk C D).reduction_infinite h.infinite
  diagonalStable := ha

end Finite

section

variable {p : ℕ} [Fact p.Prime] {Z : Type u} [Field Z]
variable [CharP Z p] {A T : Subfield Z}

private theorem pRank_le_of_generates (h : T ≤ A)
    (gen : ∀ P : Subfield Z, (∀ z ∈ A, z ^ p ∈ P) → T ≤ P → A ≤ P) :
    pRank p A ≤ pRank p T := by
  rcases eq_or_ne (pRank p T) ⊤ with he | he
  · exact he.symm ▸ le_top
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank he
  let y := Subfield.inclusion h ∘ x
  rw [hx.pRank_eq]
  refine IsPSpanning.pRank_le_card (x := y) ?_
  rw [isPSpanning_iff_pField_eq_top]
  let P := (pField p (Set.range y)).map A.subtype
  have hp : ∀ z ∈ A, z ^ p ∈ P :=
    fun z hz ↦ ⟨_, pow_mem_pField _ _ (⟨z, hz⟩ : A), rfl⟩
  have ht : ∀ a : T, (a : Z) ∈ P :=
    hx.spanning.map_mem T.subtype P (fun a ↦ hp _ (h a.property))
      (fun i ↦ ⟨_, subset_pField ⟨i, rfl⟩, rfl⟩)
  refine top_unique fun a _ ↦ ?_
  obtain ⟨v, hv, he⟩ := gen P hp (fun z hz ↦ ht ⟨_, hz⟩) a.property
  exact (show v = a from Subtype.ext he) ▸ hv

end

variable {p n : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p]

variable {s : DefectField p n Z} {C D : Subfield Z}

/-- A criterion for descent of full residue p-rank. We suppose:
* the residue of the enlarged old base `D'` is p-generated, in compositum,
  by the residue of `s.completedField C` (where `C` is the proposed new base);
* the residue of `s.completedField D` is p-generated, in compositum, by that of `D'` and
  of a finite extension `T` of `s.completedField C`.

Then fullness descends. -/
theorem descend_fullResidueRank (h : s.FullResidueRank D) (hCD : C ≤ D)
    (D' T : Subfield Z) (hD : FiniteSubfieldExtension D D') (hT :
        FiniteSubfieldExtension (s.completedField C) T)
    (gD : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield D', z ^ p ∈ P) →
      residueSubfield (s.completedField C) ≤ P → residueSubfield D' ≤ P)
    (gL : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield (s.completedField D), z ^ p ∈ P) →
      residueSubfield D' ≤ P → residueSubfield T ≤ P → residueSubfield (s.completedField D) ≤ P) :
    s.FullResidueRank C := by
  -- The residue compositum is p-generated by the residue of T,
  -- and finite over the residue of the completed field over D.
  have hL := hD.on_residue.extend (residueSubfield_mono (s.le_completedField D))
  have he := hL.trans (hT.on_residue.extend ((residueSubfield_mono
      (s.completedField_mono hCD)).trans hL.le))
  rw [fullResidueRank_iff, ← he.pRank] at h
  rw [fullResidueRank_iff, ← hT.on_residue.pRank]
  refine h.trans (pRank_le_of_generates le_sup_right fun P hp ht ↦ ?_)
  have hd : residueSubfield D' ≤ P := gD _ (fun z hz ↦ hp z
    (SetLike.le_def.mp (le_sup_right.trans le_sup_left) hz)) (hT.on_residue.le.trans ht)
  have hl := gL _ (fun z hz ↦ hp z (he.le hz)) hd ht
  exact sup_le (sup_le hl hd) ht

end DefectField
end OAI.AlgebraicGeometry.Resolution.Arcs
