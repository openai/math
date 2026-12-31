module

public import OAI.NumberTheory.Langlands.AG.StalkDefs
public import OAI.NumberTheory.Langlands.AG.OpenDefs
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Stalk charts
-/

@[expose] public section

open CategoryTheory Topology

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

open Space

lemma point_le_closed [IsLocalRing A] (y : Y A) (p : PrimeSpectrum A) :
    point y p ≤ point y (IsLocalRing.closedPoint _) :=
  Specializes.map (IsLocalRing.specializes_closedPoint p) (continuous_point y)

lemma IsStalk.of_openImm {x : X.Pt} {s : X A} (hs : IsStalk x s)
    {f : X ⟶ Y} (hf : OpenImm f) (he : IsEmbedding (ptMap f)) :
    IsStalk (ptMap f x) (f.app s) where
  embedding := he.comp hs.embedding
  le p := ptMap_mono f (hs.le p)
  uniq φ ψ h := by
    apply hs.uniq
    apply (Space.mono_iff_injective f).mp hf.mono
    rwa [f.naturality, f.naturality]
  lift y hy := by
    obtain ⟨z, rfl⟩ := hf.exists_lift_point y (fun p =>
      Specializes.mem_open (hy p) hf.isOpen (Set.mem_range_self _))
    obtain ⟨φ, rfl⟩ := hs.lift z (fun p => he.isInducing.specializes_iff.mp (hy p))
    exact ⟨φ, (f.naturality _ _).symm⟩


lemma point_toAt_closed (p : PrimeSpectrum A) :
    point (X := Spec A) (toAt p) (IsLocalRing.closedPoint _) =
      (ptSpec A).symm p := by
  erw [point_spec, primeMap_toAt_closed]

set_option backward.isDefEq.respectTransparency.types false in
lemma isStalk_spec (p : PrimeSpectrum A) :
    IsStalk ((ptSpec A).symm p) (toAt p) where
  embedding := by
    have h : IsEmbedding (primeMap (toAt p)) :=
      PrimeSpectrum.localization_comap_isEmbedding _ p.asIdeal.primeCompl
    have e : point (X := Spec A) (toAt p) =
        (ptSpec A).symm ∘ primeMap (toAt p) := funext (point_spec _)
    rw [e]
    exact (ptSpec A).symm.isEmbedding.comp h
  le q := (point_le_closed _ q).trans_eq (point_toAt_closed p)
  uniq φ ψ h := by
    change toAt p ≫ φ = toAt p ≫ ψ at h
    exact (cancel_epi (toLoc p.asIdeal.primeCompl)).mp h
  lift {B} y hy := by
    change A ⟶ B at y
    have hy' (q : PrimeSpectrum B) : primeMap y q ≤ p := by
      simpa using (Space.ptSpec_le A).mpr (hy q)
    have hunit (a : p.asIdeal.primeCompl) : IsUnit (y.hom a) := by
      by_contra h
      obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
      exact a.2 (hy' ⟨I, hI.isPrime⟩ hm)
    exact exists_liftLoc _ y hunit


lemma isStalk_open {y : Y A} (h : OpenImm (ofPoint y))
    (he : IsEmbedding (ptMap (ofPoint y))) (p : PrimeSpectrum A) :
    IsStalk (point y p) (Y.map (toAt p) y) := by
  have hz := (isStalk_spec p).of_openImm h he
  rwa [ptMap_ofPoint, Homeomorph.apply_symm_apply] at hz

lemma isStalk_of_chart {y : Y A} (h : OpenImm (ofPoint y))
    (he : IsEmbedding (ptMap (ofPoint y))) {x : Y.Pt} (hx : x ∈ Set.range (point y)) :
    IsStalk x (stalkPoint x) := by
  obtain ⟨p, rfl⟩ := hx
  have e : point (Y.map (toAt p) y) (IsLocalRing.closedPoint _) = point y p := by
    rw [point_map, primeMap_toAt_closed]
  exact stalkData_spec ⟨atAlg p, inferInstance, Y.map (toAt p) y, e⟩ (isStalk_open h he p)

end OAI.NumberTheory.Langlands.AG
