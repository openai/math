module

public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
# Finite covers from finite étale morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate.IsFiniteCover
open _root_.Topology Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p : X → Y}

lemma proper (hp : IsFiniteCover p) : IsProperMap p := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hp.continuous, ?_, fun y => (hp.finite y).isCompact⟩
  choose s hs op e using hp.isBundle.exists_trivialization
  have cov : TopologicalSpace.IsOpenCover (fun y => ⟨s y,op y⟩) :=
    top_unique fun y _ => (le_iSup (fun y => (⟨s y,op y⟩ : TopologicalSpace.Opens Y)) y) (hs y)
  rw [cov.isClosedMap_iff_restrictPreimage]
  intro y
  obtain ⟨u,hu,-⟩ := e y
  change IsClosedMap ((s y).restrictPreimage p)
  rw [show (s y).restrictPreimage p = Prod.fst ∘ u from funext fun x => Subtype.ext (hu x).symm]
  have : Finite (p ⁻¹' {y}) := (hp.finite y).to_subtype
  exact isClosedMap_fst_of_compactSpace.comp u.isClosedMap

lemma of_proper [T2Space X] (hp : IsProperMap p) (hl : IsLocalHomeomorph p) :
    IsFiniteCover p := by
  have h (x : X) : ∃ φ : OpenPartialHomeomorph X Y, x ∈ φ.source ∧ φ = p := by
    obtain ⟨φ,h,e⟩ := hl x
    exact ⟨φ,h,e.symm⟩
  have fin (y : Y) : (p ⁻¹' {y}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph _ (Set.Subset.refl _) (fun x _ => h x))
  exact ⟨fun y => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (fin y) (fun x _ => h x), fin⟩

lemma compose [T2Space X] {q : Y → Z} (hq : IsFiniteCover q) (hp : IsFiniteCover p) :
    IsFiniteCover (q ∘ p) :=
  of_proper (hq.proper.comp hp.proper)
    (hq.isCoveringMap.isLocalHomeomorph.comp hp.isCoveringMap.isLocalHomeomorph)

lemma t2Space_ET [T2Space Y] (hp : IsFiniteCover p) : T2Space X := by
  constructor
  intro x y h
  by_cases e : p x = p y
  · exact hp.isCoveringMap.isSeparatedMap x y e h
  obtain ⟨s,t,hs,ht,hx,hy,d⟩ := t2_separation e
  exact ⟨_,_,hs.preimage hp.continuous,ht.preimage hp.continuous,hx,hy,d.preimage _⟩

end BSD.Plate.IsFiniteCover

variable {R S : Type} [CommRing R] [CommRing S]

theorem BSD.Common.Sch.NatHom.IsEtCover.top {X Y : Sch R} [IsSeparated Y.scheme.hom]
    {u : X ⟶ Y} (hu : u.IsEtCover) (σ : R →+* ℂ) : IsFiniteCover (u.app σ) := by
  obtain ⟨_,_⟩ := hu
  have : IsSeparated X.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have := X.t2Space_pt σ
  exact .of_proper (u.isProperMap_app σ) (u.isLocalHomeomorph_app σ)

open Sch

theorem RingHom.IsEtCover.top {f : R →+* S} (hf : f.IsEtCover) :
    IsFiniteCover (webMap f) := by
  let u : spec (algebraMap ℤ S) ⟶ spec (algebraMap ℤ R) := specMap f (Subsingleton.elim _ _)
  have hu : u.IsEtCover := (isEtCover_specMap _ _).mpr hf
  have := isSeparated_spec_hom (algebraMap ℤ R)
  exact (specAbsHomeo R).isHomeomorph.isFiniteCover.compose
    ((hu.top _).compose (specAbsHomeo S).symm.isHomeomorph.isFiniteCover)

end OAI.NumberTheory.BirchSwinnertonDyer
