module

public import OAI.DifferentialTopology.Handles.DiskCollars

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/--
A disk covering the boundary of a disk cylinder with one face removed. Its boundary maps onto
the boundary of the missing face.
-/
structure CoversBoundary (t : timeParameter) (k : unitDisk E → unitDisk E × timeParameter) :
    Prop where
  continuousInjection : ContinuousInjection k
  range_iff : ∀ z, z ∈ range k ↔ z.1 ∈ range sphereToDisk ∨ z.2 = unitInterval.symm t
  boundary_eq : ∀ x, k (sphereToDisk x) = (sphereToDisk x, t)
  endpoint_iff : ∀ x, (k x).2 = t ↔ x ∈ range sphereToDisk

lemma coversBoundary_top : ∃ k, CoversBoundary (E := E) 0 k := by
  have e : GluedEmbeddings (cylinderSlice (unitSphere E) 1) sphereToDisk (Prod.map sphereToDisk id) (cylinderSlice (unitDisk E) 1) := by
    refine ⟨(continuousInjection_sphereToDisk _).prod (.identity _), cylinderSlice_continuousInjection _ _,?_⟩
    intro z y
    exact ⟨fun h => ⟨z.1, Prod.ext rfl (congr_arg Prod.snd h).symm,
      congr_arg Prod.fst h⟩, by rintro ⟨v, rfl, rfl⟩; rfl⟩
  obtain ⟨k, d, m, n⟩ := (radialCollar_compactPushout E).into e
  refine ⟨k, d,?_,?_,?_⟩
  · intro z
    rw [unitInterval.symm_zero]
    constructor
    · rintro ⟨u, rfl⟩
      rcases (radialCollar_compactPushout E).cover u with ⟨w, rfl⟩|⟨w, rfl⟩
      · rw [m]; exact .inl ⟨w.1, rfl⟩
      · rw [n]; exact .inr rfl
    · rintro (⟨x, h⟩|h)
      · exact ⟨_, (m (x, z.2)).trans (Prod.ext h rfl)⟩
      · exact ⟨_, (n z.1).trans (Prod.ext rfl h.symm)⟩
  · intro x; rw [← radialCollar_top, m, radialCollar_top]; rfl
  intro x
  constructor
  · intro h
    rcases (radialCollar_compactPushout E).cover x with ⟨⟨w, t⟩, rfl⟩|⟨w, rfl⟩
    · rw [m] at h
      simp at h
      exact ⟨w, by rw [h, radialCollar_top]⟩
    · rw [n] at h
      exact False.elim (one_ne_zero h)
  rintro ⟨w, rfl⟩
  rw [← radialCollar_top, m]; rfl

lemma coversBoundary_bottom : ∃ k, CoversBoundary (E := E) 1 k := by
  obtain ⟨d, h⟩ := coversBoundary_top (E := E)
  let t := (Homeomorph.refl (unitDisk E)).prodCongr unitInterval.symmHomeomorph
  refine ⟨t ∘ d, h.continuousInjection.join (.of_homeomorph _), fun z => ?_,?_,?_⟩
  · obtain ⟨x, rfl⟩ := t.surjective z
    rw [range_comp, t.injective.mem_set_image, h.range_iff]
    simp [t, Prod.map]
  · intro x; rw [comp_apply, h.boundary_eq]; simp [t]
  · intro x; rw [← h.endpoint_iff]; simp [t, Prod.map]

abbrev diskCylinder (E : Type) [NormedAddCommGroup E] := unitDisk E × timeParameter
def isEndpoint (t : timeParameter) := t = 0 ∨ t = 1

lemma endpoint_iff {t} (d : isEndpoint t) (s) :
    isEndpoint s ↔ s = t ∨ s = unitInterval.symm t := by
  rcases d with rfl|rfl <;> simp [isEndpoint]; tauto

lemma diskCylinder_boundary {t k} (d : isEndpoint t) (e : CoversBoundary (E := E) t k) :
    GluedEmbeddings sphereToDisk sphereToDisk (cylinderSlice _ t) k ∧ CompactRadialBody (range (cylinderSlice _ t) ∪ range k) ∧
    ∀ z, z ∈ range (cylinderSlice _ t) ∪ range k ↔ z.1 ∈ range sphereToDisk ∨ isEndpoint z.2 := by
  have r (z : diskCylinder E) : z ∈ range (cylinderSlice _ t) ↔ z.2 = t :=
    ⟨by rintro ⟨_, rfl⟩; rfl, fun h => ⟨z.1, Prod.ext rfl h.symm⟩⟩
  have f (z) : z ∈ range (cylinderSlice _ t) ∪ range k ↔ z.1 ∈ range sphereToDisk ∨ isEndpoint z.2 := by
    rw [mem_union, r, e.range_iff, endpoint_iff d]; tauto
  refine ⟨⟨cylinderSlice_continuousInjection _ _, e.continuousInjection,?_⟩,?_, f⟩
  · intro z w
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := (e.endpoint_iff w).mp (congr_arg Prod.snd h.symm)
      rw [e.boundary_eq] at h
      exact ⟨x, congr_arg Prod.fst h.symm, rfl⟩
    · rintro ⟨x, rfl, rfl⟩; exact (e.boundary_eq x).symm
  convert ((RadialBody.disk E).prod RadialBody.radialBody_interval).compactRadialBody using 1
  ext z; exact f z

end DifferentialTopology.Handles

end

end

end OAI
