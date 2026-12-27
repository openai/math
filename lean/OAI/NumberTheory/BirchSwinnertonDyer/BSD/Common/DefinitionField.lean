module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Field of definition of a point
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open MulAction IntermediateField Topology

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace Sch

variable (X : Sch K)

/-- Fixed field of the stabilizer, a field of definition and
in the Galois case the smallest one. -/
def definitionField (x : X.pts L) : IntermediateField K L :=
  fixedField (stabilizer Gal(L/K) x)

lemma mem_definitionField (x : X.pts L) (z : L) :
    z ∈ X.definitionField x ↔ ∀ σ : Gal(L/K), σ • x = x → σ z = z :=
  mem_fixedField_iff _ _

lemma exists_definitionField (x : X.pts L) :
    ∃ y, X.extend (X.definitionField x) L y = x := by
  apply X.exists_extend_eq_of_fixed
  intro z h
  have : z ∈ X.definitionField x := by
    rw [X.mem_definitionField]
    intro σ hσ
    let τ : Gal(L/(X.definitionField x)) :=
      AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun y =>
        (X.mem_definitionField x _).mp y.2 σ hσ)
    exact h τ hσ
  exact ⟨⟨z, this⟩, rfl⟩

lemma fixingSubgroup_le_stabilizer_extend (E : IntermediateField K L) (y : X.pts E) :
    E.fixingSubgroup ≤ stabilizer Gal(L/K) (X.extend E L y) := by
  intro σ hσ
  change σ • X.mapPts E.val y = _
  have h : σ.toAlgHom.comp E.val = E.val :=
    AlgHom.ext <| fun z => (E.mem_fixingSubgroup_iff σ).mp hσ _ z.2
  rw [X.smul_pts, X.mapPts_mapPts, h]
  rfl

lemma fixingSubgroup_definitionField (x : X.pts L) :
    (X.definitionField x).fixingSubgroup = stabilizer Gal(L/K) x := by
  apply le_antisymm
  · obtain ⟨y, hy⟩ := X.exists_definitionField x
    simpa only [hy] using X.fixingSubgroup_le_stabilizer_extend _ y
  · intro σ hσ
    exact (mem_fixingSubgroup_iff _ _).mpr (fun z hz =>
      (X.mem_definitionField x _).mp hz σ hσ)

variable [IsGalois K L]

lemma exists_extend_iff (x : X.pts L) (E : IntermediateField K L) :
    (∃ y, X.extend E L y = x) ↔ X.definitionField x ≤ E := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (fixedField_le (X.fixingSubgroup_le_stabilizer_extend E y)).trans
      (InfiniteGalois.fixedField_fixingSubgroup E).le
  · intro h
    obtain ⟨y, hy⟩ := X.exists_definitionField x
    exact ⟨X.mapPts (inclusion h) y,
      (X.mapPts_mapPts (inclusion h) E.val y).trans hy⟩

lemma finiteDimensional_definitionField (m : X.Model)
    [AlgebraicGeometry.LocallyOfFiniteType m.obj.hom] (x : X.pts L) :
    FiniteDimensional K (X.definitionField x) := by
  rw [← InfiniteGalois.isOpen_iff_finite, X.fixingSubgroup_definitionField]
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1) (X.gal_eventually_smul m x)

end Sch

namespace GS

variable (G : GS K)

/-- Fixed field of the stabilizer. -/
def definitionField (x : G.pts L) : IntermediateField K L :=
  G.space.definitionField x

lemma mem_definitionField (x : G.pts L) (z : L) :
    z ∈ G.definitionField x ↔ ∀ σ : Gal(L/K), σ • x = x → σ z = z :=
  G.space.mem_definitionField x z

lemma exists_definitionField (x : G.pts L) :
    ∃ y, G.extend (G.definitionField x) L y = x :=
  G.space.exists_definitionField x

lemma fixingSubgroup_definitionField (x : G.pts L) :
    (G.definitionField x).fixingSubgroup = stabilizer Gal(L/K) x :=
  G.space.fixingSubgroup_definitionField x

lemma exists_extend_iff [IsGalois K L] (x : G.pts L) (E : IntermediateField K L) :
    (∃ y, G.extend E L y = x) ↔ G.definitionField x ≤ E :=
  G.space.exists_extend_iff x E

instance [IsGalois K L] [h : G.LocallyFiniteType] (x : G.pts L) :
    FiniteDimensional K (G.definitionField x) := by
  obtain ⟨m, hm⟩ := h.exists_model
  exact G.space.finiteDimensional_definitionField m x

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
