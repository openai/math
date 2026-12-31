module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.CurveDense
import OAI.NumberTheory.Langlands.AG.CurveTopology
import OAI.NumberTheory.Langlands.AG.Split
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Spectral
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Reduced

/-! # Boundary on curves -/

open CategoryTheory

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open NumberTheory.Langlands.AG Space

variable {K : Type} [Field K]

section Perfect
variable [PerfectField K]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
lemma etale_finite (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] [Module.Finite K A] [IsReduced A] : Algebra.Etale K A := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  rw [Algebra.Etale.iff_exists_algEquiv_prod]
  exact ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi A).restrictScalars K,
    fun i => ⟨inferInstance, inferInstance⟩⟩

lemma etale_reduced {D : Space ℤ} {f : D ⟶ spec K} (hf : FiniteMap f) (hr : Reduced D) :
    Etale f := by
  obtain ⟨A, ⟨e⟩⟩ := hf.affine.isAffine (IsAffine.spec _)
  have : IsReduced A :=
    reduced_spec_iff.mp ((BaseStable.of_iso OpenImm e.hom).reduced hr)
  suffices h : Etale (e.hom ≫ f) from by
    simpa using (BaseStable.of_iso Etale e.inv).comp h
  obtain ⟨φ,he⟩ := Spec.map_surjective (e.hom ≫ f)
  let : Algebra K A := φ.hom.toRingHom.toAlgebra
  have h : FiniteMap (Spec.map φ) := he.symm ▸ (BaseStable.of_iso FiniteMap e.hom).comp hf
  have : Module.Finite K A := h.spec
  rw [← he]
  exact locally_spec.mpr (etale_finite K A)

public lemma Curve.boundary [ProperFiniteAPI ℤ] {C U : Space ℤ} {f : C ⟶ spec K}
    (hf : Curve f) {i : U ⟶ C} (hi : OpenImm i) (hd : DenseRange (ptMap i)) :
    Nonempty (EtaleBoundary f i) := by
  have := hf.proper.finiteType.noetherian
  have := pt_quasiSober C
  let D := C.red (Set.range (ptMap i))ᶜ
  have hs := hi.pt.isOpen_range.isClosed_compl
  have hc : ClosedImm D.ι := closedImm_red hs
  have hr : Set.range (ptMap D.ι) = (Set.range (ptMap i))ᶜ := range_red _
  have hfin : FiniteMap (D.ι ≫ f) := by
    have hdim : dim C ≤ 1 := by
      simpa using (hf.fibers (Field.toIsField K) .of_id_fst).dim_le
    have hs' := finite_of_isMax hs fun _ hx => pt_isMax_dim_one hdim fun h =>
      hx (generic_mem_dense hi.pt.isOpen_range hd h)
    have : Finite D.space.Pt := (Set.finite_range_iff hc.pt.injective).mp (hr.symm ▸ hs')
    exact (hc.finiteMap.proper.comp hf.proper).finite_of_specializes fun x =>
      ⟨x, specializes_refl _, Set.toFinite _⟩
  exact ⟨hd,_,_,hc,etale_reduced hfin (reduced_red _),hfin,hr.symm⟩

end Perfect

public lemma EtaleBoundary.split [IsAlgClosed K] {C U : Space ℤ} {f : C ⟶ spec K} {i : U ⟶ C}
    (b : EtaleBoundary f i) : Nonempty (SplitBoundary f i) := by
  obtain ⟨n,s,part,o⟩ := split_unramified b.etale.formallyUnramified b.finite.finiteType
  refine ⟨n, fun i => s i ≫ b.d, fun i => by rw [Category.assoc,o], ?_, ?_⟩
  · intro i j h
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    rw [ptMap_comp,ptMap_comp] at e
    exact h (part.uniq (b.closed.pt.injective e.symm))
  · rw [b.complement]
    refine le_antisymm ?_ (Set.iUnion_subset ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, x, rfl⟩ := part.cover z
      exact Set.mem_iUnion.mpr ⟨i, x, ptMap_comp ..⟩
    · rintro i _ ⟨x, rfl⟩
      exact ⟨_,(ptMap_comp ..).symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
