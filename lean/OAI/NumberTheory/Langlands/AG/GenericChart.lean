module

public import OAI.NumberTheory.Langlands.AG.GenericDimension
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import Mathlib.FieldTheory.Perfect

import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.IntegralChart
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-! # Generically étale coordinates over a perfect field -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {K : Type} [Field K] [PerfectField K] [Algebra k K]

omit [CommRing k] [Algebra k K] in
lemma exists_smooth_away (R : Type) [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] :
    ∃ r : R, r ≠ 0 ∧ Algebra.Smooth K (Localization.Away r) := by
  have : Algebra.IsSmoothAt K (⊥ : Ideal R) := by
    change Algebra.FormallySmooth K (Localization.AtPrime (⊥ : Ideal R))
    have hf : IsField (Localization.AtPrime (⊥ : Ideal R)) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    let := hf.toField
    have : Algebra.EssFiniteType K (Localization.AtPrime (⊥ : Ideal R)) :=
      .comp K R _
    infer_instance
  have : Algebra.FinitePresentation K R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal R)

variable {X : Space k} {x : X ⟶ Spec (CommAlgCat.of k K)}

lemma smooth_open (ht : FiniteType x) (hr : Reduced X) (hi : IrreducibleSpace X.Pt) :
    ∃ (Y : Space k) (u : Y ⟶ X), OpenImm u ∧ Nonempty Y.Pt ∧ Smooth (u ≫ x) := by
  have := ht.representable.scheme
  obtain ⟨z⟩ := (inferInstance : Nonempty X.Pt)
  obtain ⟨c,hc⟩ := Chart.cover z
  have := c.isDomain_of_irreducible hr ⟨_,hc⟩
  obtain ⟨φ,e⟩ := Spec.map_surjective (c.ι ≫ x)
  let : Algebra K c.A := φ.hom.toRingHom.toAlgebra
  have hl : LocallyFiniteType (Spec.map φ) := by
    rw [e]
    exact (c.openImm.locally _).comp ht.locallyFiniteType
  have : Algebra.FiniteType K c.A := hl.spec
  obtain ⟨r,hn,hs⟩ := exists_smooth_away (K := K) c.A
  refine ⟨_,_,(openImm_toAway r).comp c.openImm, ?_, ?_⟩
  · obtain ⟨p,_⟩ := exists_primeMap_toAway (s := r) (p := ⊥) hn
    exact ⟨(ptSpec _).symm p⟩
  · rw [Category.assoc, ← e, ← Spec.map_comp]
    refine locally_spec.mpr ?_
    have h : ((φ ≫ toAway r).hom.toRingHom : K →+* Localization.Away r) =
        algebraMap K _ := (IsScalarTower.algebraMap_eq K c.A _).symm
    exact show (φ ≫ toAway r).hom.toRingHom.Smooth from
      h.symm ▸ RingHom.smooth_algebraMap.mpr hs

public lemma generic_chart (ht : FiniteType x) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    {d : ℕ} (hd : dim X = d) :
    ∃ (U : Space k) (u : U ⟶ X) (t : U ⟶ AffSpace (Spec (CommAlgCat.of k K)) (Fin d)),
      OpenImm u ∧ Nonempty U.Pt ∧ Etale t ∧ u ≫ x = t ≫ AffSpace.π _ _ := by
  obtain ⟨Y,u,hu,⟨p⟩,hs⟩ := smooth_open ht hr hi
  obtain ⟨n,A,z,t,hz,hp,he,e⟩ := Smooth.coordinates hs p
  have := pt_quasiSober (Spec A)
  have hn : Nonempty (Spec A).Pt := ⟨(ptSpec _).symm hp.choose⟩
  have ho := hz.comp hu
  have hK := Field.toIsField K
  have sq : IsPullback (𝟙 _) (t ≫ AffSpace.π _ _) (t ≫ AffSpace.π _ _) (𝟙 _) :=
    .of_id_fst
  have : d = n := by
    have h := ((ho.dim_eq ht hK hn).trans hd).symm.trans
      ((Etale.coordinates he) hK sq).dim_eq
    exact_mod_cast h
  subst n
  exact ⟨_,_,_,ho,hn,he,by rw [Category.assoc,e]⟩

end OAI.NumberTheory.Langlands.AG
