module

public import OAI.NumberTheory.Langlands.GeomAPI

public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.GeoAPI

import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.InductionLoc
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.ClosureHom.Split
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# Geometric induction

On restriction to a finite splitting field the induced representation breaks up
as a direct sum indexed by embeddings. Apply the API for geometricity and
labels under restriction.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Analysis.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]

section Local

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]

omit [IsUltrametricDist L] in
private theorem exists_localSplit (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom K L)
    [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Isometry f.base) :
    ∃ (M : Type) (_ : NontriviallyNormedField M) (_ : LocalFld M) (_ : IsUltrametricDist M)
        (ι : Type) (_ : Finite ι) (g : ClosureHom K M) (t : ι → ClosureHom L M),
      Nonempty ι ∧ Isometry g.base ∧ (∀ i, Isometry (t i).base) ∧
      ((X.galInd f).galRes g).Iso (pi fun i => X.galRes (t i)) := by
  let := normedAlgebraOfIsometry f.base hf
  have hfin := f.base.finite_of_continuous_local hf.continuous
  have : FiniteDimensional K L := hfin
  obtain ⟨M, t, hM, ht, hi, hc, hI, hn, -⟩ := f.exists_splitting hfin (AlgClosure K)
  refine ⟨M, inferInstance, inferInstance, inferInstance, _, hI, .of (algebraMap K M),
    t, hn, ?_, fun i => ?_, X.galInd_split f hfin _ t ht hi hc⟩
  · exact isometry_algebraMap _ _
  · let e : L →ₐ[K] M := ⟨(t i).base, RingHom.ext_iff.mp (ht i)⟩
    exact isometry_of_isAlgebraic e

private theorem localGeometric_galInd_iff' [PeriodRings] [GeoAPI]
    (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom K L)
    [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Isometry f.base) :
    (X.galInd f).LocalGeometric ↔ X.LocalGeometric := by
  obtain ⟨M, _, _, _, ι, _, g, t, _, hg, ht, e⟩ := exists_localSplit X f hf
  rw [← localGeometric_galRes_iff g hg, e.localGeometric_iff, localGeometric_pi_iff]
  simp only [localGeometric_galRes_iff _ (ht _), forall_const]

end Local

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]

private theorem exists_globalSplit (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom F L)
    (τ : F →+* QpBar p) :
    let I := {σ : L →+* QpBar p // σ.comp f.base = τ}
    ∃ (M : Type) (_ : Field M) (_ : NumberField M)
        (g : ClosureHom F M) (t : I → ClosureHom L M) (θ : M →+* QpBar p),
      Nonempty I ∧ θ.comp g.base = τ ∧ (∀ i, θ.comp (t i).base = i.1) ∧
      ((X.galInd f).galRes g).Iso (pi fun i => X.galRes (t i)) := by
  let := τ.toAlgebra
  obtain ⟨M, t, hM, ht, hi, hc, hI, hn, he⟩ := f.exists_splitting f.finite (QpBar p)
  refine ⟨M, inferInstance, NumberField.of_module_finite F M, .of (algebraMap F M), t,
    algebraMap M _, hn, ?_, he, X.galInd_split f f.finite _ t ht hi hc⟩
  exact (IsScalarTower.algebraMap_eq F M (QpBar p)).symm

variable [PeriodRings]

private theorem arithWeight_galInd' (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom F L)
    (h : ∀ (τ : F →+* QpBar p) [Fintype {σ : L →+* QpBar p // σ.comp f.base = τ}],
      (X.galInd f).ht τ = ∑ σ : {σ : L →+* QpBar p // σ.comp f.base = τ}, X.ht σ.1) :
    (X.galInd f).arithWeight = X.arithWeight := by
  classical
  let := f.base.toAlgebra
  have hd : Module.finrank ℚ F * f.base.degree = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ F L
  simp only [arithWeight, h, Multiset.sum_sum, Int.cast_sum, dim_galInd _ _ f.finite]
  rw [Nat.cast_mul, ← mul_assoc (Module.finrank ℚ F : ℚ), ← Nat.cast_mul, hd,
    Fintype.sum_fiberwise (fun σ : L →+* QpBar p => σ.comp f.base) (fun σ => ((X.ht σ).sum : ℚ))]

variable [GeoAPI] [IndFrobAPI]

private theorem geometric_galInd_iff' (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom F L) :
    (X.galInd f).Geometric ↔ X.Geometric := by
  have h (v : FinPlace F) : ((X.galInd f).loc v).LocalGeometric ↔
      ∀ w : v.over f.base, (X.loc w.1).LocalGeometric := by
    rw [(X.loc_galInd f v).localGeometric_iff, localGeometric_pi_iff]
    exact forall_congr' fun w =>
      localGeometric_galInd_iff' _ _ (FinPlace.mapBar_isometry _ _)
  constructor
  · intro hX
    exact ⟨(X.isContinuous_galInd_iff f f.finite).mp hX.isContinuous,
      (X.finitelyRamified_galInd_iff f).mp hX.finitelyRamified, fun w =>
      (h _).mp (hX.loc _) ⟨w, (FinPlace.mem_over ..).mpr rfl⟩⟩
  · intro hX
    exact ⟨(X.isContinuous_galInd_iff f f.finite).mpr hX.isContinuous,
      hX.finitelyRamified.galInd f, fun v => (h v).mpr fun w => hX.loc _⟩

private theorem ht_galInd' {X : FRep (QpBar p) (AbsGal L)} (hX : X.Geometric)
    (f : ClosureHom F L) (τ : F →+* QpBar p)
    [Fintype {σ : L →+* QpBar p // σ.comp f.base = τ}] :
    (X.galInd f).ht τ = ∑ σ : {σ : L →+* QpBar p // σ.comp f.base = τ}, X.ht σ.1 := by
  obtain ⟨M, _, _, g, t, θ, -, h, ht, e⟩ := exists_globalSplit X f τ
  conv_lhs => rw [← h]
  rw [← ((geometric_galInd_iff' X f).mpr hX).ht_galRes, e.ht,
    ht_pi (fun i => hX.galRes (t i))]
  simp only [hX.ht_galRes, ht]

public theorem indGeomAPI : IndGeomAPI where
  localGeometric_galInd_iff := localGeometric_galInd_iff'
  geometric_galInd_iff := geometric_galInd_iff'
  ht_galInd := ht_galInd'
  arithWeight_galInd hX f := arithWeight_galInd' _ f (ht_galInd' hX f)

end OAI.NumberTheory.Langlands.FRep
