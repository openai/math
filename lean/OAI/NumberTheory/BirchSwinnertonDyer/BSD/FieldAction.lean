module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Galois action on places and complex conjugation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [NumberField L] [Places L] [Algebra K L]

namespace FPlace

instance : SMul Gal(L/K) (FPlace L) where
  smul σ w := equivPrime.symm ⟨σ • w.asIdeal, inferInstance, by
    rw [← Ideal.smul_bot σ]
    exact (MulAction.injective σ).ne w.toPrime.ne_bot⟩

lemma asIdeal_inj {w u : FPlace L} : w.asIdeal = u.asIdeal ↔ w = u :=
  ⟨fun h => equivPrime.injective (HeightOneSpectrum.ext h), by rintro rfl; rfl⟩

lemma asIdeal_smul (σ : Gal(L/K)) (w : FPlace L) :
    (σ • w).asIdeal = σ • w.asIdeal :=
  congrArg HeightOneSpectrum.asIdeal (equivPrime.apply_symm_apply _)

instance : MulAction Gal(L/K) (FPlace L) where
  one_smul w := asIdeal_inj.mp <| by rw [asIdeal_smul, one_smul]
  mul_smul σ τ w := asIdeal_inj.mp <| by
    rw [asIdeal_smul, asIdeal_smul, asIdeal_smul, mul_smul]

lemma mem_decompOver {w : FPlace L} {σ : Gal(L/K)} :
    σ ∈ w.decompOver K ↔ σ • w = w := by
  rw [← asIdeal_inj, asIdeal_smul]
  rfl

end FPlace

namespace IPlace

instance : MulAction Gal(L/K) (IPlace L) :=
  equivInfinite.mulAction _

lemma toInfinite_inj {w u : IPlace L} : w.toInfinite = u.toInfinite ↔ w = u :=
  equivInfinite.injective.eq_iff

lemma toInfinite_smul (σ : Gal(L/K)) (w : IPlace L) :
    (σ • w).toInfinite = σ • w.toInfinite :=
  equivInfinite.apply_symm_apply _

end IPlace

namespace Place

instance : SMul Gal(L/K) (Place L) where
  smul σ
    | .finite v => .finite (σ • v)
    | .infinite v => .infinite (σ • v)

lemma smul_finite (σ : Gal(L/K)) (v : FPlace L) :
    σ • Place.finite v = Place.finite (σ • v) := rfl

lemma smul_infinite (σ : Gal(L/K)) (v : IPlace L) :
    σ • Place.infinite v = Place.infinite (σ • v) := rfl

instance : MulAction Gal(L/K) (Place L) where
  one_smul v := by cases v <;> simp only [smul_finite, smul_infinite, one_smul]
  mul_smul σ τ v := by cases v <;> simp only [smul_finite, smul_infinite, mul_smul]

end Place

section ComplexConjugation
open ComplexEmbedding

variable (k : Type*) {M : Type*} [Field k] [Field M] [Algebra k M] (i : M →+* ℂ)

open Classical in
/-- Complex conjugation if it exists; identity otherwise. -/
def conjAt : Gal(M/k) :=
  if h : ∃ σ : Gal(M/k), IsConj i σ then h.choose else 1

lemma conjAt_cases :
    IsConj i (conjAt k i) ∨ conjAt k i = 1 ∧ ¬ ∃ σ : Gal(M/k), IsConj i σ := by
  unfold conjAt
  split
  · rename_i h; exact .inl h.choose_spec
  · exact .inr ⟨rfl, by assumption⟩

variable {k i}

lemma conjAt_eq {σ : Gal(M/k)} (h : IsConj i σ) : conjAt k i = σ := by
  rcases conjAt_cases k i with h' | ⟨_,hn⟩
  · exact h'.ext h
  · exact (hn ⟨_,h⟩).elim

lemma isConj_conjAt [IsGalois k M] (h : IsReal (i.comp (algebraMap k M))) :
    IsConj i (conjAt k i) := by
  obtain ⟨σ,hσ⟩ := exists_comp_symm_eq_of_comp_eq i (conjugate i) h.symm
  have hc : IsConj i σ.symm := hσ.symm
  rwa [conjAt_eq hc]

lemma conjAt_of_not_real (h : ¬IsReal (i.comp (algebraMap k M))) :
    conjAt k i = 1 := by
  rcases conjAt_cases k i with hc | ⟨hc,_⟩
  · exact (h hc.isReal_comp).elim
  exact hc

variable (k i)

lemma conjAt_sq : conjAt k i ^ 2 = 1 := by
  rcases conjAt_cases k i with hc | ⟨hc,_⟩
  · rw [sq]
    exact AlgEquiv.ext (isConj_apply_apply hc)
  · simp [hc]

variable {k i}

lemma smul_mk_eq_mk_iff {σ : Gal(M/k)} :
    σ • InfinitePlace.mk i = InfinitePlace.mk i ↔ σ = 1 ∨ σ = conjAt k i := by
  rw [← MulAction.mem_stabilizer_iff, InfinitePlace.mem_stabilizer_mk_iff]
  constructor
  · exact Or.imp id (fun h => (conjAt_eq h).symm)
  · rintro (rfl | rfl)
    · exact .inl rfl
    rcases conjAt_cases k i with hc | ⟨hc,_⟩
    · exact .inr hc
    · exact .inl hc

private lemma unique_other {G : Type*} [One G] {x y : G}
    (h : ∀ z, z = 1 ∨ z = x ↔ z = 1 ∨ z = y) : x = y :=
  ((h x).mp (.inr rfl)).elim
    (fun hx => ((h y).mpr (.inr rfl)).elim (fun hy => hx.trans hy.symm) Eq.symm) id

variable (k)

lemma conjAt_congr {j : M →+* ℂ} (h : InfinitePlace.mk i = InfinitePlace.mk j) :
    conjAt k i = conjAt k j :=
  unique_other fun σ => by rw [← smul_mk_eq_mk_iff, h, smul_mk_eq_mk_iff]

end ComplexConjugation

namespace IPlace

/-- Real place. -/
abbrev IsReal (w : IPlace L) := w.toInfinite.IsReal

lemma mk_complexEmbedding (w : IPlace L) :
    InfinitePlace.mk w.complexEmbedding = w.toInfinite := by
  ext x
  exact w.norm_complexEmbedding x

lemma isReal_iff (w : IPlace L) :
    w.IsReal ↔ ComplexEmbedding.IsReal w.complexEmbedding := by
  rw [← InfinitePlace.isReal_mk_iff, mk_complexEmbedding]

lemma isReal_rat (w : IPlace ℚ) : w.IsReal := by
  rw [isReal_iff, ComplexEmbedding.isReal_iff]
  exact Subsingleton.elim _ _

variable (K)

/-- Relative complex conjugation; generates the stabilizer.
At a place over a complex place the value is `1`. -/
def conjOver (w : IPlace L) : Gal(L/K) :=
  conjAt K w.complexEmbedding

lemma conjOver_sq (w : IPlace L) : w.conjOver K ^ 2 = 1 :=
  conjAt_sq K _

variable {K}

lemma smul_eq_iff {w : IPlace L} {σ : Gal(L/K)} :
    σ • w = w ↔ σ = 1 ∨ σ = w.conjOver K := by
  rw [← toInfinite_inj, toInfinite_smul, ← mk_complexEmbedding, smul_mk_eq_mk_iff]
  rfl

lemma conjOver_smul (σ : Gal(L/K)) (w : IPlace L) :
    (σ • w).conjOver K = σ * w.conjOver K * σ⁻¹ := by
  apply unique_other
  intro τ
  rw [← smul_eq_iff, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul, smul_eq_iff,
    mul_assoc, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul,
    ← eq_mul_inv_iff_mul_eq, mul_one, mul_inv_cancel, eq_mul_inv_iff_mul_eq]

variable (K) [NumberField K] [Places K]

lemma toInfinite_below (w : IPlace L) :
    (w.below K).toInfinite = w.toInfinite.comap (algebraMap K L) :=
  equivInfinite.apply_symm_apply _

lemma isReal_below_iff (w : IPlace L) :
    (w.below K).IsReal ↔ ComplexEmbedding.IsReal
      (w.complexEmbedding.comp (algebraMap K L)) := by
  rw [IsReal, toInfinite_below, ← mk_complexEmbedding,
    InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]

variable {K}

lemma conjOver_of_not_real {w : IPlace L} (h : ¬(w.below K).IsReal) :
    w.conjOver K = 1 :=
  conjAt_of_not_real ((w.isReal_below_iff K).not.mp h)

variable [IsGalois K L]

lemma isConj_conjOver {w : IPlace L} (h : (w.below K).IsReal) :
    ComplexEmbedding.IsConj w.complexEmbedding (w.conjOver K) :=
  isConj_conjAt ((w.isReal_below_iff K).mp h)

lemma conjOver_eq_one_iff {w : IPlace L} (h : (w.below K).IsReal) :
    w.conjOver K = 1 ↔ w.IsReal := by
  rw [(isConj_conjOver h).ext_iff, ComplexEmbedding.isConj_one_iff, isReal_iff]

end IPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
