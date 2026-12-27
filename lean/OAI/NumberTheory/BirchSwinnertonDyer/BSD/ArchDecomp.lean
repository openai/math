module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Complex conjugation and relative decomposition groups

At an infinite place `IPlace.localConj` generates the local absolute
Galois group and `IPlace.conj` generates the decomposition group. These
are identities at a complex place.

`Place.IsCompletionTower.galEquiv` identifies a local Galois group
with the corresponding subgroup of a global one (for Galois extensions
of number fields). See also LocalGlobal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open scoped PlaceNorm
open NumberField GalAbs

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

/-! ## Conjugation at infinite places -/

namespace IPlace
variable (v : IPlace K)

/-- Generator of local Galois at infinity: complex conjugation (or identity). -/
def localConj : GalAbs v.Completion :=
  conjAt v.Completion v.toComplex.toRingHom

/-- Global lift of complex conjugation (or identity). -/
def conj : GalAbs K := v.loc v.localConj

lemma localConj_sq : v.localConj ^ 2 = 1 := conjAt_sq _ _

lemma conj_sq : v.conj ^ 2 = 1 := by
  rw [conj, ← map_pow, localConj_sq, map_one]
lemma local_eq_or (σ : GalAbs v.Completion) : σ = 1 ∨ σ = v.localConj := by
  rw [localConj, ← smul_mk_eq_mk_iff]
  ext x
  rw [InfinitePlace.smul_apply]
  exact norm_algHom σ.symm.toAlgHom x

lemma conj_mem_decomp : v.conj ∈ v.decomp := ⟨_,rfl⟩

lemma decomp_pair {σ : GalAbs K} :
    σ ∈ v.decomp ↔ σ = 1 ∨ σ = v.conj := by
  constructor
  · rintro ⟨σ,rfl⟩
    rcases v.local_eq_or σ with rfl | rfl
    · exact .inl (map_one _)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact v.decomp.one_mem
    · exact v.conj_mem_decomp

lemma isConj_localConj (h : v.IsReal) :
    ComplexEmbedding.IsConj v.toComplex.toRingHom v.localConj :=
  isConj_conjAt (v.isReal_iff_complexCompletion.mp h)

lemma localConj_spec (h : v.IsReal) (x) :
    v.toComplex (v.localConj x) = star (v.toComplex x) :=
  (RingHom.congr_fun (v.isConj_localConj h) x).symm
lemma conj_spec (h : v.IsReal) (x) :
    v.complexClosure (v.conj x) = star (v.complexClosure x) := by
  rw [complexClosure_apply, conj, loc_apply, v.localConj_spec h,
    complexClosure_apply]

lemma isConj_conj (h : v.IsReal) :
    ComplexEmbedding.IsConj v.complexClosure.toRingHom v.conj :=
  RingHom.ext fun x => (v.conj_spec h x).symm

lemma localConj_eq_one_iff : v.localConj = 1 ↔ ¬v.IsReal := by
  refine ⟨fun e h => ?_, fun h =>
    conjAt_of_not_real (v.isReal_iff_complexCompletion.not.mp h)⟩
  have hc := v.localConj_spec h (v.toComplex.symm Complex.I)
  rw [e, AlgEquiv.one_apply, AlgEquiv.apply_symm_apply] at hc
  have := congrArg Complex.im hc
  norm_num at this

lemma conj_eq_one_iff : v.conj = 1 ↔ ¬v.IsReal := by
  rw [conj, ← map_one v.loc, v.loc_injective.eq_iff, localConj_eq_one_iff]

lemma ratInf_conj : ratInf.conj = qbarConj :=
  AlgEquiv.ext fun x => qbarComplex.injective
    ((ratInf.conj_spec ratInf.isReal_rat x).trans (qbarComplex_qbarConj x).symm)
instance : FiniteDimensional v.Completion (AlgebraicClosure v.Completion) :=
  have : FiniteDimensional ℝ (AlgebraicClosure v.Completion) :=
    .of_injective v.toComplex.toLinearMap v.toComplex.injective
  FiniteDimensional.right ℝ _ _

instance : FiniteDimensional ℝ (AlgebraicClosure ℝ) := by
  change FiniteDimensional ratInf.Completion (AlgebraicClosure ratInf.Completion)
  infer_instance

lemma card_two (h : v.IsReal) : Nat.card (GalAbs v.Completion) = 2 :=
  Nat.card_eq_two_iff.mpr ⟨1,v.localConj,
    fun e => v.localConj_eq_one_iff.mp e.symm h,
    Set.eq_univ_of_forall v.local_eq_or⟩

lemma subsingleton_gal (h : ¬v.IsReal) : Subsingleton (GalAbs v.Completion) := by
  have e σ : σ = (1 : GalAbs v.Completion) :=
    (v.local_eq_or σ).elim id fun hσ => hσ.trans (v.localConj_eq_one_iff.mpr h)
  exact ⟨fun σ τ => (e σ).trans (e τ).symm⟩

end IPlace

lemma Place.IsCompletionTower.restrict_localConj {v : IPlace K} {w : IPlace L}
    [NormedAlgebra v.Completion w.Completion] (h : v.IsCompletionTower w)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)
    (hw : w.IsReal) :
    restrict j w.localConj = v.localConj := by
  have := h.finiteDimensional
  refine (v.local_eq_or _).resolve_left (fun e => ?_)
  exact w.localConj_eq_one_iff.mp
    (restrict_injective j (e.trans (map_one _).symm)) hw

/-! ## Relative decomposition groups -/

namespace Place

variable (K)
omit [NumberField K] [Places K]

/-- Relative decomposition group. -/
def decompOver (w : Place L) : Subgroup Gal(L/K) :=
  MulAction.stabilizer Gal(L/K) w

lemma decompOver_fin (w : FPlace L) :
    (finite w).decompOver K = w.decompOver K :=
  (w.decompOver_eq_stabilizer K).symm

variable {K}

lemma mem_decompOver {w : Place L} {σ : Gal(L/K)} :
    σ ∈ w.decompOver K ↔ σ • w = w := Iff.rfl

end Place

namespace IPlace
variable (K)
omit [NumberField K] [Places K]

abbrev decompOver (w : IPlace L) := (Place.infinite w).decompOver K

variable {K}

lemma mem_decompOver {w : IPlace L} {σ : Gal(L/K)} :
    σ ∈ w.decompOver K ↔ σ • w = w :=
  Place.mem_decompOver.trans (iff_of_eq (Place.infinite.injEq _ _))

lemma decompOver_pair {w : IPlace L} {σ : Gal(L/K)} :
    σ ∈ w.decompOver K ↔ σ = 1 ∨ σ = w.conjOver K :=
  mem_decompOver.trans smul_eq_iff

end IPlace

namespace Place.IsCompletionTower

variable {v : Place K} {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

def extendAut (σ : w.decompOver K) : Gal(w.Completion/v.Completion) :=
  let e := w.autCompletionTo σ.val σ.property
  { e with
    commutes' := congrFun (v.dense.equalizer
      ((w.isometry_autCompletionTo _ _).continuous.comp (continuous_algebraMap _ _))
      (continuous_algebraMap _ _)
      (funext fun x => by
        simp only [Function.comp_apply, h.comm]
        exact (w.autCompletionTo_algebraMap _ _ _).trans
          (congrArg _ (σ.val.commutes x)))) }

lemma extendAut_apply (σ : w.decompOver K) (x) :
    h.extendAut σ (algebraMap L _ x) = algebraMap L _ (σ.val x) :=
  w.autCompletionTo_algebraMap _ _ _

lemma completionAut_ext (σ τ : Gal(w.Completion/v.Completion))
    (e : ∀ x, σ (algebraMap L _ x) = τ (algebraMap L _ x)) :
    σ = τ := by
  have := h.finiteDimensional
  have hc (g : Gal(w.Completion/v.Completion)) : Continuous g :=
    g.toLinearMap.continuous_of_finiteDimensional
  exact DFunLike.coe_injective (w.dense.equalizer (hc _) (hc _) (funext e))
lemma extendAut_mul (σ τ : w.decompOver K) :
    h.extendAut (σ * τ) = h.extendAut σ * h.extendAut τ :=
  h.completionAut_ext _ _ fun x => by
    rw [extendAut_apply, AlgEquiv.mul_apply, extendAut_apply, extendAut_apply]
    rfl

lemma extendAut_injective : Function.Injective h.extendAut := by
  intro σ τ e
  refine Subtype.ext (AlgEquiv.ext fun x => (algebraMap L w.Completion).injective ?_)
  rw [← h.extendAut_apply, ← h.extendAut_apply, e]

variable [IsGalois K L]

lemma card_decompOver :
    Nat.card (w.decompOver K) = Module.finrank v.Completion w.Completion :=
  (w.card_stabilizer K).trans h.finrank.symm

lemma isGalois : IsGalois v.Completion w.Completion := by
  have := h.finiteDimensional
  refine .of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [← h.card_decompOver]
    exact Nat.card_le_card_of_injective _ h.extendAut_injective

lemma extendAut_bijective : Function.Bijective h.extendAut := by
  classical
  have := h.finiteDimensional
  have := h.isGalois
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, h.card_decompOver, IsGalois.card_aut_eq_finrank]
  exact ⟨h.extendAut_injective,rfl⟩
/-- Restriction along the global-to-local embedding. -/
def galEquiv : Gal(w.Completion/v.Completion) ≃* w.decompOver K :=
  MulEquiv.symm
    { toEquiv := Equiv.ofBijective _ h.extendAut_bijective,
      map_mul' := h.extendAut_mul }

lemma galEquiv_symm (σ) : h.galEquiv.symm σ = h.extendAut σ := rfl

lemma galEquiv_apply (σ) (x) :
    algebraMap L w.Completion ((h.galEquiv σ).val x) =
      σ (algebraMap L w.Completion x) := by
  rw [← h.extendAut_apply, ← h.galEquiv_symm, MulEquiv.symm_apply_apply]

end Place.IsCompletionTower

namespace Place.IsCompletionTower
variable [IsGalois K L] {v : FPlace K} {w : FPlace L}
  [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma isGalois_fin : IsGalois v.Completion w.Completion := h.isGalois

def galEquiv_fin : Gal(w.Completion/v.Completion) ≃* w.decompOver K :=
  h.galEquiv.trans (MulEquiv.subgroupCongr (decompOver_fin K w))

lemma galEquiv_fin_apply (σ) (x) :
    algebraMap L w.Completion ((h.galEquiv_fin σ).val x) =
      σ (algebraMap L w.Completion x) :=
  h.galEquiv_apply σ x

lemma galEquiv_fin_symm_apply (σ) (x) :
    h.galEquiv_fin.symm σ (algebraMap L w.Completion x) =
      algebraMap L w.Completion (σ.val x) := by
  rw [← h.galEquiv_fin_apply, MulEquiv.apply_symm_apply]

end Place.IsCompletionTower

namespace Place.IsCompletionTower
variable [IsGalois K L] {v : IPlace K} {w : IPlace L}
  [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma isGalois_inf : IsGalois v.Completion w.Completion := h.isGalois

def galEquiv_inf : Gal(w.Completion/v.Completion) ≃* w.decompOver K :=
  h.galEquiv

lemma galEquiv_inf_apply (σ) (x) :
    algebraMap L w.Completion ((h.galEquiv_inf σ).val x) =
      σ (algebraMap L w.Completion x) :=
  h.galEquiv_apply σ x

lemma galEquiv_inf_symm_apply (σ) (x) :
    h.galEquiv_inf.symm σ (algebraMap L w.Completion x) =
      algebraMap L w.Completion (σ.val x) := by
  rw [← h.galEquiv_inf_apply, MulEquiv.apply_symm_apply]

end Place.IsCompletionTower

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
