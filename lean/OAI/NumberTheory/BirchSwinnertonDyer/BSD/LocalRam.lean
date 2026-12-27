module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.SimpleModule.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Valuations and unramified extensions of local fields

* `LocalFld.val_algebraMap`, `ord_algebraMap`: scale by ramification index.
* `LocalFld.val_norm`, `ord_norm`: norm scales by residue degree.
* `LocalFld.etale_iff`: the integer extension is étale iff unramified.
* `LocalFld.ur`: unramified extension of degree n.
* `exists_norm_eq_of_inertia_fixed`: elements fixed by inertia in the
  algebraic closure have norm in the value group of the base.

Use `open scoped LocalNorm LocalIntAlgebra` for algebraic closures,
intermediate fields and algebra structures on local integers. Mind the
potential diamond from `IsLocalRing.ResidueField.algebraOfIsIntegral`
overriding algebra structures (especially for intermediate fields over
residue fields); you can turn it off locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open scoped LocalIntAlgebra LocalNorm
open IsDedekindDomain IsLocalRing

variable (F E : Type*)
    [NontriviallyNormedField F] [LocalFld F] [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E]

attribute [local instance] LocalFld.finiteDimensional

attribute [local instance] LocalInt.scalarTower

instance : Module.Finite (LocalInt F) (LocalInt E) :=
  IsIntegralClosure.finite _ F E _

instance : Module.IsTorsionFree (LocalInt F) (LocalInt E) :=
  Module.isTorsionFree_iff_faithfulSMul.mpr
    ((faithfulSMul_iff_algebraMap_injective ..).mpr (LocalInt.isometry_algebraMap F E).injective)

instance (F : Type*) [NormedField F] [IsUltrametricDist F] (L : Type*) [Field L] [Algebra F L] :
    Module.IsTorsionFree (LocalInt F) L :=
  Module.isTorsionFree_iff_faithfulSMul.mpr ((faithfulSMul_iff_algebraMap_injective ..).mpr
    ((algebraMap F L).injective.comp Subtype.val_injective))

lemma LocalInt.finrank :
    Module.finrank (LocalInt F) (LocalInt E) = Module.finrank F E :=
  IsIntegralClosure.rank ..

open Classical in
abbrev residueDegreeAtPair {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) (q : Ideal S) : ℕ :=
  if h : q.comap (algebraMap R S) = p then
    letI := Ideal.Quotient.algebraQuotientOfLEComap h.ge
    Module.finrank (R ⧸ p) (S ⧸ q)
  else 0

lemma inertiaDeg'_eq_localDeg :
    residueDegreeAtPair (maximalIdeal (LocalInt F)) (maximalIdeal (LocalInt E)) =
      localDeg F E := by
  rw [residueDegreeAtPair, _root_.dite_eq_left (Ideal.over_def _ _).symm]
  rfl

lemma ramificationIdx'_eq_localRam :
    (maximalIdeal (LocalInt F)).ramificationIdx' (maximalIdeal (LocalInt E)) =
      localRam F E := by
  symm
  let p := maximalIdeal (LocalInt F)
  let q := maximalIdeal (LocalInt E)
  let : Unique (p.primesOver (LocalInt E)) :=
    { default := Ideal.primesOver.mk p q
      uniq := fun Q => Subtype.ext (eq_maximalIdeal (inferInstance : Q.1.IsMaximal)) }
  have h := p.sum_ramification_inertia_eq_finrank (LocalInt E)
  rw [Fintype.sum_unique, LocalInt.finrank] at h
  change q.ramificationIdx (LocalInt F) * q.inertiaDeg (LocalInt F) = _ at h
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q] at h
  rw [localRam_eq_iff, Ideal.ramificationIdx'_eq_ramificationIdx p q (LocalFld.prime F).ne_bot]
  exact h.symm

namespace LocalFld

lemma val_algebraMap (x : F) :
    val E (algebraMap F E x) = val F x ^ localRam F E := by
  have : (prime E).asIdeal.LiesOver (prime F).asIdeal :=
    inferInstanceAs ((maximalIdeal (LocalInt E)).LiesOver (maximalIdeal (LocalInt F)))
  rw [← ramificationIdx'_eq_localRam]
  exact (HeightOneSpectrum.valuation_liesOver E (prime F) (prime E) x).symm

lemma norm_norm_eq (x : E) :
    ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  rw [← norm_algebraMap' (AlgebraicClosure F), Algebra.norm_eq_prod_embeddings, norm_prod]
  simp_rw [norm_algHom]
  rw [Finset.prod_const, Finset.card_univ, AlgHom.card]

lemma val_norm (x : E) :
    val F (Algebra.norm F x) = val E x ^ localDeg F E := by
  rw [← pow_left_inj₀ zero_le zero_le (NeZero.ne (localRam F E))]
  rw [← val_algebraMap, ← pow_mul, mul_comm, localRam_mul_localDeg, ← map_pow,
    val_eq_val, norm_algebraMap', norm_norm_eq, norm_pow]

open Multiplicative WithZero

lemma ord_algebraMap (x : Fˣ) :
    ord E (Units.map (algebraMap F E).toMonoidHom x) = (ord F x) ^ localRam F E := by
  rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord, toAdd_pow,
    ← smul_neg, exp_nsmul, ← val_eq_exp_neg_ord]
  exact val_algebraMap F E x

lemma ord_norm (x : Eˣ) :
    ord F (Units.map (Algebra.norm F) x) = (ord E x) ^ localDeg F E := by
  rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord, toAdd_pow,
    ← smul_neg, exp_nsmul, ← val_eq_exp_neg_ord]
  exact val_norm F E x

lemma norm_pow_finrank (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] (x : Eˣ) :
    ‖(x : E)‖ ^ Module.finrank ℚ_[p] E =
      (Nat.card (LocalRes E) : ℝ) ^ (-(ord E x).toAdd) := by
  let y := Units.map (Algebra.norm ℚ_[p]) x
  rw [← norm_norm_eq]
  change ‖(y : ℚ_[p])‖ = _
  rw [Padic.norm_eq_zpow_neg_valuation y.ne_zero, ← ord_padic p y,
    card_localRes_eq_pow ℚ_[p] E, card_localRes_padic, Nat.cast_pow,
    show y = Units.map (Algebra.norm ℚ_[p]) x from rfl, ord_norm,
    toAdd_pow, ← smul_neg, nsmul_eq_mul, zpow_mul, zpow_natCast]

lemma map_maximalIdeal :
    (maximalIdeal (LocalInt F)).map (algebraMap (LocalInt F) (LocalInt E)) =
      maximalIdeal (LocalInt E) ^ localRam F E := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  rw [← (span_eq_maximalIdeal F).mpr hπ, Ideal.map_span, Set.image_singleton]
  ext x
  rw [Ideal.mem_span_singleton, mem_pow_iff, LocalInt.dvd_iff]
  rw [← LocalInt.norm_coe, ← LocalInt.norm_coe, ← val_le_val]
  rw [LocalInt.coe_algebraMap, val_algebraMap, hπ, ← exp_nsmul]
  simp

lemma map_maximalIdeal_of_unramified (h : localRam F E = 1) :
    (maximalIdeal (LocalInt F)).map (algebraMap (LocalInt F) (LocalInt E)) =
      maximalIdeal (LocalInt E) := by
  rw [map_maximalIdeal, h, pow_one]

lemma exists_norm_eq (h : localRam F E = 1) (x : E) :
    ∃ y : F, ‖x‖ = ‖y‖ := by
  obtain ⟨y,hy⟩ := val_surjective F (val E x)
  exact ⟨y,by rw [← norm_algebraMap' E y, ← val_eq_val, val_algebraMap, h, pow_one, hy]⟩

end LocalFld

open IntermediateField
variable (L : IntermediateField F (AlgebraicClosure F))

private lemma exists_restrict [FiniteDimensional F L] :
    ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L,
      (GalAbs.restrict i).range = L.fixingSubgroup := by
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective L.val
  exact ⟨i,by rw [GalAbs.range_restrict, hi, fieldRange_val]⟩

lemma localInertia_le_fixing_iff [FiniteDimensional F L] :
    localInertia F ≤ L.fixingSubgroup ↔ localRam F L = 1 := by
  obtain ⟨i,hi⟩ := exists_restrict F L
  rw [← hi]
  exact localInertia_le_iff (E := L) i

variable {F} in
lemma exists_norm_eq_of_inertia_fixed (x : AlgebraicClosure F)
    (hx : ∀ σ ∈ localInertia F, σ x = x) :
    ∃ y : F, ‖x‖ = ‖y‖ := by
  have : FiniteDimensional F F⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hu : localRam F F⟮x⟯ = 1 := by
    rw [← localInertia_le_fixing_iff, ← le_iff_le, adjoin_simple_le_iff, mem_fixedField_iff]
    exact hx
  exact LocalFld.exists_norm_eq F F⟮x⟯ hu ⟨x,mem_adjoin_simple_self F x⟩

namespace LocalFld

variable (n : ℕ+)

/-- The unramified extension of degree `n`. -/
def ur : IntermediateField F (AlgebraicClosure F) :=
  fixedField ((ZHat.evalMul n).comp (localDegreeMap F)).ker

lemma fixing_ur :
    (ur F n).fixingSubgroup = ((ZHat.evalMul n).comp (localDegreeMap F)).ker :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_,isClosed_eq ((ZHat.evalMul n).comp (localDegreeMap F)).continuous continuous_const⟩

instance : FiniteDimensional F (ur F n) := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixing_ur]
  exact (isOpen_discrete {1}).preimage ((ZHat.evalMul n).comp (localDegreeMap F)).continuous

lemma finrank_ur : Module.finrank F (ur F n) = n := by
  obtain ⟨i,hi⟩ := exists_restrict F (ur F n)
  rw [← GalAbs.index_range_restrict (L := ur F n) i, hi, fixing_ur]
  exact (Subgroup.index_comap_of_surjective (ZHat.evalMul n).ker (f := (localDegreeMap F).toMonoidHom)
    (localDegreeMap_surjective F)).trans (index_evalMul_ker n)

lemma inertia_le_fixing_ur : localInertia F ≤ (ur F n).fixingSubgroup := by
  rw [fixing_ur]
  intro σ h
  change ZHat.evalMul n (localDegreeMap F σ) = 1
  rw [localDegreeMap_eq_one_iff.mpr h, map_one]

lemma localRam_ur : localRam F (ur F n) = 1 :=
  (localInertia_le_fixing_iff ..).mp (inertia_le_fixing_ur F n)

instance : Normal F (ur F n) := by unfold ur; infer_instance

lemma localDeg_ur : localDeg F (ur F n) = n := by
  have h := localRam_mul_localDeg F (ur F n)
  rw [localRam_ur, one_mul, finrank_ur] at h
  exact h

lemma ur_le_iff [FiniteDimensional F L] :
    ur F n ≤ L ↔ n.val ∣ localDeg F L := by
  conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup L, le_iff_le, fixing_ur]
  obtain ⟨i,hi⟩ := exists_restrict F L
  rw [← hi]
  constructor
  · intro h
    have h1 := h (show GalAbs.restrict i (localFrob L) ∈ _ from ⟨_,rfl⟩)
    change ZHat.evalMul n (localDegreeMap F _) = 1 at h1
    erw [localDegreeMap_restrict (E := L) i, localDegreeMap_frob] at h1
    change ZHat.eval n (localDeg F L • 1) = 0 at h1
    rwa [nsmul_one, map_natCast, ZMod.natCast_eq_zero_iff] at h1
  · rintro ⟨k,hk⟩ _ ⟨σ,rfl⟩
    change ZHat.evalMul n (localDegreeMap F _) = 1
    erw [localDegreeMap_restrict (E := L) i, hk, mul_comm, pow_mul]
    exact (evalMul_eq_one_iff n _).mpr ⟨_,rfl⟩

lemma ur_le_ur_iff (m : ℕ+) : ur F n ≤ ur F m ↔ n.val ∣ m.val := by
  rw [ur_le_iff, localDeg_ur]

lemma eq_ur [FiniteDimensional F L] (h : localRam F L = 1) :
    L = ur F ⟨localDeg F L, localDeg_pos F L⟩ := by
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq
  · exact (ur_le_iff ..).mpr dvd_rfl
  · rw [finrank_ur, ← localRam_mul_localDeg, h, one_mul]
    rfl

attribute [local instance] LocalInt.scalarTower_trans

section
attribute [-instance] ResidueField.algebraOfIsIntegral

lemma exists_ur_res (S : Set (LocalRes (AlgebraicClosure F))) [Finite S] :
    ∃ n : ℕ+, S ⊆ Set.range (algebraMap (LocalRes (ur F n)) _) := by
  let A := adjoin (LocalRes F) S
  have : FiniteDimensional (LocalRes F) A :=
    finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : Finite A := Module.finite_of_finite (LocalRes F)
  let d : ℕ+ := ⟨Module.finrank (LocalRes F) A, Module.finrank_pos⟩
  refine ⟨d,?_⟩
  obtain ⟨f⟩ : Nonempty (A →ₐ[LocalRes F] LocalRes (ur F d)) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq (localDeg_ur F d).symm)
  obtain ⟨σ,hσ⟩ := exists_gal_precomp ((IsScalarTower.toAlgHom ..).comp f) A.val
  intro x hx
  exact ⟨_,hσ ⟨x,subset_adjoin _ _ hx⟩⟩

end

lemma etale (h : localRam F E = 1) : Algebra.Etale (LocalInt F) (LocalInt E) := by
  have : Algebra.FormallyUnramified (LocalInt F) (LocalInt E) :=
    .of_map_maximalIdeal (map_maximalIdeal_of_unramified F E h)
  have : Algebra.FinitePresentation (LocalInt F) (LocalInt E) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact .of_formallyUnramified_of_flat

lemma etale_iff : Algebra.Etale (LocalInt F) (LocalInt E) ↔ localRam F E = 1 := by
  refine ⟨fun h => ?_, etale F E⟩
  have hm : (maximalIdeal (LocalInt F)).map (algebraMap _ _) = maximalIdeal (LocalInt E) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [← ramificationIdx'_eq_localRam, ← hm]
  apply Ideal.ramificationIdx'_map_self_eq_one
  · rw [hm]
    exact Ideal.IsPrime.ne_top inferInstance
  · rw [hm]
    exact (prime E).ne_bot

lemma etale_of_fixed [FiniteDimensional F L] (h : localInertia F ≤ L.fixingSubgroup) :
    Algebra.Etale (LocalInt F) (LocalInt L) :=
  etale F L ((localInertia_le_fixing_iff ..).mp h)

instance : Algebra.Etale (LocalInt F) (LocalInt (ur F n)) :=
  etale F _ (localRam_ur F n)

end LocalFld

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
