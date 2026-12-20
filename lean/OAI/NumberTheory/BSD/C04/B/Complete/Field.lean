module

public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
import OAI.NumberTheory.BSD.C04.B.Complete.Contact
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Adjoining i for the NF convention

A fixed expense in the log root discriminant, and no new ramification
at odd primes. Also general compositum notation on NF.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open C02 NumberField RankCircuits
open scoped IntermediateField

lemma isGalois_sup (K L : IntermediateField ℚ ℂ)
    [h : IsGalois ℚ K] [g : IsGalois ℚ L] :
    IsGalois ℚ ↥(K ⊔ L) :=
  aux K L h g
where
  aux {k F : Type} [Field k] [Field F] [Algebra k F]
      (A B : IntermediateField k F) (_ : IsGalois k A) (_ : IsGalois k B) :
      IsGalois k ↥(A ⊔ B) := inferInstance

namespace C02.NF

lemma R_eq (K : NF) : K.R = rdLog K := rfl

section

variable (K : NF) (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]

/-- Compositum. -/
def composite : NF where
  field := K.field ⊔ F
  nf := by infer_instance
  gal := isGalois_sup ..
  complex := by
    let f := (IntermediateField.inclusion
      (show K.field ≤ K.field ⊔ F from le_sup_left)).toRingHom
    exact ⟨fun _ => InfinitePlace.IsComplex.of_comap f (IsTotallyComplex.isComplex _)⟩

lemma field_composite : (K.composite F).field = K.field ⊔ F := rfl

lemma le_composite_left : K ≤ K.composite F :=
  le_def.mpr le_sup_left

lemma le_composite_right : F ≤ (K.composite F).field :=
  le_sup_right

lemma R_composite_le : (K.composite F).R ≤ K.R + rdLog F :=
  rdLog_sup ..

lemma unram_composite {p} (hK : Unram K p) (hF : Unram F p) :
    Unram (K.composite F) p :=
  BSD.unram_sup hK hF

end

instance : SemilatticeSup NF where
  sup K L := K.composite L.field
  le_sup_left K L := K.le_composite_left L.field
  le_sup_right K L := le_def.mpr (K.le_composite_right L.field)
  sup_le _ _ _ h g := le_def.mpr (sup_le (le_def.mp h) (le_def.mp g))

lemma field_sup (K L : NF) : (K ⊔ L).field = K.field ⊔ L.field := rfl

lemma R_sup_le (K L : NF) : (K ⊔ L).R ≤ K.R + L.R :=
  K.R_composite_le L.field

lemma unram_sup {K L : NF} {p} (hK : Unram K p) (hL : Unram L p) :
    Unram (K ⊔ L : NF) p :=
  K.unram_composite L.field hK hL

end C02.NF

private lemma cycl : IsCyclotomicExtension {4} ℚ ℚ⟮Complex.I⟯ := by
  have h : IsPrimitiveRoot Complex.I 4 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) Complex.I_pow_four fun l hl hlt h => ?_
    interval_cases l <;> have e := congrArg Complex.re h <;>
      norm_num [Complex.I_pow_three] at e
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ h).mpr rfl

attribute [local instance] cycl

/-- Q(i), a totally complex base field unramified away from 2. -/
def IField : NF where
  field := ℚ⟮Complex.I⟯
  nf := by exact IsCyclotomicExtension.numberField {4} ℚ _
  gal := by exact IsCyclotomicExtension.isGalois {4} ℚ _
  complex := by exact IsCyclotomicExtension.Rat.isTotallyComplex _ (show 2 < 4 by decide)

lemma discr_IField : discr IField = -4 := by
  have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ IField := cycl
  rw [IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 IField]
  norm_num

lemma unram_IField {p : Nat.Primes} (h : p.val ≠ 2) : Unram IField p := by
  rw [Unram, discr_IField, dvd_neg, show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) by decide,
    Int.natCast_dvd_natCast]
  exact fun d => h <|
    (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp (p.prop.dvd_of_dvd_pow d)

lemma deg_IField : IField.deg = 2 := by
  have : IsCyclotomicExtension {4} ℚ IField := cycl
  rw [NF.deg, IsCyclotomicExtension.Rat.finrank 4]
  decide

lemma R_IField : IField.R = Real.log 2 := by
  rw [NF.R, deg_IField, discr_IField]
  norm_num
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num

lemma I_mem_IField : Complex.I ∈ IField.field :=
  IntermediateField.mem_adjoin_simple_self ℚ Complex.I

lemma IField_le_iff (K : NF) : IField ≤ K ↔ Complex.I ∈ K.field :=
  IntermediateField.adjoin_simple_le_iff

instance : Nonempty NF := ⟨IField⟩

section

variable (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]

/-- Promote a number field (Galois but not necessarily totally complex)
to a totally complex one by adjoining i. -/
def promote : NF := IField.composite F

lemma field_promote : (promote F).field = IField.field ⊔ F := rfl

lemma le_promote : F ≤ (promote F).field :=
  IField.le_composite_right F

lemma IField_le_promote : IField ≤ promote F :=
  IField.le_composite_left F

lemma R_promote_le : (promote F).R ≤ IField.R + rdLog F :=
  IField.R_composite_le F

lemma unram_promote {p : Nat.Primes} (hp : p.val ≠ 2) (h : Unram F p) :
    Unram (promote F) p :=
  IField.unram_composite F (unram_IField hp) h

end

end OAI.NumberTheory.BSD
