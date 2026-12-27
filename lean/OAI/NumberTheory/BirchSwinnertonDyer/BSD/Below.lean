module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Restriction, fibers and action on places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L]
  {M : Type} [Field M] [NumberField M] [Places M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

namespace FPlace

local instance galSMulCommClass : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) :=
  ⟨fun σ x y => by
    rw [Algebra.smul_def x, Algebra.smul_def x]
    exact Subtype.ext (show σ (algebraMap K L x * y) = algebraMap K L x * σ y by
      rw [map_mul, AlgEquiv.commutes])⟩

lemma below_smul (w : FPlace L) (σ : Gal(L/K)) :
    (σ • w).below K = w.below K := by
  rw [← asIdeal_inj, asIdeal_below, asIdeal_below, asIdeal_smul, Ideal.under_smul]

omit [NumberField K] [Places K] in
lemma inertiaDeg_smul (w : FPlace L) (σ : Gal(L/K)) :
    (σ • w).inertiaDeg K = w.inertiaDeg K := by
  rw [inertiaDeg, asIdeal_smul, Ideal.inertiaDeg_smul]

omit [NumberField K] [Places K] in
lemma ramificationIdx_smul (w : FPlace L) (σ : Gal(L/K)) :
    (σ • w).ramificationIdx K = w.ramificationIdx K := by
  rw [ramificationIdx, asIdeal_smul, Ideal.ramificationIdx_smul]

omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w : FPlace M) (σ : Gal(M/L)) :
    σ.restrictScalars K • w = σ • w :=
  asIdeal_inj.mp <| by rw [asIdeal_smul, asIdeal_smul]; rfl

omit [Places K] in
lemma p_smul (w : FPlace L) (σ : Gal(L/K)) : (σ • w).p = w.p := by
  rw [← restrictScalars_smul (K := ℚ), ← p_below ℚ, below_smul, p_below]

omit [Places K] in
lemma q_smul (w : FPlace L) (σ : Gal(L/K)) : (σ • w).q = w.q := by
  rw [← restrictScalars_smul (K := ℚ), q_eq_pow ℚ, inertiaDeg_smul, below_smul,
    ← q_eq_pow ℚ]

variable [IsGalois K L]

lemma exists_smul_eq {w w' : FPlace L} (h : w.below K = w'.below K) :
    ∃ σ : Gal(L/K), σ • w = w' := by
  have := (w.below_eq_iff _).mp h
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (w'.below K).asIdeal w.asIdeal w'.asIdeal Gal(L/K)
  exact ⟨σ, asIdeal_inj.mp ((asIdeal_smul ..).trans hσ)⟩

variable (K)

lemma card_decompOver (w : FPlace L) :
    Nat.card (w.decompOver K) = w.ramificationIdx K * w.inertiaDeg K := by
  rw [decompOver, Ideal.card_stabilizer_eq (w.below K).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K)]

lemma card_inertiaOver (w : FPlace L) :
    Nat.card (w.inertiaOver K) = w.ramificationIdx K := by
  rw [inertiaOver, Ideal.card_inertia_eq_ramificationIdxIn (w.below K).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]


end FPlace

namespace IPlace

@[simp] lemma below_self (v : IPlace K) : v.below K = v :=
  toInfinite_inj.mp (v.toInfinite_below K)

variable (K L) in
lemma below_below (w : IPlace M) : (w.below L).below K = w.below K := by
  rw [← toInfinite_inj, toInfinite_below, toInfinite_below, toInfinite_below]
  ext x
  change w.toInfinite (algebraMap L M (algebraMap K L x)) =
    w.toInfinite (algebraMap K M x)
  rw [IsScalarTower.algebraMap_apply K L M]

variable (K L) in
lemma below_surjective : Function.Surjective (below K : IPlace L → IPlace K) := by
  intro v
  obtain ⟨w,hw⟩ := InfinitePlace.comap_surjective (K := L) v.toInfinite
  obtain ⟨w,rfl⟩ := equivInfinite.surjective w
  exact ⟨w,toInfinite_inj.mp ((w.toInfinite_below K).trans hw)⟩

instance (v : IPlace K) : Nonempty {w : IPlace L // w.below K = v} :=
  let ⟨w,h⟩ := below_surjective K L v
  ⟨⟨w,h⟩⟩

instance : Nonempty (IPlace K) :=
  let ⟨w,_⟩ := below_surjective ℚ K ratInf
  ⟨w⟩

lemma below_smul (w : IPlace L) (σ : Gal(L/K)) :
    (σ • w).below K = w.below K := by
  rw [← toInfinite_inj, toInfinite_below, toInfinite_below, toInfinite_smul]
  ext x
  change w.toInfinite (σ.symm (algebraMap K L x)) = w.toInfinite (algebraMap K L x)
  rw [AlgEquiv.commutes]

omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w : IPlace M) (σ : Gal(M/L)) :
    σ.restrictScalars K • w = σ • w := rfl

lemma exists_smul_eq [IsGalois K L] {w w' : IPlace L}
    (h : w.below K = w'.below K) :
    ∃ σ : Gal(L/K), σ • w = w' := by
  rw [← toInfinite_inj, toInfinite_below, toInfinite_below] at h
  obtain ⟨σ,hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq h
  exact ⟨σ,toInfinite_inj.mp ((toInfinite_smul ..).trans hσ)⟩

end IPlace

namespace Place

variable (K) in
lemma below_finite (w : FPlace L) :
    (Place.finite w).below K = .finite (w.below K) := rfl

variable (K) in
lemma below_infinite (w : IPlace L) :
    (Place.infinite w).below K = .infinite (w.below K) := rfl

@[simp] lemma below_self (v : Place K) : v.below K = v := by
  cases v with
  | finite v => exact congrArg finite v.below_self
  | infinite v => exact congrArg infinite v.below_self

variable (K L) in
lemma below_below (w : Place M) : (w.below L).below K = w.below K := by
  cases w with
  | finite w => exact congrArg finite (w.below_below K L)
  | infinite w => exact congrArg infinite (w.below_below K L)

lemma below_smul (w : Place L) (σ : Gal(L/K)) :
    (σ • w).below K = w.below K := by
  cases w with
  | finite w => exact congrArg finite (w.below_smul σ)
  | infinite w => exact congrArg infinite (w.below_smul σ)

omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w : Place M) (σ : Gal(M/L)) :
    σ.restrictScalars K • w = σ • w := by
  cases w with
  | finite w => exact congrArg finite (w.restrictScalars_smul σ)
  | infinite w => exact congrArg infinite (w.restrictScalars_smul σ)

lemma exists_smul_eq [IsGalois K L] {w w' : Place L}
    (h : w.below K = w'.below K) :
    ∃ σ : Gal(L/K), σ • w = w' := by
  cases w <;> cases w'
  · obtain ⟨σ,hσ⟩ := FPlace.exists_smul_eq (finite.inj h)
    exact ⟨σ,congrArg finite hσ⟩
  · cases h
  · cases h
  · obtain ⟨σ,hσ⟩ := IPlace.exists_smul_eq (infinite.inj h)
    exact ⟨σ,congrArg infinite hσ⟩

variable (L)

def finiteFiberEquiv (v : FPlace K) :
    {w : FPlace L // w.below K = v} ≃ {w : Place L // w.below K = .finite v} :=
  Equiv.ofBijective (fun w => ⟨.finite w.1, congrArg finite w.2⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (finite.inj (congrArg Subtype.val h))
    · rintro ⟨w,h⟩
      cases w with
      | finite w => exact ⟨⟨w,finite.inj h⟩,rfl⟩
      | infinite => cases h)

def infiniteFiberEquiv (v : IPlace K) :
    {w : IPlace L // w.below K = v} ≃ {w : Place L // w.below K = .infinite v} :=
  Equiv.ofBijective (fun w => ⟨.infinite w.1, congrArg infinite w.2⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (infinite.inj (congrArg Subtype.val h))
    · rintro ⟨w,h⟩
      cases w with
      | infinite w => exact ⟨⟨w,infinite.inj h⟩,rfl⟩
      | finite => cases h)

instance (v : Place K) : Fintype {w : Place L // w.below K = v} :=
  have : Finite {w : Place L // w.below K = v} := by
    cases v with
    | finite v => exact Finite.of_equiv _ (finiteFiberEquiv L v)
    | infinite v => exact Finite.of_equiv _ (infiniteFiberEquiv L v)
  Fintype.ofFinite _

instance (v : Place K) : Nonempty {w : Place L // w.below K = v} := by
  cases v with
  | finite v => exact (finiteFiberEquiv L v).nonempty_congr.mp inferInstance
  | infinite v => exact (infiniteFiberEquiv L v).nonempty_congr.mp inferInstance

variable (K)

lemma below_surjective : Function.Surjective (below K : Place L → Place K) :=
  fun v => let w : {w : Place L // w.below K = v} := Classical.ofNonempty
           ⟨w.1,w.2⟩

lemma tendsto_below :
    Filter.Tendsto (below K : Place L → _) Filter.cofinite Filter.cofinite :=
  Filter.Tendsto.cofinite_of_finite_preimage_singleton (fun v =>
    Set.finite_coe_iff.mp (inferInstance : Finite {w : Place L // w.below K = v}))

instance : Infinite (Place K) :=
  Infinite.of_injective finite (fun _ _ => finite.inj)

instance : Countable (Place K) := by
  have : Function.LeftInverse (Sum.elim finite infinite) (toSum (K := K)) :=
    fun v => by cases v <;> rfl
  exact this.injective.countable

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
