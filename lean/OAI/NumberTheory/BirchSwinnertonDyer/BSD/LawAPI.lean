module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Centralize

/-!
# API for the local laws
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FPlace

open Common

variable (K : Type) [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Places L]
    [Algebra K L] [IsGalois K L]
    (w : FPlace L)

lemma frobDist_apply (n : ℤ) (g : Gal(L/K)) [Decidable (g ∈ w.frobCoset K n)] :
    w.frobDist K n g =
      if g ∈ w.frobCoset K n then (Nat.card (w.inertiaOver K) : ℝ)⁻¹ else 0 := by
  classical
  simp [frobDist, Law.coset_apply, mem_frobCoset]

omit [IsGalois K L] in
lemma ramDist_apply (r : ℝ) (g : Gal(L/K)) [Decidable (g ∈ w.upper K r)] :
    w.ramDist K r g =
      if g ∈ w.upper K r then (Nat.card (w.upper K r) : ℝ)⁻¹ else 0 :=
  Law.subgroup_apply _ _

lemma frobDist_neg (n : ℤ) (g : Gal(L/K)) :
    w.frobDist K (-n) g = w.frobDist K n g⁻¹ := by
  classical
  simp [frobDist_apply]

omit [IsGalois K L] in
lemma ramDist_inv (r : ℝ) (g : Gal(L/K)) :
    w.ramDist K r g⁻¹ = w.ramDist K r g := by
  classical
  simp [ramDist_apply]

variable {K}

lemma frobDist_smul (σ : Gal(L/K)) (n : ℤ) (g : Gal(L/K)) :
    (σ • w).frobDist K n (σ * g * σ⁻¹) = w.frobDist K n g := by
    rw [← map_conj_frobDist]
    exact Law.map_apply_of_injective _ (MulAut.conj σ).injective g

omit [IsGalois K L] in
lemma ramDist_smul (σ : Gal(L/K)) (r : ℝ) (g : Gal(L/K)) :
    (σ • w).ramDist K r (σ * g * σ⁻¹) = w.ramDist K r g := by
    rw [← map_conj_ramDist]
    exact Law.map_apply_of_injective _ (MulAut.conj σ).injective g

variable (K) (E : Type) [Field E] [NumberField E] [Places E]
    [Algebra K E] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]

lemma map_frobDist (n : ℤ) :
    (w.frobDist K n).map (AlgEquiv.restrictNormalHom E) = (w.below E).frobDist K n := by
    exact map_frobDist' K w n

lemma map_ramDist (r : ℝ) :
    (w.ramDist K r).map (AlgEquiv.restrictNormalHom E) = (w.below E).ramDist K r := by
    exact map_ramDist' K w r

end BSD.FPlace

namespace BSD.Common

variable (F : Type) [Field F] [NumberField F] [Places F] [IsGalois ℚ F]

lemma frobLaw_neg (p : Nat.Primes) (n : ℤ) (g : Gal(F/ℚ)) :
    frobLaw F p (-n) g = frobLaw F p n g⁻¹ := by
  simp [frobLaw, Law.bind_apply, FPlace.frobDist_neg]

omit [IsGalois ℚ F] in
lemma ramLaw_inv (p : Nat.Primes) (r : ℝ) (g : Gal(F/ℚ)) :
    ramLaw F p r g⁻¹ = ramLaw F p r g := by
  simp [ramLaw, Law.bind_apply, FPlace.ramDist_inv]

omit [IsGalois ℚ F] in
lemma archLaw_inv (g : Gal(F/ℚ)) :
    archLaw F g⁻¹ = archLaw F g := by
    exact archLaw_inv' F g

lemma isCentral_frobLaw (p : Nat.Primes) (n : ℤ) :
    (frobLaw F p n).IsCentral := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (AbovePrime F p))
    rw [frobLaw_eq _ _ _ _ w.2]
    exact Law.isCentral_centralize _

lemma isCentral_ramLaw (p : Nat.Primes) (r : ℝ) :
    (ramLaw F p r).IsCentral := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (AbovePrime F p))
    rw [ramLaw_eq _ _ _ _ w.2]
    exact Law.isCentral_centralize _

lemma isCentral_archLaw :
    (archLaw F).IsCentral := by
    obtain ⟨w⟩ := nonempty_iPlace F
    rw [archLaw_eq _ w]
    exact Law.isCentral_centralize _

variable (E : Type) [Field E] [NumberField E] [Places E] [IsGalois ℚ E] [Algebra E F]

lemma map_frobLaw (p : Nat.Primes) (n : ℤ) :
    (frobLaw F p n).map (AlgEquiv.restrictNormalHom E) = frobLaw E p n := by
    exact map_frobLaw' F E p n

lemma map_ramLaw (p : Nat.Primes) (r : ℝ) :
    (ramLaw F p r).map (AlgEquiv.restrictNormalHom E) = ramLaw E p r := by
    exact map_ramLaw' F E p r

lemma map_archLaw :
    (archLaw F).map (AlgEquiv.restrictNormalHom E) = archLaw E := by
    exact map_archLaw' F E

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
