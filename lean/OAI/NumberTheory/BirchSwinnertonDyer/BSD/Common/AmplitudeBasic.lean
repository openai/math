module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch

/-!
# Vanishing and finiteness lemmas (formal)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Function

variable {R : Type} [CommRing R]

lemma finite_of_exactPair {A B C : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) (ha : Finite A) (hc : Finite C) : Finite B := by
  obtain ⟨S,hS,hS'⟩ := ((eventually_admissible A).and (eventually_admissible C)).exists
  exact (hS.of_exact hS' f.hom g.hom h.ex).finite

namespace CRep

section Cochains
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep R G)

lemma subsingleton_H_neg (i : ℤ) (h : i < 0) : Subsingleton (M.H i) := by
  have := ModuleCat.isZero_iff_subsingleton.mp
    (cochains_isZero_neg (M := M) h)
  exact (M.cochains.clsMap_surjective i).subsingleton

lemma finite_H_of_finite [Finite G] [Finite M] (i : ℤ) : Finite (M.H i) := by
  cases i with
  | ofNat n =>
    have : Finite (M.cochains.X (Int.ofNat n)) := by
      change Finite C(Fin n → G, M)
      exact Finite.of_injective _ DFunLike.coe_injective
    exact Finite.of_surjective _ (M.cochains.clsMap_surjective (Int.ofNat n))
  | negSucc n =>
    have := M.subsingleton_H_neg (.negSucc n) (by omega)
    infer_instance

omit [IsTopologicalGroup G] in
lemma killedBy_functor {n : ℕ} (k : KilledBy n M) (F : CRep R G ⥤ ModuleCat.{0} R)
    [F.Additive] : KilledBy n (F.obj M) := by
  have h := congrArg F.map (killedBy_iff.mp k)
  rw [F.map_nsmul, F.map_id, F.map_zero] at h
  exact ConcreteCategory.congr_hom h

lemma killedBy_H {n : ℕ} (k : KilledBy n M) (i : ℤ) : KilledBy n (M.H i) :=
  M.killedBy_functor k (HFunctor R G i)

lemma injective_restH_zero {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (φ : D →ₜ* G) : Injective (M.restH φ 0) := by
  intro x y h
  have he := congrArg (M.res φ).h0Equiv h
  rw [h0Equiv_rest, h0Equiv_rest] at he
  have hh := Subtype.ext_iff.mp he
  exact M.h0Equiv.injective (Subtype.ext hh)

lemma admissible_H {S : Finset Nat.Primes} (h : Admissible S M)
    (i : ℤ) [Finite (M.H i)] : Admissible S (M.H i) :=
  (M.killedBy_H (KilledBy.card M) i).admissible h.supported

end Cochains
end CRep

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

lemma finite_gal_arch (v : IPlace K) : Finite (GalAbs v.Completion) := by
  have : FiniteDimensional ℝ (AlgebraicClosure v.Completion) :=
    FiniteDimensional.of_surjective v.toComplex.symm.toLinearMap v.toComplex.symm.surjective
  have : FiniteDimensional v.Completion (AlgebraicClosure v.Completion) :=
    Module.Finite.of_restrictScalars_finite ℝ _ _
  infer_instance

namespace CRep

lemma finite_H_arch (v : IPlace K) (M : CRep R (GalAbs v.Completion)) [Finite M]
    (i : ℤ) : Finite (M.H i) :=
  have := finite_gal_arch v
  M.finite_H_of_finite i

variable (M : CRep R (GalS K S)) (r : Ref K)

lemma killedBy_Hc {n : ℕ} (k : KilledBy n M) (i : ℤ) : KilledBy n (M.Hc r i) :=
  M.killedBy_functor k (HcFunctor R S r i)

lemma subsingleton_localH_neg (i : ℤ) (h : i < 0) : Subsingleton (M.localH r i) :=
  have (v : SPlace K S) := (M.loc r v).subsingleton_H_neg i h
  (M.localHEquiv r i).injective.subsingleton

lemma injective_locH_zero : Injective (M.locH r 0) := by
  intro x y h
  let v : SPlace K S := Classical.ofNonempty
  have := congrArg (fun z => M.localHEquiv r 0 z v) h
  simpa only [M.localHEquiv_locH, (M.injective_restH_zero _).eq_iff] using this

lemma subsingleton_Hc_iff (i : ℤ) :
    Subsingleton (M.Hc r (i+1)) ↔
      Surjective (M.locH r i) ∧ Injective (M.locH r (i+1)) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    constructor
    · intro y
      exact ((M.loc_exact₃ r i).ex _).mp (Subsingleton.elim _ _)
    · intro x hx
      obtain ⟨y,rfl⟩ := ((M.loc_exact₂ r (i+1)).ex x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
  · rintro ⟨h,h'⟩
    suffices ∀ x : M.Hc r (i+1), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨y,rfl⟩ := ((M.loc_exact₁ r i).ex x).mp
      (h' _ (((M.loc_exact₂ r (i+1)).ex _).mpr ⟨x,rfl⟩))
    exact ((M.loc_exact₃ r i).ex y).mpr (h y)

lemma subsingleton_Hc_nonpos (i : ℤ) (h : i ≤ 0) : Subsingleton (M.Hc r i) := by
  rw [← sub_add_cancel i 1, subsingleton_Hc_iff, sub_add_cancel]
  constructor
  · have := M.subsingleton_localH_neg r (i-1) (by omega)
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  · obtain h | rfl := h.lt_or_eq
    · have := M.subsingleton_H_neg i h
      exact fun _ _ _ => Subsingleton.elim _ _
    · exact M.injective_locH_zero r

lemma toCompact_surjective (i : ℤ) (h : Injective (M.locH r (i+1))) :
    Surjective (M.toCompact r i) := by
  intro x
  refine ((M.loc_exact₁ r i).ex x).mp (h ?_)
  rw [map_zero]
  exact ((M.loc_exact₂ r (i+1)).ex _).mpr ⟨x,rfl⟩

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
