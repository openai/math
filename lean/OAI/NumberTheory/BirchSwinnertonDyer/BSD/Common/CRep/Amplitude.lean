module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHighHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb

/-!
# Cohomological amplitude and finiteness
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function

variable {R : Type} [CommRing R]

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (M : CRep R (GalAbs F)) [DiscreteTopology M] [Finite M]

lemma finite_H_local (i : ℤ) : Finite (M.H i) :=
  have := high.finite_local F M.ab i
  Finite.of_equiv _ (M.HAb i).toLinearEquiv.toEquiv

lemma subsingleton_H_local (i : ℤ) (hi : 2 < i) : Subsingleton (M.H i) :=
  have := high.vanish_local F M.ab i hi
  (M.HAb i).toLinearEquiv.toEquiv.surjective.subsingleton

end Local

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma finite_H_place (v : Place K) (M : CRep R (GalAbs v.Completion))
    [DiscreteTopology M] [Finite M] (i : ℤ) : Finite (M.H i) := by
  cases v with
  | finite v => exact finite_H_local (F := v.Completion) M i
  | infinite v => exact finite_H_arch v M i

variable {S : Finset Nat.Primes} (M : CRep R (GalS K S)) [DiscreteTopology M] (r : Ref K)

lemma finite_H_global (h : Admissible S M) (i : ℤ) : Finite (M.H i) :=
  have := high.finite_global K S M.ab h i
  Finite.of_equiv _ (M.HAb i).toLinearEquiv.toEquiv

lemma admissible_H_global (h : Admissible S M) (i : ℤ) : Admissible S (M.H i) :=
  have := M.finite_H_global h i
  M.admissible_H h i

lemma finite_localH [Finite M] (i : ℤ) : Finite (M.localH r i) :=
  have (v : SPlace K S) := finite_H_place v.val (M.loc r v) i
  Finite.of_equiv _ (M.localHEquiv r i).symm.toEquiv

lemma finite_Hc (h : Admissible S M) (i : ℤ) : Finite (M.Hc r i) := by
  have := h.finite
  rw [← sub_add_cancel i 1]
  exact finite_of_exactPair (M.loc_exact₁ r _) (M.finite_localH r _) (M.finite_H_global h _)

lemma admissible_Hc (h : Admissible S M) (i : ℤ) : Admissible S (M.Hc r i) :=
  have := M.finite_Hc r h i
  (M.killedBy_Hc r (KilledBy.card M) i).admissible h.supported

lemma bijective_locH (h : Admissible S M) (i : ℤ) (hi : 2 < i) :
    Bijective (M.locH r i) := by
  let e : M.ab.H i ≃ M.H i := (M.HAb i).toLinearEquiv.toEquiv
  let e' : M.ab.localH r i ≃ M.localH r i := (forgetHIso (M.localAb r) i).toLinearEquiv.toEquiv
  have w : M.locH r i ∘ e = e' ∘ M.ab.locH r i :=
    funext (ConcreteCategory.congr_hom (forgetHIso_naturality
      _ _ i _ _ (M.loc_ab r).symm).symm)
  rw [← e.bijective.of_comp_iff, w]
  exact e'.bijective.comp (high.bijective K S M.ab h r i hi)

lemma subsingleton_Hc (h : Admissible S M) (i : ℤ) (hi : i ∉ Set.Icc (1 : ℤ) 3) :
    Subsingleton (M.Hc r i) := by
  rw [Set.mem_Icc] at hi
  rcases le_or_gt i 0 with hi' | hi'
  · exact M.subsingleton_Hc_nonpos r i hi'
  rw [← sub_add_cancel i 1, subsingleton_Hc_iff, sub_add_cancel]
  exact ⟨(M.bijective_locH r h _ (by omega)).2, (M.bijective_locH r h _ (by omega)).1⟩

lemma surjective_toCompact_two (h : Admissible S M) :
    Surjective (M.toCompact r 2) :=
  M.toCompact_surjective r 2 (M.bijective_locH r h _ (by decide)).1

variable {M} in
lemma surjective_Hc_three {N : CRep R (GalS K S)} [DiscreteTopology N]
    (h : Admissible S M) (f : M ⟶ N) (hf : Surjective f) :
    Surjective (f.Hc r 3) := by
  have hk : Admissible S f.ker := h.of_injective f.kerι.hom Subtype.val_injective
  have := f.ker.subsingleton_Hc r hk (3+1) (by decide)
  intro x
  exact ((f.strictSES_ker hf).exactc₃ r 3).ex x |>.mp (Subsingleton.elim _ _)

lemma surjective_H_local_two {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {A B : CRep R (GalAbs F)} [DiscreteTopology A] [DiscreteTopology B] [Finite A]
    (f : A ⟶ B) (hf : Surjective f) :
    Surjective (f.H 2) := by
  have := f.ker.subsingleton_H_local (2+1) (by decide)
  intro x
  exact ((f.strictSES_ker hf).exact₃ 2).ex x |>.mp (Subsingleton.elim _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
