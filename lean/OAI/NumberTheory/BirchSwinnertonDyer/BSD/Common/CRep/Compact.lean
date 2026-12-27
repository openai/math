module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochains
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lengths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Reduction of integral compact cochains
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {p : Nat.Primes}

section
variable
  (M : CRep ℤ_[p] (GalS K S)) [IsModuleTopology ℤ_[p] M]
  [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  (r : Ref K)

lemma localCochains_tower :
    IsReductionTower (fun n ↦ (M.modPowDesc (Nat.le_succ n)).localCochains r)
      (fun n ↦ (M.toModPow n).localCochains r) :=
  IsReductionTower.pi (ι := SPlace K S)
    (W := fun v : SPlace K S ↦ fun n ↦ ((M.modPow n).loc r v).cochains)
    (U := fun v ↦ (M.loc r v).cochains)
    (t := fun v n ↦ ((M.modPowDesc (Nat.le_succ n)).loc r v).cochains)
    (f := fun v n ↦ ((M.toModPow n).loc r v).cochains)
    (fun v : SPlace K S ↦ (M.loc r v).cochains_tower)

lemma compact_tower :
    IsReductionTower (fun n ↦ (M.modPowDesc (Nat.le_succ n)).compact r)
      (fun n ↦ (M.toModPow n).compact r) :=
  M.cochains_tower.mappingFiber (M.localCochains_tower r)
    (M.locMap r) (fun n ↦ (M.modPow n).locMap r)
    (fun _ ↦ locMap_naturality ..) (fun _ ↦ locMap_naturality ..)

lemma localCochains_reduction (n : ℕ) : IsReduction n ((M.toModPow n).localCochains r) :=
  (M.localCochains_tower r).reduction n

lemma compact_reduction (n : ℕ) : IsReduction n ((M.toModPow n).compact r) :=
  (M.compact_tower r).reduction n

omit [Module.IsTorsionFree ℤ_[p] M] in
private lemma at_finite_level (hp : p ∈ S) (n : ℕ) :
    (∀ i : ℤ, Finite ((M.modPow n).H i)) ∧
    (∀ i : ℤ, Finite ((M.modPow n).Hc r i)) ∧
    (∀ i : ℤ, i < 1 ∨ 3 < i → Subsingleton ((M.modPow n).Hc r i)) ∧
    alog p ((M.modPow n).Hc r 2) =
      alog p ((M.modPow n).Hc r 1) + alog p ((M.modPow n).Hc r 3) := by
  have h : Admissible S (M.modPow n) :=
    KilledBy.admissible ModPow.nsmul_eq_zero ((SupportedOn.prime hp).pow n)
  have hf := (M.modPow n).finite_Hc r h
  refine ⟨(M.modPow n).finite_H_global h, hf, ?_, ?_⟩
  · intro i hi
    exact (M.modPow n).subsingleton_Hc r h i (by rw [Set.mem_Icc]; omega)
  · unfold alog
    rw [← (M.modPow n).euler_compact r h,
      padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne']

variable (hp : p ∈ S)
include hp

lemma isCompactTower :
    IsCompactTower (fun n ↦ (M.modPowDesc (Nat.le_succ n)).compact r)
      (fun n ↦ (M.toModPow n).compact r) where
  toIsReductionTower := M.compact_tower r
  finiteLevel n := (at_finite_level M r hp n).2.1
  supportLevel n := (at_finite_level M r hp n).2.2.1
  eulerLevel n := (at_finite_level M r hp n).2.2.2

omit [Module.IsTorsionFree ℤ_[p] M] in
lemma finite_H_modPow_global (n : ℕ) (i : ℤ) : Finite ((M.modPow n).H i) :=
  (at_finite_level M (Ref.canon K) hp n).1 i

lemma fg_H_global (i : ℤ) : Module.Finite ℤ_[p] (M.H i) :=
  letI := M.finite_H_modPow_global hp
  M.cochains_tower.finite i

lemma fg_Hc (i : ℤ) : Module.Finite ℤ_[p] (M.Hc r i) :=
  (M.isCompactTower r hp).finite i

lemma Hc_euler :
    Module.finrank ℤ_[p] (M.Hc r 2) =
      Module.finrank ℤ_[p] (M.Hc r 1) + Module.finrank ℤ_[p] (M.Hc r 3) :=
  (M.isCompactTower r hp).euler

lemma Hc_support (i : ℤ) (h : i < 1 ∨ 3 < i) : Subsingleton (M.Hc r i) :=
  (M.isCompactTower r hp).support i h

lemma Hc_one_tf : Module.IsTorsionFree ℤ_[p] (M.Hc r 1) :=
  (M.isCompactTower r hp).one_tf

lemma Hc_card_three (n : ℕ) :
    Nat.card (ModPow p n (M.Hc r 3)) = Nat.card ((M.modPow n).Hc r 3) :=
  (M.isCompactTower r hp).card_three n

end

section

variable {v : Place K} (M : CRep ℤ_[p] (GalAbs v.Completion))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M]

lemma finite_H_modPow_local (n : ℕ) (i : ℤ) : Finite ((M.modPow n).H i) := by
  exact finite_H_place v _ i

lemma fg_H_local [Module.IsTorsionFree ℤ_[p] M] (i : ℤ) : Module.Finite ℤ_[p] (M.H i) :=
  letI := M.finite_H_modPow_local
  M.cochains_tower.finite i

end

variable
  (M : CRep ℤ_[p] (GalS K S)) [IsModuleTopology ℤ_[p] M]
  [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  (r : Ref K)

lemma fg_localCochains (i : ℤ) :
    Module.Finite ℤ_[p] ((M.localCochains r).homology i) := by
  let X (v : SPlace K S) := (M.loc r v).cochains
  have q (v : SPlace K S) : Module.Finite ℤ_[p] ((X v).homology i) :=
    (M.loc r v).fg_H_local i
  exact Module.Finite.equiv (piComplex.homologyEquiv X i).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
