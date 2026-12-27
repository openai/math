module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Selmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Proof of weak Mordell–Weil

Via finite Selmer groups, finite by finiteness of cohomology with restricted
ramification. We first prove the latter implication in general for
semiabelian varieties, whenever their p-adic Tate module is unramified
outside a finite set. Then for abelian varieties, using that they have
good reduction almost everywhere, and boundedness is automatic by properness.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory Function

variable {K : Type} [Field K] [NumberField K]


section Places

variable [Places K]

public lemma GS.finite_selmerPowAbs_of_unram (G : GS K) [G.IsSemiAV]
    (p : Nat.Primes) (n : ℕ) (r : Ref K)
    (S : Finset Nat.Primes) (hp : p ∈ S) (hu : (G.TpRep p).UnramOutside S) :
    Finite (G.selmerPowAbs p n r) := by
  have hu' : (G.torsGalP p n).UnramOutside S := by
    intro v hv σ hσ
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := G.galProj_surjective p n y
    rw [← (G.galProj p n).comm, MonoidHom.mem_ker.mp (hu v hv hσ)]
    rfl
  have hk : KilledBy (p.val ^ n) (G.torsGalP p n) :=
    fun x => Subtype.ext x.2
  let M : CRep ℤ_[p] (GalS K S) := (G.torsGalP p n).descend hu'
  have := M.finite_H_global (hk.admissible ((SupportedOn.prime hp).pow n)) 1
  have : Finite M.H1 := Finite.of_equiv _ M.h1Equiv.toEquiv
  rw [← M.selmerPow_map (Iso.refl (G.torsGalP p n)) r hp hu]
  exact Set.finite_coe_iff.mpr ((Set.toFinite _).image _)

public lemma AV.finite_selmerPowAbs (A : AV K) (p : Nat.Primes) (n : ℕ) (r : Ref K) :
    Finite (A.selmerPowAbs p n r) := by
  have bad : {v | ¬ A.GoodAt v}.Finite := A.eventually_goodAt
  classical
  refine A.finite_selmerPowAbs_of_unram _ _ _
    (insert p (bad.image FPlace.p).toFinset) (Finset.mem_insert_self ..) ?_
  intro v hv
  rw [Finset.mem_coe, Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hv
  exact A.unram_ρT v (by_contra fun h => hv.2 ⟨v,h,rfl⟩) p (Ne.symm hv.1)

lemma AV.finite_ModPow (A : AV K) (p : Nat.Primes) (n : ℕ) :
    Finite (ModPow p n (A.pts K)) := by
  let r : Ref K := fun _ => IsAlgClosed.lift
  have := A.finite_selmerPowAbs p n r
  let f : ModPow p n (A.pts K) → A.selmerPowAbs p n r := fun x =>
    ⟨A.kummerPow p n x, (A.mem_selmerPowAbs_av ..).mpr fun v =>
      ⟨_, (A.kummerPow_rest p n (r v) x).symm⟩⟩
  exact Finite.of_injective f (fun _ _ h => A.kummerPow_injective p n (congrArg Subtype.val h))

end Places


open AddSubgroup in
public theorem AV.weakMWImpl (A : AV K) (n : ℕ) (hn : 0 < n) :
    (nsmulAddMonoidHom (α := A.pts K) n).range.FiniteIndex := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | one =>
    have : (nsmulAddMonoidHom (α := A.pts K) 1).range = ⊤ :=
      AddMonoidHom.range_eq_top_of_surjective _ fun x => ⟨x,one_smul _ _⟩
    rw [this, finiteIndex_iff, index_top]
    exact one_ne_zero
  | prime p hp =>
    let := Places.canonical K
    apply finiteIndex_iff_finite_quotient.mpr
    simpa only [ModPow, pow_one] using A.finite_ModPow ⟨p,hp⟩ 1
  | mul m n hm hn' =>
    have e : nsmulAddMonoidHom (α := A.pts K) (m*n) =
        (nsmulAddMonoidHom m).comp (nsmulAddMonoidHom n) :=
      AddMonoidHom.ext fun x => mul_smul m n x
    have := hn' (Nat.pos_of_mul_pos_left hn)
    rw [e, AddMonoidHom.range_comp, finiteIndex_iff, index_map]
    exact mul_ne_zero (finiteIndex_iff.mp (finiteIndex_of_le le_sup_left))
      (finiteIndex_iff.mp (hm (Nat.pos_of_mul_pos_right hn)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
