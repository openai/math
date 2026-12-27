module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb

/-!
# Onto top compact cohomology from a single finite place
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

namespace SpotImpl
open _root_.CategoryTheory CategoryTheory Function

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}

private lemma abelian (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (adm : Admissible S M) (r : Ref K) (v : FPlace K) (hv : v.p ∈ S) :
    Surjective (M.toCompactAt r (SPlace.finite v hv) 2) := by
  have := adm.finite
  let n := Nat.card M
  have hn : SupportedOn S n := adm
  have : NeZero n := ⟨hn.ne_zero⟩
  let T := muS K n hn
  have c : T.absGal.IsCycl n :=
    ⟨⟨NeZero.ne _, inferInstance, muRep.card ..⟩, muRep.rho_eq_cycMod⟩
  let w : SPlace K S := SPlace.finite v hv
  intro z
  refine (QModZ.mem_range_iff (M.toCompactAt r w 2).hom.toAddMonoidHom z).mpr fun χ hχ => ?_
  obtain ⟨f, rfl⟩ := (TopDuality.bijective_global r hn M (KilledBy.card M)).2 χ
  have zero x : (f.loc r w).H 2 x = 0 := by
    apply c.injective_toCompactAt hn r w
    rw [map_zero]
    apply (TopDuality.good_trace r hn).inj
    erw [map_zero]
    have e := ConcreteCategory.congr_hom (toCompactAt_naturality r f w 2) x
    erw [ConcreteCategory.comp_apply] at e
    erw [e]
    exact DFunLike.congr_fun hχ x
  have loc : f.loc r w = 0 := by
    have all (u : Place K) : IsIso (muS.atPlace K n hn r u) := inferInstance
    have := all w
    rw [← cancel_mono (muS.atPlace K n hn r w), Limits.zero_comp]
    refine TopDuality.detect_local (F := v.Completion) (M.loc r w) (KilledBy.card _) _ fun x => ?_
    rw [Hom.H_comp, ConcreteCategory.comp_apply, zero, map_zero]
  have hf : f = 0 := hom_ext fun x => congrArg (·.hom x) loc
  rw [hf, map_zero]
  rfl

private lemma away_ab (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (h : Admissible S M) (r : Ref K) (v : FPlace K) (hv : v.p ∈ S)
    (y : ∀ u : SPlace K S, (M.loc r u).H 2) :
    ∃ x, ∀ u : SPlace K S, u ≠ SPlace.finite v hv → M.locAtH r u 2 x = y u := by
  obtain ⟨y, rfl⟩ := (M.localHEquiv r 2).surjective y
  let w := SPlace.finite v hv
  obtain ⟨z, hz⟩ := abelian M h r v hv (M.toCompact r 2 y)
  obtain ⟨x, hx⟩ := ((M.loc_exact₃ r 2).ex (y - M.localIncl r w 2 z)).mp
    (by rw [map_sub, sub_eq_zero]; exact hz.symm)
  refine ⟨x, fun u hu => ?_⟩
  rw [← localHEquiv_locH, hx, localHEquiv_apply, map_sub, ← ConcreteCategory.comp_apply,
      localIncl_proj_ne _ _ hu.symm]
  simp [localHEquiv_apply]

variable {R : Type} [CommRing R]
  (M : CRep R (GalS K S)) [DiscreteTopology M]
  (h : Admissible S M) (r : Ref K) (v : FPlace K) (hv : v.p ∈ S)
include h

lemma exists_global_away (y : ∀ u : SPlace K S, (M.loc r u).H 2) :
    ∃ x, ∀ u : SPlace K S, u ≠ SPlace.finite v hv → M.locAtH r u 2 x = y u := by
  choose z hz using fun u : SPlace K S => ((M.loc r u.val).HAb 2).toLinearEquiv.surjective (y u)
  obtain ⟨x, hx⟩ := away_ab M.ab h r v hv z
  refine ⟨(M.HAb 2).hom x, fun u hu => ?_⟩
  have e := ConcreteCategory.congr_hom
    (forgetHIso_naturality _ _ 2 _ _ (M.cochainsAb_rest (GalS.loc S r u))) x
  change ((M.loc r u).HAb 2).hom (M.ab.locAtH r u 2 x) =
    M.locAtH r u 2 ((M.HAb 2).hom x) at e
  erw [← e, hx u hu]
  exact hz u

lemma surjective_toCompactAt_two :
    Surjective (M.toCompactAt r (SPlace.finite v hv) 2) := by
  intro x
  obtain ⟨y, rfl⟩ := M.surjective_toCompact_two r h x
  obtain ⟨z, hz⟩ := exists_global_away M h r v hv (M.localHEquiv r 2 y)
  have : M.toCompact r 2 (M.locH r 2 z) = 0 :=
    ((M.loc_exact₃ r 2).ex _).mpr ⟨_, rfl⟩
  let fin := Fintype.ofFinite (SPlace K S)
  rw [← sub_zero (M.toCompact r 2 y), ← this, ← map_sub, ← sum_toCompactAt,
      Fintype.sum_eq_single (SPlace.finite v hv)]
  · exact ⟨_, rfl⟩
  · intro u hu
    rw [← localHEquiv_apply, map_sub, Pi.sub_apply, localHEquiv_locH, hz u hu, sub_self, map_zero]

end SpotImpl

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
