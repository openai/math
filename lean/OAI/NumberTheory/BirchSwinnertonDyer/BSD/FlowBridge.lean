module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Compact degree three and the skeletal condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open Module hiding Finite Injective
open _root_.CategoryTheory CategoryTheory Function
open scoped BSD.ModuleTop

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {p : Nat.Primes}
  (M : CRep ℤ_[p] (GalS K S))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [IsTorsionFree ℤ_[p] M]

local notation "R" => ℤ_[p]
local notation "D" => CRep.tateDual p (absGal M)
local notation "T" => tateZ K p 1

lemma cycl_unram (hp : p ∈ S) : (T).UnramOutside S := by
  intro v hv g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun x => ?_
  have e : cyc K p g = 1 := cyc_inertia v (fun eq => hv (eq.symm ▸ hp)) hg
  rw [tateZ_ρ,tateChar_one,e,Units.val_one,map_one,one_mul]
  rfl


lemma dual_unram (hp : p ∈ S) : (D).UnramOutside S := by
  intro v hv g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h : M.absGal.ρ g = 1 := unram_inflate M (Iso.refl _) v hv hg
  have e : cyc K p g = 1 := cyc_inertia v (fun eq => hv (eq.symm ▸ hp)) hg
  have t := M.absGal.tateDual_ρ_apply p g x y
  rw [h,tateChar_one,e,Units.val_one,map_one,one_mul] at t
  exact t

lemma rank_compact_three (hp : p ∈ S) (r : Ref K) :
    finrank R (M.Hc r 3) = finrank R (D).invariants := by
  have := FGP.t2Space p (D)
  let U := (D).descend (M.dual_unram hp)
  let N := (T).descend (cycl_unram hp)
  let f := (M.absGal.tateEval p).flip
  let P : Pair U M N := {
    map := f.map
    cont := f.cont
    comm := fun g x y => by
      obtain ⟨γ,rfl⟩ := GalRam.proj_surjective _ _ g
      exact f.comm γ x y }
  have h := P.globalPT (tateZ.isCyclP K p) hp (M.absGal.bijective_tateEval_flip p) r
  exact h.rank_top.trans (U.h0Equiv.finrank_eq.trans
    (U.inflateInv (Iso.refl _)).finrank_eq)


lemma card_compact_three (hp : p ∈ S) (r : Ref K) (a : ℕ) :
    Nat.card (ModPow p a (M.Hc r 3)) =
      Nat.card ((M.absGal.modPow a).ab ⟶ muRep K (p.val ^ a)) := by
  rw [M.Hc_card_three r hp a]
  exact (M.modPow a).card_Hc_three_hom_abs r ((SupportedOn.prime hp).pow a)
    ModPow.nsmul_eq_zero

end BSD.Common.CRep

namespace BSD.Common.FGP
open Filter
open Module hiding Finite

variable (p : Nat.Primes) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

lemma alog_torsion [Finite A] :
    alog p (Submodule.torsion ℤ_[p] A) = alog p A :=
  alog_congr p (Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun x => ⟨⟨x,(Submodule.mem_torsion_iff x).mpr (@isTorsion p A _ _ _ x)⟩,rfl⟩⟩)

variable [Module.Finite ℤ_[p] A]

lemma eventually_card_modPow_iff (r c : ℕ) :
    (∀ᶠ n in atTop, Nat.card (ModPow p n A) = p.val ^ (n*r + c)) ↔
      finrank ℤ_[p] A = r ∧ alog p (Submodule.torsion ℤ_[p] A) = c := by
  constructor
  · intro h
    obtain ⟨n,hn,hs,ht,he⟩ := (h.and (((tendsto_add_atTop_nat 1).eventually h).and
      ((eventually_tors p A).and (eventually_alog_modPow p A)))).exists

    have h₀ := alog_of_card p hn
    rw [alog_of_card p hs, h₀, add_mul, one_mul] at he
    have e : finrank ℤ_[p] A = r := by omega
    rw [alog_modPow,e,ht] at h₀
    exact ⟨e,Nat.add_left_cancel h₀⟩
  · rintro ⟨rfl,rfl⟩
    filter_upwards [eventually_tors p A] with n hn
    rw [card_eq p,alog_modPow,hn]

lemma eventually_card_stable_iff (c : ℕ) :
    (∀ᶠ n in atTop, Nat.card (ModPow p n A) = p.val ^ c) ↔
      Finite A ∧ alog p A = c := by
  have h := eventually_card_modPow_iff p A 0 c
  simp only [mul_zero,zero_add, ← finite_iff] at h
  rw [h]
  exact and_congr_right fun _ => by rw [alog_torsion]

lemma eventually_card_free_iff (r : ℕ) :
    (∀ᶠ n in atTop, Nat.card (ModPow p n A) = p.val ^ (n*r)) ↔
      finrank ℤ_[p] A = r ∧ IsTorsionFree ℤ_[p] A := by
  have h := eventually_card_modPow_iff p A r 0
  simp only [add_zero,alog_zero_iff,Submodule.subsingleton_iff_eq_bot,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot] at h
  exact h

end BSD.Common.FGP


namespace BSD.P4.Coeff
open Common
open scoped BSD.ModuleTop

variable {V : Coeff} {S : Finset Nat.Primes} {p : Nat.Primes}

lemma skeletal_at (q : Nat.Primes)
    (h : Subsingleton ((V.atPrime q p).V.tateDual p).invariants) :
    V.Skeletal p := by
  let M := (V.matRep p).V
  refine subsingleton_of_forall_eq 0 ?_
  rintro ⟨x,hx⟩
  suffices hx' : x ∈ ((V.atPrime q p).V.tateDual p).invariants from
    Subtype.ext (Subtype.mk.inj (h.allEq ⟨x,hx'⟩ 0))
  intro σ
  refine LinearMap.ext fun y => ?_
  have e := DFunLike.congr_fun (hx ((ratPlace q).loc σ)) y
  rw [M.tateDual_ρ p,tateChar_one,← map_inv,cyc_loc] at e
  rw [CRep.tateDual_ρ,tateChar_one]
  exact e


lemma skeletal_iff_three (hp : p ∈ S) (h : V.Small S p) :
    V.Skeletal p ↔ Finite ((V.repS h).Hc (Ref.canon ℚ) 3) := by
  have := (V.repS h).fg_Hc (Ref.canon ℚ) hp 3
  rw [FGP.finite_iff p, (V.repS h).rank_compact_three hp,
    Skeletal, ← Module.finrank_zero_iff (R := ℚ_[p]),
    (V.matRep p).zLattice.tateDual.invertsP_invts.finrank]
  rfl


end BSD.P4.Coeff

namespace BSD.Common.CRep
open Module hiding Finite
open _root_.CategoryTheory CategoryTheory Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {p : Nat.Primes}
  (M : CRep ℤ_[p] (GalS K S))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [IsTorsionFree ℤ_[p] M]

lemma eventually_three (hp : p ∈ S) (r : Ref K) (c : ℕ) :
    (∀ᶠ a in atTop, Nat.card ((M.absGal.modPow a).ab ⟶ muRep K (p.val ^ a)) = p.val ^ c) ↔
      Finite (M.Hc r 3) ∧ alog p (M.Hc r 3) = c := by
  have := M.fg_Hc r hp 3
  simp_rw [← M.card_compact_three hp r]
  exact FGP.eventually_card_stable_iff ..

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
