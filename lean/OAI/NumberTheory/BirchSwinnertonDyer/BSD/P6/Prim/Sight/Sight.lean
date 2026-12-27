module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# Seeing the orientation of an endomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sight

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open Nat (Primes)

open CategoryTheory
open GS
variable {k : Type} [Field k] [Finite k]

theorem arith_lie (G : GS k) : G.arith.lie = 0 := by
  let i := algebraMap k (DualNumber k)
  let r := DualNum.proj k
  have e : qfrob i = i.comp r := RingHom.ext fun x => by
    have sq : (x - i (r x))^2 = 0 := by
      ext <;> simp [i,r,sq]
    have h : qfrob i (x - i (r x)) = 0 := by
      rw [qfrob_apply]; exact pow_eq_zero_of_le (Finite.one_lt_card) sq
    rwa [map_sub, ← RingHom.comp_apply, qfrob_comp, sub_eq_zero] at h
  apply LinearMap.ext
  intro x
  refine Lie.ext ?_
  change G.map (qfrob i) (qfrob_comp i) x.val = 0
  refine (G.map_map_eq (g := .id k) (hi := rfl) (hj := rfl) e.symm x.val).symm.trans ?_
  rw [x.reduce_eq_zero,map_zero]

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

theorem residue_zero (A : AV F) (hd : A.dim = 1) (h : A.Good)
    (p : Primes) [NeZero (p.val : LocalRes F)] (f : End A.toGS)
    (hf : A.ρT p (localFrob F) = f.onTp p)
    (x : LocalInt F) (hx : f.lie = algebraMap (LocalInt F) F x • LinearMap.id) :
    ‖algebraMap (LocalInt F) F x‖ < 1 := by
  have := h.isAV
  have hs := A.dim_special.trans hd
  have e : A.specialMap A f = A.special.arith := by
    apply Gale.faithful _ hs p (by rw [GS.finrank_Vp, hs]; decide)
    apply LinearMap.ext
    intro y
    rw [onVpEnd_apply,onVpEnd_apply]
    apply A.spVp_injective p
    rw [arith, ← ffArith_ρV, AV.spVp_arith, AV.spVp_natural]
    change _ = (A.ρT p _).baseChange ℚ_[p] _
    rw [hf]
    rfl
  have hm := extends_neronMap (LocalInt F) f
  have hl v : (neronMap (LocalInt F) f).lie v = x • v := by
    apply (A.neron (LocalInt F)).lie_injective
    rw [hm.lie,hx,map_smul,LinearMap.smul_apply,IsScalarTower.algebraMap_smul]
    rfl
  let r := IsLocalRing.residue (LocalInt F)
  have hw v : ((neronMap (LocalInt F) f).bc r).lie v = r x • v := by
    induction v using GS.lie_bc_induction with
    | bc v => rw [NatHom.lie_baseChange,hl,map_smulₛₗ]
    | smul s v ih => rw [map_smul,ih,smul_comm]
    | add _ _ a b => rw [map_add,a,b,smul_add]
  have : Nontrivial A.special.Lie :=
    Module.nontrivial_of_finrank_pos (R := LocalRes F) (by rw [GS.finrank_lie,hs]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : A.special.Lie)
  apply (LocalInt.residue_eq_zero (x := x)).mp
  refine (smul_eq_zero.mp ((hw v).symm.trans ?_)).resolve_right hv
  change (A.specialMap A f).lie v = 0
  rw [e, arith_lie]
  rfl

open NumberField

theorem oriented {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (hd : A.dim = 1) (w : FPlace K) (hw : A.GoodAt w) (p : Primes)
    (hp : p ≠ w.p) (f : End A.toGS) (hf : A.ρT p w.arithFrob = f.onTp p)
    (x : 𝓞 K) (hx : f.lie = (x : K) • LinearMap.id) :
    ‖algebraMap K w.Completion (x : K)‖ < 1 := by
  have hn : NeZero (p.val : LocalRes w.Completion) := by
    have := w.charP_localRes
    constructor
    rw [Ne, CharP.cast_eq_zero_iff _ w.p, Nat.prime_dvd_prime_iff_eq w.p.prop p.prop]
    exact fun he => hp (Subtype.ext he.symm)
  let i := algebraMap K w.Completion
  apply residue_zero (A.locAV w) _ hw p (f.bc i) _ (w.intMap x)
  · refine LinearMap.ext fun y => ?_
    induction y using lie_bc_induction with
    | bc y =>
      refine (NatHom.lie_baseChange f i y).trans ?_
      rw [hx, LinearMap.smul_apply, LinearMap.id_apply, map_smulₛₗ]
      rfl
    | smul _ _ h => rw [map_smul,h,map_smul]
    | add _ _ h k => rw [map_add,h,k,map_add]
  · exact (A.dim_bc _).trans hd
  · apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (A.resTp p w.prolong).toLinearEquiv.surjective y
    refine ((A.resTp p w.prolong).comm _ x).symm.trans ?_
    change A.resTp p w.prolong (A.ρT p w.arithFrob x) = _
    rw [hf,GS.resTp_natural]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sight
