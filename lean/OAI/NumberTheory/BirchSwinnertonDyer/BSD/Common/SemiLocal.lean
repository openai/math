module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Euler characteristic and local duality over ℚp

Restriction reciprocity on global second cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

lemma tateZ.isCyclP (K : Type) [Field K] [CharZero K] (p : Nat.Primes) :
    (tateZ K p 1).IsCyclP where
  rank := Module.finrank_self _
  rho g x := by rw [tateZ_ρ, tateChar_one]; rfl

namespace CRep

open _root_.CategoryTheory CategoryTheory

open Module Function
open scoped BSD.ModuleTop

section Local

variable {p : Nat.Primes} {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma euler_alog (M : CRep ℤ_[p] (GalAbs K)) [DiscreteTopology M] [_root_.Finite M]
    (ℓ : Nat.Primes) [NormedAlgebra ℚ_[ℓ] K] :
    alog p (M.H 1) = alog p (M.H 0) + alog p (M.H 2) +
      (if ℓ = p then finrank ℚ_[ℓ] K else 0) * alog p M := by
  have := M.finite_H_local
  have h := M.euler_local ℓ
  rw [FGP.card_eq p, FGP.card_eq p, FGP.card_eq p, FGP.card_eq p] at h
  simp only [Nat.cast_pow, norm_pow] at h
  rw [← map_natCast (algebraMap ℚ_[ℓ] K), norm_algebraMap'] at h
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  apply (pow_right_strictMono₀ hp).injective
  beta_reduce
  rw [pow_add, pow_add, h]
  split_ifs with e
  · subst ℓ
    rw [Padic.norm_p, ← pow_mul, mul_comm (alog p M), inv_pow]
    field_simp
  · rw [Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes ℓ.prop p.prop).mpr (mt Subtype.ext e))]
    simp

section Integral
variable (T : CRep ℤ_[p] (GalAbs K)) [Module.Finite ℤ_[p] T]
    [Module.Free ℤ_[p] T] [IsModuleTopology ℤ_[p] T]

lemma euler_Zp (ℓ : Nat.Primes) [NormedAlgebra ℚ_[ℓ] K] :
    finrank ℤ_[p] (T.H 1) = finrank ℤ_[p] (T.H 0) + finrank ℤ_[p] (T.H 2) +
      (if ℓ = p then finrank ℚ_[ℓ] K else 0) * finrank ℤ_[p] T := by
  have := T.fg_H_nonarch
  have h (i) : ∀ᶠ n in Filter.atTop, alog p ((T.modPow (n+1)).H i) =
      alog p ((T.modPow n).H i) + finrank ℤ_[p] (T.H i) :=
    IsReduction.slope T.cochains_reduction i
  obtain ⟨n,h0,h1,h2⟩ := ((h 0).and ((h 1).and (h 2))).exists
  have e (m) : alog p (T.modPow m) = m * finrank ℤ_[p] T := by
    change alog p (ModPow p m T) = _
    rw [FGP.alog_modPow, FGP.alog_tors_of_tf, add_zero]
  rw [(T.modPow n).euler_alog ℓ, (T.modPow _).euler_alog ℓ,
    h0, h2, e, e, add_mul, one_mul, mul_add] at h1
  omega

private lemma eval_pt :
    Surjective (T.tateEval p).flip.cup ∧
    finrank ℤ_[p] (T.tateDual p).H1 = finrank ℤ_[p] T.H1 ∧
    finrank ℤ_[p] (T.H 2) = finrank ℤ_[p] (T.tateDual p).invariants := by
  have h := (T.tateEval p).flip.localPT (tateZ.isCyclP K p) (T.bijective_tateEval_flip p)
  exact ⟨h.surjective_left, h.rank.symm, h.rank_top.trans (T.tateDual p).h0Equiv.finrank_eq⟩

private lemma tate_pt :
    finrank ℤ_[p] ((tateZ K p 1).H 2) = 1 := by
  rw [(tateZ.isCyclP K p).two.some.finrank_eq, finrank_self]

end Integral

variable (V : CRep ℚ_[p] (GalAbs K)) [Module.Finite ℚ_[p] V]
    [IsModuleTopology ℚ_[p] V]

lemma finite_H_Qp (i : ℤ) : Module.Finite ℚ_[p] (V.H i) := by
  obtain ⟨L⟩ := V.exists_zLattice p
  have := L.T.fg_H_nonarch
  exact (L.invertsP_H i).finite

lemma finite_H1_Qp : Module.Finite ℚ_[p] V.H1 :=
  letI := V.finite_H_Qp 1
  Module.Finite.equiv V.h1Equiv

lemma finrank_H_two_Qp :
    finrank ℚ_[p] (V.H 2) = finrank ℚ_[p] (V.tateDual p).invariants := by
  obtain ⟨L⟩ := V.exists_zLattice p
  rw [(L.invertsP_H 2).finrank, L.tateDual.invertsP_invts.finrank]
  exact L.T.eval_pt.2.2

lemma finrank_H1_dual_Qp :
    finrank ℚ_[p] (V.tateDual p).H1 = finrank ℚ_[p] V.H1 := by
  obtain ⟨L⟩ := V.exists_zLattice p
  rw [L.tateDual.invertsP_H1.finrank, L.invertsP_H1.finrank]
  exact L.T.eval_pt.2.1

lemma euler_Qp' (ℓ : Nat.Primes) [NormedAlgebra ℚ_[ℓ] K] :
    finrank ℚ_[p] V.H1 = finrank ℚ_[p] V.invariants + finrank ℚ_[p] (V.tateDual p).invariants +
      (if ℓ = p then finrank ℚ_[ℓ] K else 0) * finrank ℚ_[p] V := by
  obtain ⟨L⟩ := V.exists_zLattice p
  rw [← V.h1Equiv.finrank_eq, ← V.h0Equiv.finrank_eq, ← V.finrank_H_two_Qp,
      (L.invertsP_H 1).finrank, (L.invertsP_H 0).finrank, (L.invertsP_H 2).finrank, ← L.finrank]
  exact L.T.euler_Zp ℓ

lemma euler_Qp [NormedAlgebra ℚ_[p] K] :
    finrank ℚ_[p] V.H1 = finrank ℚ_[p] V.invariants + finrank ℚ_[p] (V.tateDual p).invariants +
      finrank ℚ_[p] K * finrank ℚ_[p] V := by
  rw [V.euler_Qp' p, _root_.ite_eq_left rfl]

lemma euler_Qp_of_ne (ℓ : Nat.Primes) [NormedAlgebra ℚ_[ℓ] K] (hne : ℓ ≠ p) :
    finrank ℚ_[p] V.H1 = finrank ℚ_[p] V.invariants + finrank ℚ_[p] (V.tateDual p).invariants := by
  rw [V.euler_Qp' ℓ, _root_.ite_eq_right hne, zero_mul, add_zero]

variable (K p) in
lemma finrank_H_two_tateQ :
    finrank ℚ_[p] ((tateQ K p 1).H 2) = 1 := by
  rw [((tateZ.lattice K p 1).invertsP_H 2).finrank]
  exact tate_pt

private lemma tateEval_flip_cup_bijective : Bijective (V.tateEval p).flip.cup := by
  have := V.finite_H1_Qp
  have := (V.tateDual p).finite_H1_Qp
  have := (tateQ K p 1).finite_H_Qp 2
  suffices hs : Surjective (V.tateEval p).flip.cup by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs, hs⟩
    rw [finrank_linearMap, finrank_H_two_tateQ, mul_one, finrank_H1_dual_Qp]
  obtain ⟨L⟩ := V.exists_zLattice p
  have := L.T.fg_H_nonarch 1
  have := Module.Finite.equiv L.T.h1Equiv
  exact L.tateDual.invertsP_H1.surjective_pair L.invertsP_H1
    ((tateZ.lattice K p 1).invertsP_H 2) _ _
    ((L.T.tateEval p).flip.cup_SHom _ _ _ _ (fun x y => L.tateDual_apply x y))
    L.T.eval_pt.1

private lemma flip_bijective {k X Y Z : Type} [Field k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module k X] [Module k Y] [Module k Z] [Module.Finite k X]
    [Module.Finite k Y] [Module.Finite k Z]
    {b : X →ₗ[k] Y →ₗ[k] Z} (e : Bijective b) (hz : finrank k Z = 1) :
    Bijective b.flip := by
  suffices hi : Function.Injective b.flip by
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    rw [finrank_linearMap, hz, mul_one, (LinearEquiv.ofBijective b e).finrank_eq,
      finrank_linearMap, hz, mul_one]
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply (forall_dual_apply_eq_zero_iff k y).mp
  intro φ
  have := nontrivial_of_finrank_pos (hz.symm ▸ Nat.zero_lt_one : 0 < finrank k Z)
  obtain ⟨z,hz'⟩ := exists_ne (0 : Z)
  obtain ⟨x,hx⟩ := e.2 (φ.smulRight z)
  have : b x y = 0 := DFunLike.congr_fun hy x
  rw [hx, LinearMap.smulRight_apply, smul_eq_zero] at this
  exact this.resolve_right hz'

namespace Pair

variable {V} {W : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] W]
    [IsModuleTopology ℚ_[p] W] (P : Pair V W (tateQ K p 1))

omit [Module.Finite ℚ_[p] V] in
lemma bijective_cup_left (e : Bijective P.map) : Bijective P.cup := by
  rw [show ⇑P.cup = _ from funext fun x => LinearMap.ext fun y => (P.cup_toTateDual x y).symm]
  exact W.tateEval_flip_cup_bijective.comp (h1Congr (P.tateDualIso e)).bijective

lemma bijective_cup_right (e : Bijective P.map) : Bijective P.cup.flip := by
  have := V.finite_H1_Qp
  have := W.finite_H1_Qp
  have := (tateQ K p 1).finite_H_Qp
  exact flip_bijective (P.bijective_cup_left e) (finrank_H_two_tateQ ..)

lemma nondegenerate_cup_Qp (e : Bijective P.map) : P.cup.Nondegenerate :=
  ⟨fun _ h => (P.bijective_cup_left e).1 ((LinearMap.ext h).trans (map_zero _).symm),
    fun _ h => (P.bijective_cup_right e).1 ((LinearMap.ext h).trans (map_zero _).symm)⟩

end Pair

lemma bijective_cup_left : Bijective (V.tateEval p).cup :=
  (V.tateEval p).bijective_cup_left (V.bijective_tateEval p)

lemma bijective_cup_right : Bijective (V.tateEval p).cup.flip :=
  (V.tateEval p).bijective_cup_right (V.bijective_tateEval p)

lemma nondegenerate_cup_Qp : (V.tateEval p).cup.Nondegenerate :=
  (V.tateEval p).nondegenerate_cup_Qp (V.bijective_tateEval p)

end Local


lemma ZLattice.injective_H_two
    {p : Nat.Primes} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {V : CRep ℚ_[p] (GalAbs K)} [IsModuleTopology ℚ_[p] V]
    (L : V.ZLattice p) (h : L.T.IsCyclP) :
    Function.Injective (L.inc.H 2) := by
  obtain ⟨e⟩ := h.two
  have := Module.Free.of_equiv e.symm
  exact (L.invertsP_H 2).injective

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [Places K]

lemma ZLattice.one_place
    {V : CRep ℚ_[p] (GalAbs K)} [IsModuleTopology ℚ_[p] V]
    (L : V.ZLattice p) (h : L.T.IsCyclP)
    (r : Ref K) (v : FPlace K) (x : V.H 2)
    (h0 : ∀ w : FPlace K, w ≠ v → V.restH (r.loc (.finite w)) 2 x = 0) :
    V.restH (r.loc (.finite v)) 2 x = 0 := by
  obtain ⟨n,y,hy⟩ := (L.invertsP_H 2).surj x
  have hv := h.one_place r v y (by
    intro w hw
    apply (L.res (r.loc (.finite w))).injective_H_two (h.restLoc r _)
    erw [L.inc.res_H, hy, map_nsmul, h0 w hw, smul_zero, map_zero])
  apply (smul_eq_zero_iff_right (InvertsP.p_pow_ne_zero p n)).mp
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hy, ← L.inc.res_H, hv, map_zero]

end CRep

open CRep

variable (p : Nat.Primes) {K : Type} [Field K] [NumberField K] [Places K]

lemma tateQ.one_place (r : Ref K) (v : FPlace K) (x : (tateQ K p 1).H 2)
    (h0 : ∀ w : FPlace K, w ≠ v → (tateQ K p 1).restH (r.loc (.finite w)) 2 x = 0) :
    (tateQ K p 1).restH (r.loc (.finite v)) 2 x = 0 :=
  (tateZ.lattice K p 1).one_place (tateZ.isCyclP K p) r v x h0

variable {p}

/-- Reciprocity: vanishing of the local cups can be inferred at one place
if known at all other finite places. -/
lemma CRep.Pair.cup_one_place
    {V W : CRep ℚ_[p] (GalAbs K)} (P : Pair V W (tateQ K p 1))
    (r : Ref K) (v : FPlace K) (x : V.H1) (y : W.H1)
    (h0 : ∀ w : FPlace K, w ≠ v → (P.res (r.loc (.finite w))).cup
      (V.restH1 _ x) (W.restH1 _ y) = 0) :
    (P.res (r.loc (.finite v))).cup (V.restH1 _ x) (W.restH1 _ y) = 0 := by
  simp only [cup_res] at h0 ⊢
  exact tateQ.one_place p r v _ h0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
