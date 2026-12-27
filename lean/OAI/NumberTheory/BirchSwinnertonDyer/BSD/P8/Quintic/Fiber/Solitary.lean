module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.Nakayama
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Reciprocity vanishing in one place

For a global class in integral Tate cohomology, evaluate it
against Kummer of a global point in a local field. If there is a
unique place over the odd coefficient prime, the pairing vanishes,
by global reciprocity and local vanishing elsewhere.

Here we use it on the elliptic curve F, the number field H and
the coefficient prime 11.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common

variable (E : EC ℚ)
variable {K : Type} [Field K] [NumberField K] [Places K]
variable (p : Nat.Primes)

/-- The coefficient prime is odd and has at most one place in K. -/
structure Solitary (K : Type) [Field K] [NumberField K] [Places K] (p : Nat.Primes) : Prop where
  odd : Odd p.val
  only {v w : FPlace K} : v.p = p → w.p = p → v = w

private lemma mu_zero (hs : Solitary K p) (r : Ref K)
    (j : ℕ) (c : (muRep K (p.val ^ j)).H 2)
    (h : ∀ v : FPlace K, v.p ≠ p →
      muInv v.Completion _ (muRep.res₂ _ (r (.finite v)) c) = 0) :
    c = 0 := by
  let val (v : Place K) := muInv v.Completion (p.val ^ j) (muRep.res₂ _ (r v) c)
  have infi (v : IPlace K) : val (.infinite v) = 0 := by
    obtain ⟨h1,h2⟩ := (muInv_range_arch (p.val ^ j) v (val (.infinite v))).mp ⟨_, rfl⟩
    split at h2
    · have d := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1)
        (addOrderOf_dvd_of_nsmul_eq_zero h2)
      rw [hs.odd.pow.coprime_two_right] at d
      simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp d
    · exact h2
  refine muRep.res₂_injective _ r c fun v => ?_
  apply muInv_injective_place _ v
  rw [map_zero]
  change val v = 0
  cases v with
  | infinite v => exact infi v
  | finite v =>
    by_cases hp : v.p = p
    · rw [← finsum_eq_single val (.finite v)]
      · exact muRep.sum_muInv_res₂ ..
      · rintro (w | w) hne
        · exact h w fun he => hne (congrArg _ (hs.only he hp))
        · exact infi _
    · exact h v hp

section Away
variable {L : Type} [NontriviallyNormedField L] [LocalFld L]

open PadicCompletion in
private lemma hom_zero_of_away (hp : ‖(p.val : L)‖ = 1) (A : GS L) [A.IsAV]
    (f : A.pts L →+ ℤ_[p]) (x : A.pts L) :
    f x = 0 := by
  have hx : x ∈ A.bounded := by rw [GS.bounded_eq_top_of_isAV]; trivial
  let y : A.bounded := ⟨x,hx⟩
  have := A.finite_bounded_completion p hp
  let n := Nat.card (PadicCompletion p A.bounded)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hv : of p (n • y) = 0 := by
    rw [map_nsmul]; exact card_nsmul_eq_zero'
  apply (smul_eq_zero.mp (show n • f x = 0 from ?_)).resolve_left hn
  apply (FGP.towerLimit p _).ext
  intro j
  obtain ⟨v,hv⟩ := (ModPow.mk_eq_zero p j (n • y)).mp (by rw [← eval_of,hv,map_zero])
  have he : p.val ^ j • f v.val = n • f x := by
    simp only [← map_nsmul]
    exact congrArg (fun v => f v.val) hv
  exact ((ModPow.mk_eq_zero p j _).mpr ⟨_,he⟩).trans (map_zero _).symm

end Away

variable (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)
variable (y : (E.cof.over p i).toCRep.H1)
variable (x : E.pts K)

open _root_.CategoryTheory CategoryTheory CRep

private noncomputable def cupμ (j : ℕ) : (muRep K (p.val ^ j)).H 2 :=
  (tateZ.toMu p i j).H 2 (((E.luff_crossZ p).pairAt i).cup (E.kummerCofZ p i x) y)

omit [Places K] in
private lemma cupμ_res
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [Algebra K L]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure L)
    (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (e : ∀ a, f (i a) = ι a)
    (j : ℕ) :
    muInv L _ (muRep.res₂ _ f (cupμ E p i y x j)) =
      QModZ.padicStep j (E.keelZ p ι (E.cof.overResZ p f e y) (E.extend K L x)) := by
  rw [EC.keelZ_apply, tateZ.padicStep_inv,
    ← GS.overResZ_kummerCofZ _ _ f e, P4.Coeff.CrossZ.cup_pairAt_res]
  refine congrArg (muInv L _) ?_
  unfold cupμ
  generalize ((E.luff_crossZ p).pairAt i).cup (E.kummerCofZ p i x) y = c
  -- commute res with toMu before taking invariant
  obtain ⟨z,hz,rfl⟩ := (tateZ K p 1).cochains.exists_cls 2 c
  symm
  change _ = (muRep.along _ f).H 2 ((muRep K _).restH _ 2 _)
  rw [CochainComplex.homologyMap_cls, AHom.H_cls, AHom.H_cls,
    CochainComplex.homologyMap_cls, CochainComplex.homologyMap_cls]
  refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun v => ?_)
  suffices ∀ w : ℤ_[p], tateZ.toMu p ι j w =
      muRep.along _ f (tateZ.toMu p i j w) from this (z (GalAbs.restrict f ∘ v))
  intro w
  apply muRep.ext
  rw [tateZ.toMu_apply, tateZ.toMu_apply, muRep.val_along,
    muRep.val_orient, muRep.val_orient, map_pow, e]

private lemma cupμ_zero (hs : Solitary K p) (j : ℕ) :
    cupμ E p i y x j = 0 := by
  let r : Ref K := fun v => v.prolong
  apply mu_zero p hs r
  intro v hp
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion := r (.finite v)
  change muInv v.Completion _ (muRep.res₂ _ f _) = _
  rw [cupμ_res E _ _ _ _ (f.toRingHom.comp i) f (fun _ => rfl)]
  refine (congrArg (QModZ.padicStep j) ?_).trans (map_zero _)
  exact hom_zero_of_away p (norm_prime_one v hp) (E.toGS.bc (algebraMap ℚ v.Completion)) _ _

theorem keelZ_zero (hs : Solitary K p)
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [Algebra K L]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure L)
    (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (e : ∀ a, f (i a) = ι a) :
    E.keelZ p ι (E.cof.overResZ p f e y) (E.extend K L x) = 0 :=
  QModZ.padicStep_ext _ _ fun j => by
    rw [← cupμ_res E p i y x, cupμ_zero E p i y x hs, map_zero, map_zero, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
