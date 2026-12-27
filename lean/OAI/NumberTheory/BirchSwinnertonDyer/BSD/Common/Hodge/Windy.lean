module

public import Mathlib.LinearAlgebra.Charpoly.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFactor

/-!
# A spectral positivity test

Finite possibilities for Frobenius polynomials at fixed positive degree,
excluding one; in the diagonal case, consequences for crystalline periods.
A spectral test for potentially crystalline grades suffices.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Function CategoryTheory Polynomial

variable {p ℓ : Nat.Primes}


structure OffOne (P : WeilP p → ℚ[X]) : Prop where
  ne (w : WeilP p) : 0 < w.deg → (P w).eval 1 ≠ 0
  finite (d : ℤ) : 0 < d → (P '' {w | w.deg = d}).Finite

lemma OffOne.mul {P Q : WeilP p → ℚ[X]} (h : OffOne P) (k : OffOne Q) :
    OffOne (P * Q) where
  ne w hw := by
    rw [Pi.mul_apply, eval_mul]
    exact mul_ne_zero (h.ne _ hw) (k.ne _ hw)
  finite d hd := ((h.finite d hd).image2 (· * ·) (k.finite d hd)).subset (by
    rintro _ ⟨w,r,rfl⟩
    exact ⟨_,⟨w,r,rfl⟩,_,⟨w,r,rfl⟩,rfl⟩)

variable {U V W : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)}

structure AwaySpectrum (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)) [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]
    (P : WeilP p → ℚ[X]) : Prop extends OffOne P where
  away (w : WeilP p) (ℓ : Nat.Primes) : ℓ ≠ p → ((V ℓ).ρ w.gal).charpoly =
    (P w).map (algebraMap ℚ ℚ_[ℓ])

structure Windy (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)) [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)] : Prop where
  spectrum : ∃ P, AwaySpectrum V P
  here (K : Base p) : NoCrisFixed K ((V p).res K.iota)
  coinv (K : Base p) (l : V p →ₗ[ℚ_[p]] ℚ_[p]) :
    (∀ g x, l ((V p).ρ (K.iota g) x) = l x) → l = 0

section
variable {K : Base p} {X Y Z : CRep ℚ_[p] (GalAbs K)}

lemma NoCrisFixed.extension (i : X ⟶ Y) (s : Y ⟶ Z) (hi : Injective i.hom)
    (e : Function.Exact i.hom s.hom) (h : NoCrisFixed K X) (k : NoCrisFixed K Z) :
    NoCrisFixed K Y := by
  intro y hy
  have hs : Cris.map K s y = 0 := k _ (by rw [Cris.phi_map, hy])
  obtain ⟨x,rfl⟩ := (D.map_exact .cris hi e y).mp hs
  have hx : x = 0 := h x (D.map_injective .cris hi ((Cris.phi_map K i x).symm.trans hy))
  rw [hx, map_zero]

lemma NoCrisFixed.cris_quotient (h : NoCrisFixed K X) (c : IsCris K X)
    (s : X ⟶ Y) (hs : Surjective s.hom) : NoCrisFixed K Y := by
  have := c.finite
  have : Module.Finite ℚ_[p] Y := .of_surjective _ hs
  have : Module.Finite ℚ_[p] (Cris K Y) := D.padicFinite
  let u : Module.End ℚ_[p] (Cris K Y) := 1 - Cris.phi K Y
  have hu : Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := c.map_surjective hs y
    obtain ⟨x,rfl⟩ := h.sub_phi_bijective.surjective x
    exact ⟨Cris.map K s x, by rw [LinearMap.sub_apply, Cris.phi_map, LinearMap.sub_apply, map_sub]; rfl⟩
  intro y hy
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hu
  rw [map_zero]
  exact sub_eq_zero.mpr hy.symm
end

variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (U ℓ)]
variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]
variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (W ℓ)]

lemma Windy.extension (i : ∀ ℓ, U ℓ ⟶ V ℓ) (s : ∀ ℓ, V ℓ ⟶ W ℓ)
    (hi : ∀ ℓ, Injective (i ℓ).hom)
    (e : ∀ ℓ, Function.Exact (i ℓ).hom (s ℓ).hom)
    (hs : ∀ ℓ, Surjective (s ℓ).hom)
    (h : Windy U) (k : Windy W) : Windy V where
  spectrum := by
    obtain ⟨P,hP⟩ := h.spectrum
    obtain ⟨Q,hQ⟩ := k.spectrum
    refine ⟨_,hP.toOffOne.mul hQ.toOffOne,fun w ℓ hne => ?_⟩
    rw [Pi.mul_apply, Polynomial.map_mul, ← hP.away w ℓ hne, ← hQ.away w ℓ hne]
    exact (exactFactor (hi ℓ) (e ℓ) (hs ℓ) ((i ℓ).comm _) ((s ℓ).comm _)).poly
  here K := .extension ((i p).res _) ((s p).res _) (hi p) (e p) (h.here K) (k.here K)
  coinv K l hl := by
    have m : l ∈ LinearMap.range (s p).hom.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, (e p).linearMap_ker_eq,
        ← LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.mem_ker]
      refine h.coinv K (l.comp _) fun g x => ?_
      rw [LinearMap.comp_apply, (i p).comm, hl]; rfl
    obtain ⟨l,rfl⟩ := m
    have z : l = 0 := k.coinv K l (by
      intro g x
      obtain ⟨x,rfl⟩ := hs p x
      rw [← (s p).comm]
      exact hl g x)
    rw [z,map_zero]

lemma Windy.iso (h : Windy U) (e : ∀ ℓ, U ℓ ≅ V ℓ) : Windy V where
  spectrum := by
    obtain ⟨P,hP⟩ := h.spectrum
    refine ⟨_,hP.toOffOne,fun w ℓ hne => ?_⟩
    let f := CRep.linearEquiv (e ℓ)
    rw [← hP.away _ ℓ hne, ← f.charpoly_conj]
    congr 1
    ext x : 1
    obtain ⟨x,rfl⟩ := f.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      f.symm_apply_apply]
    exact ((e ℓ).hom.comm _ _).symm
  here K := (h.here K).of_iso ((CRep.resFunctor _).mapIso (e p).symm)
  coinv K l hl := by
    have z := h.coinv K (l.comp (e p).hom.hom) fun g x => by
      rw [LinearMap.comp_apply, (e p).hom.comm, hl]; rfl
    ext x
    obtain ⟨x,rfl⟩ := (e p).hom.bijective.surjective x
    exact DFunLike.congr_fun z x

/-- The Frobenius lift over K, as a Weil element downstairs. -/
@[expose] def wOver (K : Base p) : WeilP p :=
  ⟨K.iota (localFrob K), localDeg ℚ_[p] K,
    by rw [K.localDegreeMap_iota, localDegreeMap_frob, zpow_natCast]⟩

lemma deg_wOver (K : Base p) : 0 < (wOver K).deg :=
  Int.natCast_pos.mpr (localDeg_pos _ _)

variable {P : WeilP p → ℚ[X]}

section
variable {k : Type*} [Field k] [CharZero k] {X : Type*} [AddCommGroup X] [Module k X]
    [Module.Finite k X] {f : Module.End k X}

lemma det_one_sub_of_charpoly {Q : ℚ[X]} (e : f.charpoly = Q.map (algebraMap ℚ k)) :
    LinearMap.det (1 - f) = ((Q.eval 1 : ℚ) : k) := by
  have t := eval_map_apply (p := Q) (algebraMap ℚ k) 1
  rwa [map_one, ← e, LinearMap.eval_charpoly, map_one, eq_ratCast] at t

lemma OffOne.bijective (h : OffOne P) (w : WeilP p) (hd : 0 < w.deg)
    (e : f.charpoly = (P w).map (algebraMap ℚ k)) :
    Bijective (1 - f : Module.End k X) := by
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_one_sub_of_charpoly e]
  exact_mod_cast h.ne w hd
end

lemma AwaySpectrum.windy (s : AwaySpectrum V P)
    [IsModuleTopology ℚ_[p] (V p)] (c : IsPCris p (V p))
    (a : ∀ w, (Air.weil p (V p) w).charpoly = (P w).map (algebraMap ℚ (Snow p))) :
    Windy V := by
  have here (K : Base p) : NoCrisFixed K ((V p).res K.iota) := by
    intro x hx
    apply Air.ofCris_injective (V p) K
    let d := Air.ofCris (V p) K x
    have e (m : ℕ) : (Air.phi p (V p) ^ m) d = d := by
      induction m with
      | zero => rw [pow_zero]; rfl
      | succ _ ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih]
        exact congrArg (Air.ofCris (V p) K) hx
    apply (s.toOffOne.bijective _ (deg_wOver K) (a _)).injective
    rw [map_zero, map_zero]
    have h := Air.weil_gal (wOver K) d
    unfold wOver at h
    simp only [zpow_natCast, e] at h
    exact sub_eq_zero.mpr (h.trans (Air.ofCris_gal K _ x)).symm
  refine ⟨⟨P,s⟩,here,fun K l hl => ?_⟩
  obtain ⟨L,c⟩ := c
  obtain ⟨M,hk,hm⟩ := exists_ge_ge K L
  have cm : IsCris M ((V p).res M.iota) := by
    rw [show M.iota = L.iota.comp (L.res M hm) from
      DFunLike.ext _ _ (fun g => (L.iota_res M hm g).symm)]
    exact c.res _ hm
  let Y : CRep ℚ_[p] (GalAbs M) := CRep.line 1
  let f : (V p).res M.iota ⟶ Y :=
    ⟨l,fun g x => by
      change l ((V p).ρ (M.iota g) x) = 1 * l x
      rw [← K.iota_res M hk, hl, one_mul], IsModuleTopology.continuous_of_linearMap l⟩
  by_contra hn
  have hy := (here M).cris_quotient cm f (LinearMap.surjective_of_ne_zero hn)
  exact (one_ne_zero (α := ℚ_[p])) (hy.zero_invariant (1 : ℚ_[p]) (fun _ => one_mul _))

lemma Windy.bijective (h : Windy V) (w : WeilP p) (hd : 0 < w.deg) (hne : ℓ ≠ p) :
    Bijective (1 - (V ℓ).ρ w.gal : Module.End ℚ_[ℓ] _) :=
  let ⟨_,s⟩ := h.spectrum
  s.toOffOne.bijective w hd (s.away w ℓ hne)

lemma Windy.fixed_zero (h : Windy V) (K : Base p)
    (x : V ℓ) (hx : ∀ g, (V ℓ).ρ (K.iota g) x = x) : x = 0 := by
  by_cases e : ℓ = p
  · subst ℓ
    exact (h.here K).zero_invariant _ hx
  apply (h.bijective _ (deg_wOver K) e).injective
  rw [map_zero]
  exact sub_eq_zero.mpr (hx (localFrob K)).symm

lemma no_coinv_of_surjective (X : CRep ℚ_[ℓ] (Gp p)) (g : Gp p)
    (hs : Surjective (1 - X.ρ g : Module.End ℚ_[ℓ] _))
    (l : X →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (hl : ∀ x, l (X.ρ g x) = l x) : l = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := hs y
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hl, sub_self, LinearMap.zero_apply]

lemma Windy.no_coinv (h : Windy V) (K : Base p)
    (l : V ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (hl : ∀ g x, l ((V ℓ).ρ (K.iota g) x) = l x) : l = 0 := by
  by_cases e : ℓ = p
  · subst ℓ
    exact h.coinv K _ hl
  exact no_coinv_of_surjective _ _ (h.bijective _ (deg_wOver K) e).surjective _ (hl _)

lemma Windy.inverse (h : Windy V) (w : WeilP p) (hd : 0 < w.deg) (hne : ℓ ≠ p) :
    ∃ Q : ℚ[X], Q.eval 1 ≠ 0 ∧
      aeval ((V ℓ).ρ w.gal⁻¹) (Q.map (algebraMap ℚ ℚ_[ℓ])) = 0 := by
  have e := (Module.End.isUnit_iff _).mpr (h.bijective w hd hne)
  have i : IsUnit (1 - (V ℓ).ρ w.gal⁻¹) := by
    have ht := (e.mul ((Group.isUnit w.gal⁻¹).map (V ℓ).ρ)).neg
    rwa [sub_mul, one_mul, ← map_mul, mul_inv_cancel, map_one, neg_sub] at ht
  obtain ⟨Q,s⟩ := h.spectrum
  refine ⟨Q w⁻¹,?_,?_⟩
  · change IsUnit (1 - (V ℓ).ρ w⁻¹.gal) at i
    rw [LinearMap.isUnit_iff_isUnit_det, det_one_sub_of_charpoly (s.away _ _ hne)] at i
    exact_mod_cast i.ne_zero
  · rw [← s.away _ _ hne]; exact LinearMap.aeval_self_charpoly _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
