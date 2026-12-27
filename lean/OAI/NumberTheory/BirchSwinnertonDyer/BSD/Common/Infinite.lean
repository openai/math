module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Selmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpSeq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTate
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex

/-!
# Infinite places

Here every integral class is Kummer. Compute its size via the real
components for the infinite place of ℚ.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable {K : Type} [Field K]

namespace GS

private lemma mapPts_surj (G : GS K) {L L' : Type} [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (i : L →ₐ[K] L') (hi : Surjective i) :
    Surjective (G.mapPts i) := by
  let j := (AlgEquiv.ofBijective i ⟨i.injective, hi⟩).symm
  have : i.comp j.toAlgHom = .id _ _ := AlgHom.ext j.symm_apply_apply
  exact fun x => ⟨G.mapPts j.toAlgHom x, by rw [mapPts_mapPts, this, mapPts_id]⟩

section Exp
open CRep

variable [CharZero K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    (G : GS K)
    (η : AlgebraicClosure K →ₐ[K] ℂ)
    (σ : GalAbs K) (hσ : ∀ x, η (σ x) = star (η x))

local notation "c" => Complex.conjAe.restrictScalars K

include hσ

omit [CharZero K] in
private lemma mapPts_sigma (x) : G.mapPts η (σ • x) = c • G.mapPts η x := by
  have : η.comp σ.toAlgHom = (c).toAlgHom.comp η := AlgHom.ext hσ
  rw [smul_pts, smul_pts, mapPts_mapPts, mapPts_mapPts, this]

variable [G.FiniteType] [G.IsSmooth] (p : Nat.Primes)

private lemma sigma_betti (x : G.betti) :
    G.ρT p σ (G.bettiT η p x) = G.bettiT η p (G.bettiConj x) := by
  refine Tate.ext fun n => G.mapPts_injective η ?_
  change G.mapPts η (σ • (G.bettiT η p x n)) = _
  rw [mapPts_sigma G η σ hσ, bettiT_apply, bettiT_apply, conj_exp, smul_smul_lie,
    map_inv₀, map_pow, map_natCast, bettiConj_coe]


variable [G.GeomConnected] (hη : Surjective η)
include hη

/-- Dividing a complex logarithm identifies the exponential boundary
with the Kummer boundary. -/
private lemma kummer_exp (x : G.pts K) (y : G.LieOver ℂ) (b : G.betti)
    (hx : G.extend K ℂ x = G.expOver ℂ y) (hb : c • y - y = b.val) :
    ∃ z : (G.TpRep p).Z1, G.kummer p x = H1.mk z ∧ z σ = G.bettiT η p b := by
  have he := G.mapPts_surj η hη
  choose t ht using fun n : ℕ => he (G.expOver ℂ (((p.val : ℂ)^n)⁻¹ • y))
  have ht₀ : t 0 = G.extend K (AlgebraicClosure K) x := G.mapPts_injective η (by
    rw [mapPts_extend, hx, ht, pow_zero, inv_one, one_smul])
  have ht₁ (n) : p.val • t (n + 1) = t n := G.mapPts_injective η (by
    rw [map_nsmul, ht, ht, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
      pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero),
      one_mul])
  obtain ⟨z, hz⟩ := G.exists_kummer_cocycle p x t ht₀ ht₁
  refine ⟨z, G.kummer_eq_mk p x z ⟨t, ht₀, ht₁, hz⟩, Tate.ext fun n => G.mapPts_injective η ?_⟩
  rw [bettiT_apply, hz, map_sub, mapPts_sigma G η σ hσ, ht, conj_exp,
    smul_smul_lie, map_inv₀, map_pow, map_natCast, ← map_sub, ← smul_sub, hb]

open TensorProduct in
omit hσ hη in
private lemma ker_bc {S V W : Type} [CommRing S] [Module.Flat ℤ S]
    [AddCommGroup V] [AddCommGroup W] [Module S W]
    {i : V →ₗ[ℤ] W} (h : IsBaseChange S i)
    (f : Module.End ℤ V) (g : Module.End S W)
    (hfg : ∀ x, g (i x) = i (f x))
    (U : Submodule S W) (hU : ∀ x : f.ker, i x.val ∈ U) :
    g.ker ≤ U := by
  have hd (x : S ⊗[ℤ] V) : g (h.equiv x) = h.equiv (f.lTensor S x) := by
    induction x with
    | tmul => simp [hfg]
    | add _ _ ih jh => simp [ih, jh]
  intro x
  obtain ⟨x, rfl⟩ := h.equiv.surjective x
  rw [LinearMap.mem_ker, hd, EmbeddingLike.map_eq_zero_iff,
    (Module.Flat.lTensor_exact S f.exact_subtype_ker_map) x]
  rintro ⟨y, rfl⟩
  induction y with
  | tmul a y => simpa using U.smul_mem a (hU y)
  | add _ _ ih jh => rw [map_add, map_add]; exact U.add_mem ih jh


private lemma kummer_surj_real
    (hr : Surjective (algebraMap K ℝ))
    (hs : σ ^ 2 = 1) (hall : ∀ g, g = 1 ∨ g = σ) :
    Surjective (G.kummerCompletion p) := by
  let f : (G.TpRep p).Z1 →ₗ[ℤ_[p]] G.Tp p := Z1.eval σ
  let U := (G.kummerCompletion p).range.comap H1.mk
  have h : (G.ρT p σ + 1).ker ≤ U.map f := by
    refine ker_bc (G.bettiT_baseChange η p) (G.bettiConj + 1) _ (fun x => ?_) _ ?_
    · simp [G.sigma_betti η σ hσ p]
    · intro b
      have hb : Surjective (G.extend K ℝ) := G.mapPts_surj _ hr
      obtain ⟨x, hx⟩ := hb (G.coPoint b)
      obtain ⟨z, hz, e⟩ := G.kummer_exp η σ hσ p hη x (G.coLog b) b.val
        (by rw [← extend_coPoint, ← hx, extend_extend]) (G.coLog_diff b)
      exact ⟨z, ⟨PadicCompletion.of p x, hz⟩, e⟩
  rintro ⟨q⟩
  have hz : q σ ∈ (G.ρT p σ + 1).ker := by
    change (G.TpRep p).ρ σ (q σ) + q σ = 0
    rw [add_comm, ← q.mul, ← sq, hs, q.one]
  obtain ⟨z, hz', e⟩ := h hz
  have he : z = q := Z1.ext fun g => by
    rcases hall g with rfl | rfl
    · rw [z.one, q.one]
    · exact e
  exact he ▸ hz'

end Exp

lemma kummer_surj_infinite [NumberField K] [Places K] (v : IPlace K)
    (G : GS v.Completion) [G.FiniteType] [G.IsSmooth] [G.GeomConnected] (p : Nat.Primes) :
    Surjective (G.kummerCompletion p) := by
  by_cases h : v.IsReal
  · let : Algebra v.Completion ℝ := (v.equivReal h).toRingHom.toAlgebra
    let : Algebra v.Completion ℂ := v.complexCompletion.toRingHom.toAlgebra
    have : IsScalarTower v.Completion ℝ ℂ := IsScalarTower.of_algebraMap_eq
      (fun x => (v.ofReal_equivReal h x).symm)
    let η : AlgebraicClosure v.Completion →ₐ[v.Completion] ℂ :=
      { v.toComplex.toRingHom with commutes' := fun _ => rfl }
    exact G.kummer_surj_real η v.localConj (v.localConj_spec h) p v.toComplex.surjective
      (v.equivReal h).surjective v.localConj_sq v.local_eq_or
  · have := v.subsingleton_gal h
    rintro ⟨q⟩
    have : q = 0 := CRep.Z1.ext fun g => by rw [Subsingleton.elim g 1, q.one]; rfl
    subst q
    exact ⟨0, map_zero _⟩

section Real

private lemma completion_quot {A : Type*} [AddCommGroup A] (p : Nat.Primes)
    (U : AddSubgroup A)
    (h : ∀ n : ℕ, U ≤ (nsmulAddMonoidHom (p.val ^ n)).range) :
    Bijective (PadicCompletion.map p (QuotientAddGroup.mk' U)) := by
  refine ⟨?_, PadicCompletion.map_surjective _ _ (QuotientAddGroup.mk'_surjective _)⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext n
  obtain ⟨a, ha⟩ := ModPow.mk_surjective p n (PadicCompletion.eval n x)
  apply_fun PadicCompletion.eval n at hx
  rw [PadicCompletion.eval_map, ← ha, ModPow.map_mk, map_zero,
    ModPow.mk_eq_zero] at hx
  obtain ⟨b,hb⟩ := hx
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective U b
  rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub] at hb
  obtain ⟨z, hz⟩ := h n ((QuotientAddGroup.eq_zero_iff _).mp hb)
  rw [← ha, map_zero, ModPow.mk_eq_zero]
  exact ⟨z+y, by rw [smul_add]; exact eq_sub_iff_add_eq.mp hz⟩

lemma alog_completion_real [Algebra K ℝ] (G : GS K) [G.IsSmooth] [G.GeomConnected]
    (p : Nat.Primes) :
    Finite (PadicCompletion p (G.pts ℝ)) ∧
      alog p (PadicCompletion p (G.pts ℝ)) = padicValNat p G.realComponents := by
  let U : AddSubgroup (G.pts ℝ) := (nsmulAddMonoidHom 2).range
  let e := Equiv.ofBijective _ (completion_quot p U
    (fun n => G.range_two_le_real (pow_ne_zero n p.prop.ne_zero)))
  have : U.FiniteIndex := G.finiteIndex_two_real
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [alog_congr p e, PadicCompletion.alog_of_finite,
    G.realComponents_eq_index_two, AddSubgroup.index_eq_card]
  rfl

end Real

variable [NumberField K] [Places K] (G : GS K)
    [G.FiniteType] [G.IsSmooth] [G.GeomConnected] (p : Nat.Primes)

lemma kummerLocCompletion_surjective_infinite (r : Ref K) (v : IPlace K) :
    Surjective (G.kummerLocCompletion p (r (.infinite v))) := by
  exact (CRep.h1Congr _).symm.surjective.comp
    ((G.bc (algebraMap K v.Completion)).kummer_surj_infinite v p)

lemma galProj_mem_selmerPowAbs (r : Ref K) (c : (G.TpRep p).H1)
    (hc : c ∈ G.selmerAbs p r) (n : ℕ) :
    (G.galProj p n).H1 c ∈ G.selmerPowAbs p n r := by
  rw [mem_selmerPowAbs]
  rw [mem_selmerAbs] at hc
  constructor
  · intro v
    obtain ⟨x, hx⟩ := hc v
    rw [← LinearMap.comp_apply, CRep.restH1_naturality, LinearMap.comp_apply,
      ← hx, kummerBounded_proj]
    exact ⟨_, rfl⟩
  · intro v
    rw [← LinearMap.comp_apply, CRep.restH1_naturality, LinearMap.comp_apply]
    obtain ⟨x, hx⟩ := G.kummerLocCompletion_surjective_infinite p r v
      ((G.TpRep p).restH1 (GalAbs.restrict (r (.infinite v))) c)
    rw [← hx, kummerLocCompletion_proj]
    exact ⟨_, rfl⟩

end GS

namespace CRep

variable {s : Set Nat.Primes} {p : Nat.Primes}

section
variable [NumberField K] [Places K]
    {G : GS K} [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (M : CRep ℤ_[p] (GalRam K s)) (e : M.absGal ≅ G.TpRep p)

lemma kummerLoc_bijective_infinite (r : Ref K) (v : IPlace K) :
    Bijective (M.kummerLoc e r (.infinite v)) :=
  ⟨M.kummerLoc_injective .., (h1Congr _).symm.surjective.comp
    (G.kummerLocCompletion_surjective_infinite p r v)⟩

variable {M} {N : CRep ℤ_[p] (GalRam K s)} {n : ℕ}
    (f : N.absGal ≅ G.torsGalP p n) (u : M ⟶ N)
    (h : u.absGal ≫ f.hom = e.hom ≫ G.galProj p n)
include e h

lemma range_reduce_infinite (r : Ref K) (v : IPlace K) :
    (u.loc r (.infinite v)).H1.range = (N.kummerPowLoc f r (.infinite v)).range := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := (M.kummerLoc_bijective_infinite e r v).2 c
    rw [kummerLoc_reduce e f u h]
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := PadicCompletion.eval_surjective p n x
    exact ⟨_, kummerLoc_reduce e f u h r _ y⟩

lemma selmer_reduce (r : Ref K) (c : M.H1) (hc : c ∈ M.selmer e r) :
    u.H1 c ∈ N.selmerPow f r := by
  have hloc (v : Place K) :
      N.locH1 r v (u.H1 c) = (u.loc r v).H1 (M.locH1 r v c) :=
    DFunLike.congr_fun (restH1_naturality _ u) c
  rw [mem_selmerPow]
  rw [mem_selmer] at hc
  constructor
  · intro v hv
    obtain ⟨x,hx⟩ := hc v hv
    rw [hloc, ← hx, kummerBounded_reduce e f u h]
    exact ⟨_, rfl⟩
  · intro v
    rw [hloc, ← range_reduce_infinite e f u h]
    exact ⟨_, rfl⟩

end

variable {Y : GS ℚ} [Y.FiniteType] [Y.IsSmooth] [Y.GeomConnected]
    (M : CRep ℤ_[p] (GalRam ℚ s))

lemma alog_loc_real (e : M.absGal ≅ Y.TpRep p) (r : Ref ℚ) :
    Finite (M.loc r (.infinite ratInf)).H1 ∧
      alog p (M.loc r (.infinite ratInf)).H1 = padicValNat p Y.realComponents := by
  let e' : PadicCompletion p (Y.pts ℝ) ≃ (M.loc r (.infinite ratInf)).H1 :=
    Equiv.ofBijective _ (M.kummerLoc_bijective_infinite e r ratInf)
  obtain ⟨_, h⟩ := Y.alog_completion_real p
  exact ⟨Finite.of_equiv _ e', (alog_congr p e'.symm).trans h⟩

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
