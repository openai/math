module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

/-!
# Unramified descent by Lang

Apply Lang on the auxiliary-primary torsion: for unramified
torsion, Frobenius minus one is surjective there. We include
a direct proof of this fact.

A cocycle on G[n] unramified is therefore a Lang coboundary on
the same union of torsion groups. This is how we exhibit it as a
Kummer class of the bounded subgroup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

open CRep CategoryTheory

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace GS
variable (G : GS F) [G.IsSemiAV]

/-- Division points of the bounded subgroup. -/
def divisionPts (n : ℕ) : AddSubgroup G.galPts :=
  (G.galPoint.comp G.bounded.subtype).range.comap (nsmulAddMonoidHom n)

/-- Frobenius minus one. -/
def localLang : G.galPts →+ G.galPts :=
  (G.galPts.ρ (localFrob F) - 1).toAddMonoidHom

/-- Inertia fixes the division points and the Lang map hits all torsion
(of the given order dividing n). -/
structure Lang (n : ℕ) : Prop where
  fixed : ∀ x ∈ G.divisionPts n, ∀ g ∈ localInertia F, G.galPts.ρ g x = x
  solve : ∀ x : G.galPts, n • x = 0 → x ∈ (G.divisionPts n).map G.localLang

omit [LocalFld F] in
lemma mem_divisionPts (n) (x : G.galPts) :
    x ∈ G.divisionPts n ↔ ∃ y : G.bounded, G.galPoint y.val = n • x := Iff.rfl

omit [LocalFld F] in
lemma smul_mem_divisionPts (m n) (x : G.galPts) :
    n • x ∈ G.divisionPts m ↔ x ∈ G.divisionPts (m * n) := by
  simp only [mem_divisionPts, mul_smul]

omit [LocalFld F] in
lemma divisionPts_mono (m n : ℕ) :
    G.divisionPts m ≤ G.divisionPts (m * n) :=
  fun x hx => (G.smul_mem_divisionPts m n x).mp (nsmul_mem hx _)

lemma lang_one : G.Lang 1 where
  fixed x hx g _ := by
    obtain ⟨y,hy⟩ := (G.mem_divisionPts _ _).mp hx
    rw [one_smul] at hy
    rw [← hy, ρ_galPoint]
  solve x hx := by rw [one_smul] at hx; rw [hx]; exact zero_mem _

lemma Lang.coprime {G : GS F} [G.IsSemiAV]
    {m n} (hm : G.Lang m) (hn : G.Lang n) (c : m.Coprime n) :
    G.Lang (m*n) := by
  obtain ⟨a,b,e⟩ : ∃ a b : ℤ, ∀ x : G.galPts, a • (m • x) + b • (n • x) = x := by
    refine ⟨m.gcdA n, m.gcdB n, fun x => ?_⟩
    erw [smul_comm _ m, smul_comm _ n, ← Nat.cast_smul_eq_nsmul ℤ m, ← Nat.cast_smul_eq_nsmul ℤ n,
      ← mul_smul (m : ℤ) _ x, ← mul_smul (n : ℤ) _ x, ← add_smul, ← Nat.gcd_eq_gcd_ab, c.gcd_eq_one,
      Nat.cast_one, one_smul]
  constructor
  · intro x hx g hg
    rw [← e x, map_add, map_zsmul, map_zsmul,
      hm.fixed _ ((G.smul_mem_divisionPts _ _ _).mpr hx) g hg,
      hn.fixed _ ((G.smul_mem_divisionPts _ _ _).mpr (by rwa [mul_comm])) g hg]
  · intro x hx
    rw [← e x]
    refine add_mem (zsmul_mem ?_ _) (zsmul_mem ?_ _)
    · obtain ⟨y,hy,eq⟩ := hn.solve (m • x) (by rwa [← mul_smul, mul_comm])
      exact ⟨y, by rw [mul_comm]; exact G.divisionPts_mono n m hy, eq⟩
    · obtain ⟨y,hy,eq⟩ := hm.solve (n • x) (by rwa [← mul_smul])
      exact ⟨y,G.divisionPts_mono m n hy, eq⟩

end GS

namespace CRep
variable {R : Type} [CommRing R]
    (M : CRep R (GalAbs F)) [T2Space M]
    (h : localInertia F ≤ M.ρ.ker)

include h

lemma ker_frob_sub_one :
    (M.ρ (localFrob F) - 1).ker = M.invariants := by
  ext x
  change M.ρ (localFrob F) x - x = 0 ↔ ∀ σ, M.ρ σ x = x
  rw [sub_eq_zero]
  refine ⟨fun hx σ => ?_, fun h => h _⟩
  induction σ using GalAbs.local_induction with
  | inertia σ hσ => rw [show M.ρ σ = 1 from h hσ]; rfl
  | frob => exact hx
  | mul _ _ h₁ h₂ => rw [map_mul, Module.End.mul_apply, h₂, h₁]
  | closed =>
    exact isClosed_eq (continuous_ρ continuous_id' continuous_const) continuous_const

end CRep

namespace GS

variable (G : GS F) [G.IsSemiAV]

section
variable (p : Nat.Primes) (h : localInertia F ≤ (G.TpRep p).ρ.ker)

include h

private lemma inverseLang (x : G.TpRep p) :
    ∃ (k : ℕ) (y : G.TpRep p), (G.TpRep p).ρ (localFrob F) y - y = p.val ^ k • x := by
  let f := (G.TpRep p).ρ (localFrob F) - 1
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    unfold f
    rw [ker_frob_sub_one _ h]
    have := G.finite_local_torsion
    have : Subsingleton (Tate p (G.pts F)) := Tate.subsingleton_of_torsion_finite
    have : Subsingleton (G.TpRep p).invariants :=
      (G.tpInvEquiv p).symm.injective.subsingleton
    exact le_bot_iff.mp (fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : (G.TpRep p).invariants) 0))
  have ht : Module.IsTorsion ℤ_[p] ((G.TpRep p) ⧸ f.range) := by
    rw [← Module.finrank_eq_zero_iff_isTorsion]
    have := f.range.finrank_quotient_add_finrank
    rwa [LinearMap.finrank_range_of_inj hinj, add_eq_right] at this
  obtain ⟨⟨a,ha⟩,e⟩ := ht (x := f.range.mkQ x)
  change a • f.range.mkQ x = 0 at e
  rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero ha), mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at e
  refine ⟨a.valuation, ?_⟩
  change _ ∈ f.range
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change f.range.mkQ _ = 0
  rw [map_nsmul]
  exact (smul_eq_zero_iff_eq (PadicInt.unitCoeff (nonZeroDivisors.ne_zero ha))).mp e

omit h in
private lemma project_lift (x : G.galPts) (n : ℕ) (hx : p.val ^ n • x = 0) :
    ∃ y : G.TpRep p, ((G.galProj p n) y).val = x := by
  obtain ⟨y, hy⟩ := G.galProj_surjective p n ⟨x,hx⟩
  exact ⟨_, congrArg Subtype.val hy⟩

private lemma prim_fixed (x : G.galPts) (n : ℕ) (hx : p.val ^ n • x = 0)
    (g) (hg : g ∈ localInertia F) :
    G.galPts.ρ g x = x := by
  obtain ⟨y,rfl⟩ := G.project_lift p x n hx
  have e := (G.galProj p n).comm g y
  rw [show (G.TpRep p).ρ g = 1 from h hg] at e
  exact congrArg Subtype.val e.symm

private lemma prim_lang (x : G.galPts) (n : ℕ) (hx : p.val ^ n • x = 0) :
    ∃ y, G.localLang y = x ∧ ∃ k : ℕ, p.val ^ k • y = 0 := by
  obtain ⟨t,rfl⟩ := G.project_lift p x n hx
  obtain ⟨k,y,e⟩ := G.inverseLang p h t
  refine ⟨(G.galProj p (n+k) y).val, ?_, n+k, (G.galProj p _ y).prop⟩
  suffices he : (G.galProj p (n+k) (p.val ^ k • t)).val = (G.galProj p n t).val by
    rw [← he, ← e, map_sub, (G.galProj p (n+k)).comm]
    rfl
  clear y e
  change p.val ^ k • t (n+k) = t n
  induction k with
  | zero => rw [pow_zero, one_smul, add_zero]
  | succ k ih => rw [pow_succ, mul_smul, ← add_assoc, Tate.step, ih]

lemma lang_pow (n : ℕ) (hp : ‖(p.val : F)‖ = 1) :
    G.Lang (p.val ^ n) where
  fixed x hx g hg := by
    obtain ⟨b,hb⟩ := (G.mem_divisionPts _ _).mp hx
    obtain ⟨m,hm⟩ := G.exists_p_pow_smul_zero_of_away p hp (PadicCompletion.of p b)
    have he : ModPow.mk p (m+n) (p.val ^ m • b) = 0 := by
      rw [← PadicCompletion.eval_of, map_nsmul (PadicCompletion.of p)]
      exact (congrArg (PadicCompletion.eval (m+n)) hm).trans (map_zero _)
    obtain ⟨y,hy⟩ := (ModPow.mk_eq_zero ..).mp he
    have hxy : p.val ^ (m+n) • (G.galPoint y.val - x) = 0 := by
      rw [smul_sub, sub_eq_zero, ← map_nsmul,
        show p.val ^ (m+n) • y.val = _ from congrArg Subtype.val hy]
      rw [AddSubgroup.coe_nsmul, map_nsmul, hb, pow_add, mul_smul]
    have eq := G.prim_fixed p h _ _ hxy g hg
    rwa [map_sub, ρ_galPoint, sub_right_inj] at eq
  solve x hx := by
    obtain ⟨y,hy,k,hk⟩ := G.prim_lang p h x n hx
    refine ⟨y, (G.mem_divisionPts _ _).mpr ?_, hy⟩
    have ht (g) : G.galPts.ρ g (p.val ^ n • y) = p.val ^ n • y := by
      induction g using GalAbs.local_induction with
      | inertia g hg => rw [map_nsmul, G.prim_fixed p h _ _ hk g hg]
      | frob =>
        rw [map_nsmul, ← sub_eq_zero, ← smul_sub]
        change p.val ^ n • G.localLang y = _
        rwa [hy]
      | mul _ _ h₁ h₂ => rw [map_mul, Module.End.mul_apply, h₂, h₁]
      | closed =>
        exact isClosed_eq (continuous_ρ continuous_id' continuous_const) continuous_const
    obtain ⟨b,hb⟩ := G.galPoint_surj _ ht
    refine ⟨⟨b,G.mem_bounded_of_nsmul_mem _ (pow_ne_zero k p.prop.ne_zero) _ ?_⟩,hb⟩
    have e : p.val ^ k • b = 0 := G.galPoint_injective (by
      rw [map_nsmul, hb, smul_comm, hk, map_zero, smul_zero])
    rw [e]
    exact zero_mem _

end

lemma lang_of_all (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : Nat.Primes, p.val ∣ n →
      ‖(p.val : F)‖ = 1 ∧ localInertia F ≤ (G.TpRep p).ρ.ker) :
    G.Lang n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact G.lang_one
  | prime_pow p k hp hk =>
    obtain ⟨e,hp'⟩ := h ⟨p,hp⟩ (dvd_pow_self _ (by omega))
    exact G.lang_pow _ hp' k e
  | coprime m n _ _ c hm hn' =>
    refine (hm (by omega) ?_).coprime (hn' (by omega) ?_) c
    · exact fun p hp => h p (dvd_mul_of_dvd_left hp _)
    · exact fun p hp => h p (dvd_mul_of_dvd_right hp _)

variable {G} {n : ℕ}

lemma Lang.unram (h : G.Lang n) : localInertia F ≤ (G.torsGal n).ρ.ker := by
  intro g hg
  refine LinearMap.ext fun x => Subtype.ext (h.fixed x ((G.mem_divisionPts _ _).mpr ⟨0,?_⟩) g hg)
  rw [AddSubgroup.coe_zero, map_zero]
  exact x.prop.symm

/-- Kummer over F identifies bounded classes with all unramified classes. -/
lemma Lang.kummer [NeZero n] (h : G.Lang n) (c : (G.torsGal n).H1) :
    (∃ b : G.bounded, G.kummerMod n b.val = c) ↔ localInertia F ≤ c.ker := by
  cases c with | mk z =>
  let u := (G.galPts.ctorsIncl n).Z1 z
  have eq (b : G.bounded) :
      G.kummerMod n b.val = H1.mk z ↔ ∃ y : G.galPts, n • y = G.galPoint b.val ∧
        ∀ g, u g = G.galPts.coboundary y g :=
    G.kummerMod_eq_mk_iff ..
  rw [H1.ker_mk]
  constructor
  · rintro ⟨b,hb⟩ g hg
    obtain ⟨y,hy,e⟩ := (eq b).mp hb
    refine ⟨h.unram hg,Subtype.ext ?_⟩
    rw [show (z g).val = _ from e g, coboundary_apply,
      h.fixed y ((G.mem_divisionPts _ _).mpr ⟨b,hy.symm⟩) g hg, sub_self]
    rfl
  · intro hu
    obtain ⟨y,hy,e⟩ := h.solve _ (z (localFrob F)).prop
    obtain ⟨b,hb⟩ := (G.mem_divisionPts _ _).mp hy
    refine ⟨b,(eq b).mpr ⟨y,hb.symm,fun g => ?_⟩⟩
    induction g using GalAbs.local_induction with
    | inertia g hg =>
      rw [coboundary_apply, h.fixed y hy g hg, sub_self]
      exact congrArg Subtype.val (hu hg).2
    | frob => exact e.symm
    | mul _ _ h₁ h₂ => rw [Z1.mul, Z1.mul, h₁, h₂]
    | closed => exact isClosed_eq u.continuous (Z1.continuous _)

end GS

namespace GS

variable {K : Type} [Field K] [CharZero K] [Algebra K F]
    (G : GS K) [G.IsSemiAV]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

lemma Lang.loc {n : ℕ} [NeZero n] (h : (G.bc (algebraMap K F)).Lang n)
    (c : ((G.torsGal n).res (GalAbs.restrict i)).H1) :
    (∃ b : G.boundedOver F, G.kummerModLoc n i b.val = c) ↔ localInertia F ≤ c.ker := by
  rw [← ker_h1Congr (G.resCtors n i) c, ← h.kummer]
  refine exists_congr fun _ => ?_
  rw [← (h1Congr (G.resCtors n i)).injective.eq_iff, kummerModLoc_res]

lemma unram_tp_bc (p : Nat.Primes)
    (h : localInertia F ≤ ((G.TpRep p).res (GalAbs.restrict i)).ρ.ker) :
    localInertia F ≤ ((G.bc (algebraMap K F)).TpRep p).ρ.ker := by
  intro g hg
  let e := G.resTpRep p i
  apply LinearMap.ext
  intro y
  rw [show y = e.hom (e.inv y) by
        rw [← LinearMap.comp_apply, ← CRep.hom_comp, e.inv_hom_id]; rfl,
      ← e.hom.comm, show ((G.TpRep p).res (GalAbs.restrict i)).ρ g = 1 from h hg]
  rfl

lemma lang_pow_loc (p : Nat.Primes) (n : ℕ) (hp : ‖(p.val : F)‖ = 1)
    (h : localInertia F ≤ ((G.TpRep p).res (GalAbs.restrict i)).ρ.ker)
    (c : ((G.torsGalP p n).res (GalAbs.restrict i)).H1) :
    (∃ b : G.boundedOver F, G.kummerPowBounded p n i (ModPow.mk p n b) = c) ↔
      localInertia F ≤ c.ker := by
  cases c with | mk z =>
  let z' := ((G.torsGalP p n).res (GalAbs.restrict i)).abZ1.symm z
  have e := ((G.bc _).lang_pow p (G.unram_tp_bc i p h) n hp).loc G i (H1.mk z')
  rw [H1.ker_mk] at e ⊢
  refine Iff.trans ?_ (e.trans ?_)
  · refine exists_congr fun b => ?_
    rw [kummerPowBounded_mk, kummerPowLoc_mk_eq_iff, kummerModLoc_eq_mk_iff]
    rfl
  · refine forall_congr' fun g => imp_congr_right fun _ => ?_
    rw [Z1.mem_ker, Z1.mem_ker, LinearMap.ext_iff, LinearMap.ext_iff]
    rfl

end GS
end BSD.Common

namespace BSD.Common

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

lemma AV.Good.lang {A : AV F} (h : A.Good) {n : ℕ} (hn : (n : LocalRes F) ≠ 0) :
    A.Lang n := by
  refine A.lang_of_all n (by rintro rfl; simp at hn) fun p hp => ?_
  have hp' : (p.val : LocalRes F) ≠ 0 := by
    rintro he
    exact hn (zero_dvd_iff.mp (he ▸ map_dvd (Nat.castRingHom _) hp))
  refine ⟨?_, A.localUnram_ρT h p hp'⟩
  rw [← map_natCast (algebraMap (LocalInt F) F)]
  change ‖(p.val : LocalInt F)‖ = 1
  refine (LocalInt.norm_le_one _).eq_of_not_lt ?_
  rw [← LocalInt.residue_eq_zero, map_natCast]
  exact hp'

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
