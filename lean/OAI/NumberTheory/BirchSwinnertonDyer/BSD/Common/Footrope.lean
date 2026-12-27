module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.LatticeLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochArithmetic.ArithmeticAlgebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kelp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeakMWImpl

/-!
# Descent along the bounded-point Kummer condition

We give the calculation that will apply to the non-strict Selmer complex, here
in terms of its degree-one description and the universal coefficient sequence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function _root_.CategoryTheory CategoryTheory
open Module hiding Finite Injective

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "r" => Ref.canon ℚ

namespace GS
variable (Y : GS ℚ) [Y.IsSemiAV] (p)

abbrev reel (n : ℕ) : Y.selmerAbs p r →ₗ[R] Y.selmerPowAbs p n r :=
  (Y.galProj p n).H1.restrict (fun _ hx => Y.galProj_mem_selmerPowAbs p r _ hx n)

end GS

namespace CRep
variable {M : CRep ℤ_[p] (GalS ℚ S)}
  {Y : GS ℚ} [Y.IsSemiAV]
  (e : M.absGal ≅ Y.TpRep p) (hp : p ∈ S)

include hp in
def reelIso : (kelp e).keeps ≃ₗ[R] Y.selmerAbs p r :=
  ((kelp e).keeps.equivMapOfInjective (M.inflateH1 e) (M.inflateH1_injective e)).trans
    (LinearEquiv.ofEq _ _ (by rw [kelp_keeps, selmer_map _ _ _ hp]))

lemma reelIso_val (x) : (reelIso e hp x).val = M.inflateH1 e x.val := rfl

variable [IsModuleTopology ℤ_[p] M] (n : ℕ)

local notation "arch" => Place.infinite ratInf
abbrev spool :=
  (((kelp e).pow n).keeps ⊓ ((M.toModPow n).loc r arch).H1.range.comap
    ((M.modPow n).locH1 r arch) : Submodule R _)

def reelIsoPow : spool e n ≃ₗ[R] Y.selmerPowAbs p n r :=
  ((spool e n).equivMapOfInjective _ ((M.modPow n).inflateH1_injective (runeIso e n))).trans
    (LinearEquiv.ofEq _ _ (by rw [spool, kelp_pow_keeps, selmerPow_map _ _ _ hp (M.unram_inflate e)]))

lemma reel_square (x y) (h : (M.toModPow n).H1 x.val = y.val) :
    Y.reel p n (reelIso e hp x) = reelIsoPow e hp n y :=
  Subtype.ext (((inflateH1_natural _ _ _ _ (runeIso_square e n) x.val).symm.trans
    (congrArg _ h)))

end CRep


namespace GS

variable (Y : GS ℚ) [Y.IsSemiAV]

/-- The part respectively of the descent and universal coefficient sequences
that we need here. `J` plays degree two; `b` is the Bockstein.
Both obstruction maps are surjective. The approximation hypothesis is
automatic here for abelian varieties and split tori. -/
structure Footrope (p : Nat.Primes) (J : Type*) [AddCommGroup J] [Module ℤ_[p] J] where
  approx : Y.DivApproximation
  good : ∃ S : Finset Nat.Primes, p ∈ S ∧ (Y.TpRep p).UnramOutside S
  b (n : ℕ) : Y.selmerPowAbs p n r →ₗ[ℤ_[p]] FGP.tors p n J
  exact (n : ℕ) : Exact (Y.reel p n) (b n)
  surjective (n : ℕ) : Surjective (b n)

namespace Footrope
variable {Y} {J : Type*} [AddCommGroup J] [Module ℤ_[p] J] (f : Footrope Y p J)

local notation "W" => GS.selmerAbs Y p r
local notation "Pts" => PadicCompletion p (GS.allBounded Y)
local notation "i" => GS.selmerPoints Y p r

variable (n : ℕ)
local notation "sh" => ntors (GS.Sha Y) (p.val ^ n)
local notation "π" => GS.reel p Y n
local notation "o" => GS.selmerPowObs Y p n r

include f

lemma obs_surj : Surjective o := by
  obtain ⟨_,hp,hu⟩ := f.good
  exact Y.selmerPowObs_surjective p n r f.approx hp hu

lemma obs_exact : Exact ((π).comp i) o := by
  intro x
  rw [Y.selmerPow_exact p n r f.approx]
  have h (y) : π (i y) = Y.selmerPowPoints p n r (PadicCompletion.eval n y) :=
    Subtype.ext (Y.selmerPoints_proj p n r y)
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := PadicCompletion.eval_surjective p n z
    exact ⟨y,h y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(h y).symm⟩

/-- Factor the second obstruction (universal coefficient) through the
first (Kummer descent). -/
def factor : sh →+ FGP.tors p n J :=
  (o).liftOfSurjective (f.obs_surj n)
    ⟨(f.b n).toAddMonoidHom, fun x hx => by
      obtain ⟨y,rfl⟩ := (f.obs_exact n x).mp hx
      exact (f.exact n).apply_apply_eq_zero (i y)⟩

lemma factor_obs (x) : f.factor n (o x) = f.b n x := by
  simp [factor]


lemma factor_surjective : Surjective (f.factor n) := by
  intro x
  obtain ⟨y,rfl⟩ := f.surjective n x
  exact ⟨_,f.factor_obs n y⟩

lemma factor_exact : Exact (o ∘ π) (f.factor n) := by
  intro x
  constructor
  · obtain ⟨y,rfl⟩ := f.obs_surj n x
    rw [f.factor_obs, f.exact n]
    rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨y,rfl⟩
    rw [comp_apply, f.factor_obs, (f.exact n).apply_apply_eq_zero]

lemma points_bijective [Finite (Y.ShaPrimary p)] : Bijective i :=
  Y.selmerPoints_bijective p r f.approx

lemma factor_bijective [Finite (Y.ShaPrimary p)] : Bijective (f.factor n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_),f.factor_surjective n⟩
  obtain ⟨y,rfl⟩ := (f.factor_exact n x).mp hx
  obtain ⟨z,rfl⟩ := f.points_bijective.2 y
  exact (f.obs_exact n).apply_apply_eq_zero z

lemma finite_ntors : Finite sh := by
  obtain ⟨_,hp,hu⟩ := f.good
  have := Y.finite_selmerPowAbs_of_unram p n r _ hp hu
  exact Finite.of_surjective _ (f.obs_surj n)


omit f in
private lemma nsmul_zero {B : Type*} [AddCommGroup B] [Module R B] [Finite B] (x : B) :
    p.val ^ alog p B • x = 0 := by
  let := Fintype.ofFinite B
  rw [← FGP.card_eq,Nat.card_eq_fintype_card,card_nsmul_eq_zero]

variable [Module.Finite ℤ_[p] J]

lemma torsion [Finite (Y.ShaPrimary p)] :
    Nonempty (Y.ShaPrimary p ≃+ Submodule.torsion R J) := by
  obtain ⟨k,h,k'⟩ := ((PPrimary.ntors_eq Y.Sha p).and (FGP.eventually_tors p J)).exists
  change Nonempty (PPrimary.part Y.Sha p ≃+ _)
  rw [← h, ← k']
  exact ⟨AddEquiv.ofBijective _ (f.factor_bijective k)⟩

lemma alog_torsion [Finite (Y.ShaPrimary p)] :
    alog p (Submodule.torsion R J) = alog p (Y.ShaPrimary p) :=
  alog_congr p f.torsion.some.symm.toEquiv

private lemma uniform (c : ℕ) (hc : ∀ y : W, p.val ^ c • y ∈ (i).range) (x : sh) :
    p.val ^ (c + alog p (Submodule.torsion R J)) • x = 0 := by
  rw [pow_add,mul_smul]
  have h : f.factor n (p.val ^ alog p (Submodule.torsion R J) • x) = 0 := by
    apply Submodule.inclusion_injective (FGP.tors_le p n)
    rw [map_zero,map_nsmul,map_nsmul,nsmul_zero]
  obtain ⟨y,hy⟩ := (f.factor_exact n _).mp h
  obtain ⟨z,hz⟩ := hc y
  rw [← hy,comp_apply,← map_nsmul,← map_nsmul,← hz]
  exact (f.obs_exact n).apply_apply_eq_zero z


lemma finite_iff (fg : Module.Finite R W) :
    Finite (Y.ShaPrimary p) ↔ finrank R Pts = finrank R W := by
  refine ⟨fun _ => (LinearEquiv.ofBijective _ f.points_bijective).finrank_eq,fun rank => ?_⟩
  let U := (i).range
  have t : Finite (W ⧸ U) := by
    have h := U.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj (Y.selmerPoints_injective p r), rank] at h
    exact (FGP.finite_iff p _).mpr (by omega)
  let c := alog p (W ⧸ U)
  let d := c + alog p (Submodule.torsion R J)
  have hc (y : W) : p.val ^ c • y ∈ (i).range :=
    (Submodule.Quotient.mk_eq_zero U).mp ((map_nsmul U.mkQ _ _).trans (nsmul_zero _))
  have h : PPrimary.part Y.Sha p = ntors Y.Sha (p.val ^ d) := by
    refine le_antisymm ?_ (PPrimary.le_part ..)
    rintro x ⟨n,hn⟩
    exact congrArg Subtype.val (f.uniform n c hc ⟨x,hn⟩)
  change Finite (PPrimary.part Y.Sha p)
  rw [h]
  exact f.finite_ntors d


end Footrope
end GS

namespace GS
variable (Y : GS ℚ) [Y.IsSemiAV] (p)

/-- The integral Selmer class of a bounded point. -/
abbrev moor : Y.allBounded →+ Y.selmerAbs p r :=
  (Y.selmerPoints p r).toAddMonoidHom.comp (PadicCompletion.of p)

lemma moor_val (x) : (Y.moor p x).val = Y.kummer p x.val :=
  Y.selmerPoints_of ..

end GS
namespace AV
open P4.Strict

variable (A : AV ℚ)

lemma mem_jetty (q : Nat.Primes) (x) : x ∈ A.boundedOver ℚ_[q] := by
  unfold GS.boundedOver
  rw [GS.bounded_eq_top_of_isAV]
  trivial

lemma approx : A.DivApproximation :=
  fun _ _ => ⟨0,fun q => A.mem_jetty q _⟩

lemma mem_roost (x) : x ∈ A.allBounded :=
  (A.mem_allBounded x).mpr (fun q => A.mem_jetty q _)

open PadicCompletion BlochArithmetic

variable [A.BlochSetup] (p)

abbrev jetty (i : Fin A.rank) : A.allBounded :=
  ⟨A.blochP i,A.mem_roost _⟩

abbrev liftJetty (i : Fin A.rank) : A.G.allBounded :=
  ⟨A.liftP i,A.liftP_mem_allBounded i⟩

lemma liftJetty_moor (i) :
    (A.projG.onTpRep p).H1 (A.G.moor p (A.liftJetty i)).val =
      (A.moor p (A.jetty i)).val := by
  rw [GS.moor_val,GS.moor_val,GS.kummer_natural]
  exact congrArg _ (A.projG_liftP i)


local notation "I" => Fin A.rank
local notation "Pts" => PadicCompletion p (GS.allBounded A.toGS)

lemma foredeckQuay :
    ∃ f : Pts →ₗ[R] (I → R), Keel f (padicValNat p A.torsCount) ∧
      ∀ i, f (of p (A.jetty i)) = nail p i := by
  obtain ⟨X,y,c⟩ := Frame.exists_of_basis _ A.isMWBasis_blochP A.torsCount_pos.ne'
  obtain ⟨s,h,k⟩ := X.keel_spec p
  have b : Keel (X.keel p) (padicValNat p A.torsCount) :=
    ⟨s,h,by rw [k,alog,c];rfl⟩
  let e := PadicCompletion.map p A.allBounded.subtype
  have he : Bijective e := by
    have u : Surjective A.allBounded.subtype := fun x => ⟨⟨x,A.mem_roost x⟩,rfl⟩
    exact ⟨map_injective_of_sat p _ Subtype.val_injective (fun _ x _ => u x),map_surjective p _ u⟩
  refine ⟨_,b.pull he,fun i => ?_⟩
  rw [nail,Pi.basisFun_apply,LinearMap.comp_apply]
  unfold e
  rw [map_of,← X.keel_of_sec,y,linComb_single]
  rfl


include A in
lemma rank_quay : finrank R Pts = A.rank := by
  obtain ⟨f,h,_⟩ := A.foredeckQuay p
  rw [h.rank,columns_rank,Nat.card_fin]

lemma jetty_keel [Finite (A.ShaPrimary p)] :
    ∃ f : A.selmerAbs p r →ₗ[R] (I → R), Keel f (padicValNat p A.torsCount) ∧
      ∀ i, f (A.moor p (A.jetty i)) = nail p i := by
  obtain ⟨f,h,k⟩ := A.foredeckQuay p
  let u := LinearEquiv.ofBijective _ (A.selmerPoints_bijective p r A.approx)
  exact ⟨_,h.pull (e := u.symm.toLinearMap) u.symm.bijective,
    fun i => (congrArg f (u.symm_apply_apply _)).trans (k i)⟩


lemma jetty_inj (z : (I → R) →ₗ[R] A.selmerAbs p r) (m : ℕ) (hm : m ≠ 0)
    (hz : ∀ i, z (nail p i) = m • A.moor p (A.jetty i)) :
    Injective z := by
  obtain ⟨f,h,k⟩ := A.foredeckQuay p
  let t := nailgun p (fun i => m • of p (A.jetty i))
  have v (i) : t (nail p i) = m • of p (A.jetty i) := pound ..
  have e : z = (A.selmerPoints p r).comp t := by
    refine (Pi.basisFun R I).ext (fun i => (hz i).trans ?_)
    rw [LinearMap.comp_apply,v,map_nsmul]
    rfl
  rw [e]
  exact (A.selmerPoints_injective p r).comp (h.cost t m hm (fun i => by rw [v,map_nsmul,k])).inj

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
