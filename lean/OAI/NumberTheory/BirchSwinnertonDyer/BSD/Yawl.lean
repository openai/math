module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Footrope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arithmetic
public import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CSplit

/-!
# Ordinary complexes of semi-abelian varieties

Here the local condition of `Sloop` is the bounded Kummer image,
by `Kelp`; at reduced level too we have precisely bounded Kummer
at finite places and Kummer at infinity.

In particular: identification of H¹ of N, integrally and after reduction,
and of H²-torsion for abelian varieties by descent; sequence for a
smooth exact sequence split at infinity
and surjective on bounded points at finite places; answers for split tori.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS
open P4 _root_.CategoryTheory CategoryTheory Function _root_.Matrix Matrix
variable (Y : GS ℚ) [Y.IsSemiAV] (p : Nat.Primes)

private abbrev betArch : Y.betti →ₗ[ℤ] Y.cof.archRep p :=
  (Y.cof.inc ℤ_[p]).comp Y.ofBetti.toLinearMap

private lemma betArch_base : IsBaseChange ℤ_[p] (Y.betArch p) :=
  IsBaseChange.comp_equiv _ _ (IsBaseChange.finitePow _ (IsBaseChange.linearMap ..))

private lemma betArch_conj (x) :
    (Y.cof.archRep p).ρ ratInf.localConj (Y.betArch p x) = Y.betArch p (Y.bettiConj x) := by
  change Y.cof.act p ratInf.conj *ᵥ Y.cof.inc ℤ_[p] (Y.ofBetti x) = _
  rw [IPlace.ratInf_conj,Y.cof.act_conj,← Coeff.inc_conj]
  refine congrArg _ (Y.perZ_injective ?_)
  refine (Y.emptyMotive.perZ_conj _).trans ?_
  change _ • Y.perZ (Y.ofBetti x) = Y.perZ (Y.ofBetti _)
  rw [perZ_ofBetti,perZ_ofBetti]; rfl

variable {Y} {Z : GS ℚ} [Z.IsSemiAV]

abbrev NatHom.archRep (j : Y ⟶ Z) : Y.cof.archRep p ⟶ Z.cof.archRep p :=
  (j.cof.rep p).res _

private lemma betArch_natural (j : Y ⟶ Z) (x) :
    j.archRep p (Y.betArch p x) = Z.betArch p (j.onBetti x) := by
  change _ = Z.cof.inc ℤ_[p] (Z.ofBetti (j.onBetti x))
  rw [j.ofBetti_onBetti]
  exact (funext ((Int.castRingHom ℤ_[p]).map_mulVec j.cof.matrix (Y.ofBetti x))).symm

private lemma arch_split (j : Y ⟶ Z) (s : Z.betti →ₗ[ℤ] Y.betti)
    (hs : ∀ x, j.onBetti (s x) = x)
    (hc : ∀ x, s (Z.bettiConj x) = Y.bettiConj (s x)) :
    ∃ t, t ≫ j.archRep p = 𝟙 _ := by
  have b := Z.betArch_base p
  let t := b.lift ((Y.betArch p).comp s)
  have e (x) : t (Z.betArch p x) = Y.betArch p (s x) := b.lift_eq _ _
  refine ⟨⟨t, fun g x => ?_, IsModuleTopology.continuous_of_linearMap _⟩, ?_⟩
  · rcases ratInf.local_eq_or g with rfl | rfl
    · rw [map_one,map_one]; rfl
    refine DFunLike.congr_fun (b.algHom_ext (t.comp ((Z.cof.archRep p).ρ _))
      (LinearMap.comp ((Y.cof.archRep p).ρ _) t) ?_) x
    intro y; rw [LinearMap.comp_apply,LinearMap.comp_apply _ t,betArch_conj,e,e,betArch_conj,hc]
  · refine CRep.hom_ext (DFunLike.congr_fun (b.algHom_ext
      ((j.archRep p).hom.comp t) LinearMap.id ?_))
    intro y; rw [LinearMap.comp_apply,e,betArch_natural,hs]; rfl

end BSD.Common.GS

namespace BSD.P4.Coeff
open Common Module

variable (V : Coeff) (p : Nat.Primes)

abbrev plusArch :
    V.plusOver ℤ_[p] ≃ₗ[ℤ_[p]] (V.archRep p).invariants :=
  LinearEquiv.ofEq _ _ (Submodule.ext fun x =>
    (mem_plusOver V _ x).trans (invariance_iff x).symm)

abbrev archBasis {ι : Type} (b : Basis ι ℤ V.plus) :=
  (V.plusBasisOver ℤ_[p] b).map (V.plusArch p)

lemma archBasis_apply {ι : Type} (b : Basis ι ℤ V.plus) (i : ι) :
    (V.archBasis p b i).val = V.inc ℤ_[p] (b i).val := by
  rw [archBasis, Basis.map_apply, plusBasisOver_apply]; rfl

lemma arch_rank {p} {S : Finset Nat.Primes} (h : V.Small S p) :
    finrank ℤ_[p] ((V.sloop h).X.Bh 0) = finrank ℤ V.plus := by
  have e : ((V.sloop h).X.Bh 0) ≃ₗ[ℤ_[p]] (V.archRep p).invariants :=
    (V.archRep p).h0Equiv
  rw [e.finrank_eq, finrank_eq_card_basis (V.archBasis p (finBasis ℤ _)), Fintype.card_fin]

end BSD.P4.Coeff

namespace BSD.Common
open P4 Strict Ordinary _root_.CategoryTheory CategoryTheory Function

open CRep _root_.HomologicalComplex HomologicalComplex
open Module hiding Finite Injective
open scoped BSD.ModuleTop

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "r" => Ref.canon ℚ

namespace CRep.Plan
variable {M : CRep ℤ_[p] (GalS ℚ S)} [IsModuleTopology ℤ_[p] M]
  {Y : GS ℚ} [Y.IsSemiAV] (e : M.absGal ≅ Y.TpRep p)
  (hp : p ∈ S) {T : M.Plan} (t : kelp e = T)

omit [IsModuleTopology ℤ_[p] M] in
abbrev castKeeps : T.keeps ≃ₗ[R] (kelp e).keeps :=
  LinearEquiv.ofEq _ _ (by rw [t])

abbrev castSpool (a : ℕ) :
    (T.pow a).creel (redRange M a) ≃ₗ[R] spool e a :=
  LinearEquiv.ofEq _ _ (by subst T; rfl)

def catchY : T.deck.Nh 1 ≃ₗ[R] Y.selmerAbs p r :=
  T.catchIso.trans ((castKeeps e t).trans (reelIso e hp))

def netY (a : ℕ) : (T.red a).Nh 1 ≃ₗ[R] Y.selmerPowAbs p a r :=
  ((T.pow a).net _).trans ((castSpool e t a).trans (reelIsoPow e hp a))

variable [Module.Finite ℤ_[p] M] [IsTorsionFree ℤ_[p] M]
variable (ht : T.Firm)

lemma reel_catchY (a : ℕ) (x) :
    Y.reel p a (catchY e hp t x) =
      netY e hp t a (homologyMap (ht.red_fit a).right.N 1 x) := by
  refine reel_square e hp a _ _ ?_
  change _ = global _ ((T.red a).ng 1 _)
  rw [(ht.red_fit a).right.ng]
  exact (h1Equiv_natural (M.toModPow a) _).symm

lemma descent_exact {A B : CochainComplex (PMod p) ℤ}
    {u : A ⟶ B} {a : ℕ} (h : IsReduction a u)
    {X Z : Type} [AddCommGroup Z] [Module R Z]
    (f : A.homology 1 ≃ X) (g : B.homology 1 ≃ₗ[R] Z)
    {v : X → Z} (hv : ∀ x, v (f x) = g (homologyMap u 1 x)) :
    Exact v ((h.proj 1).comp g.symm.toLinearMap) := by
  intro z
  obtain ⟨b, rfl⟩ := g.surjective z
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Subtype.ext_iff, h.coe_proj, Submodule.coe_zero, (h.ses.exact₃ 1).ex]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨f x, hv x⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨x, g.injective ((hv x).symm.trans hy)⟩

def rope (ap : Y.DivApproximation) : Y.Footrope p (T.deck.Nh 2) where
  approx := ap
  good := ⟨S, hp, M.unram_inflate e⟩
  b n := ((ht.reductions n).2.proj 1).comp (netY e hp t n).symm.toLinearMap
  exact n := descent_exact (ht.reductions n).2 (catchY e hp t).toEquiv
    (netY e hp t n) (reel_catchY e hp t ht n)
  surjective n := ((ht.reductions n).2.proj_surjective 1).comp
    (netY e hp t n).symm.surjective

end CRep.Plan

namespace GS
variable (Y : GS ℚ) [Y.IsSemiAV] (hp : p ∈ S) (h : Y.cof.Small S p)

/-- Deck for the bounded Kummer condition (`kelp_eq`). -/
abbrev yawl := Y.cof.sloop h
local notation "s" => yawl Y h
local notation "M" => Coeff.repS Y.cof h
local notation "T" => Coeff.bay Y.cof h

include hp

lemma regular_yawl : (s).Regular :=
  Ordinary.regular _ hp (fun q => (M).subsingleton_loc_invariants (Y.bark h) r (ratPlace q))

omit hp in
variable (p) in
lemma tangent_dim : finrank K (Y.cof.tangent p) = Y.dim :=
  (Y.tangent_rank p).trans (Y.finrank_lieOver.trans Y.finrank_lie)

lemma stripe_yawl : Stripe (s).N (Y.dim - (finrank ℤ Y.realLattice : ℤ)) := by
  rw [Y.realPlus.finrank_eq, ← Y.cof.arch_rank h, ← Y.tangent_dim p,
    ← Coeff.span_rank (Y.cof_noCrisFixed p) hp h]
  exact (Y.regular_yawl hp h).both

abbrev yawlIso : (s).Nh 1 ≃ₗ[R] Y.selmerAbs p r :=
  Plan.catchY _ hp (Y.kelp_eq h)

abbrev yawlIsoPow (n : ℕ) : ((T).red n).Nh 1 ≃ₗ[R] Y.selmerPowAbs p n r :=
  Plan.netY _ hp (Y.kelp_eq h) n

abbrev rope (ap : Y.DivApproximation) : Y.Footrope p ((s).Nh 2) :=
  Plan.rope _ hp (Y.kelp_eq h) (Coeff.firm h) ap

omit hp in
lemma alog_real : alog p (s).L = padicValNat p Y.realComponents :=
  (T).alog_L.trans ((M).alog_loc_real (Y.bark h) r).2

/-- Descent, under the bounded-points divisor approximation hypothesis. -/
lemma descent (ap : Y.DivApproximation) [Finite (Y.ShaPrimary p)] :
    Bijective (((Y.yawlIso hp h).symm.toLinearMap).comp (Y.selmerPoints p r)) ∧
      Nonempty (Y.ShaPrimary p ≃+ Submodule.torsion R ((s).Nh 2)) :=
  letI := (Y.stripe_yawl hp h).fg
  ⟨(Y.yawlIso hp h).symm.bijective.comp (Y.selmerPoints_bijective p r ap),
    (Y.rope hp h ap).torsion⟩

variable {Y} {X Z : GS ℚ} [X.IsSemiAV] [Z.IsSemiAV]
variable (x : X.cof.Small S p) (z : Z.cof.Small S p)

lemma yawl_natural (i : X ⟶ Y)
    (g : Foredeck.Holds (X.yawl x) (Y.yawl h) ((Ordinary.model S p).map (i.cof.repS x h))) (a) :
    (Y.yawlIso hp h (homologyMap g.N 1 a)).val =
      (i.onTpRep p).H1 (X.yawlIso hp x a).val := by
  have c := (X.cof.bay x).catch_natural T g a
  exact (congrArg ((M).inflateH1 (Y.bark h)) c).trans ((i.caps x h).inflate _)

omit hp in
lemma yawl_fit {i : X ⟶ Y} {j : Y ⟶ Z}
    (e : SmoothExact i j) (hr : ∃ t, t ≫ j.archRep p = 𝟙 _)
    (hf : ∀ q : S, Surjective (j.bc (algebraMap ℚ ℚ_[q.val])).bounded) :
    Foredeck.Fit (X.yawl x) (Y.yawl h) (Z.yawl z)
      ((Ordinary.model S p).map (i.cof.repS x h))
      ((Ordinary.model S p).map (j.cof.repS h z)) := by
  refine Plan.fit _ _ _ _ _ _ (e.ses_rep ..) ⟨Submodule.comap_top _, ?_⟩ (fun q => ?_)
  · rw [Submodule.map_top]
    obtain ⟨t, ht⟩ := hr
    apply LinearMap.range_eq_top.mpr
    change Surjective (j.archRep p).H1
    intro x
    refine ⟨t.H1 x, ?_⟩
    rw [← LinearMap.comp_apply,← Hom.H1_comp,ht,Hom.H1_id]; rfl
  · rw [← X.kelp_eq x, ← Y.kelp_eq h, ← Z.kelp_eq z]
    exact kelp_pull e (i.caps x h) (j.caps h z) (e.ses_rep ..) q (hf q)

end GS

namespace AV
variable (A : AV ℚ) (hp : p ∈ S) (h : A.cof.Small S p)

include hp in
lemma yawl_rank_iff [A.BlochSetup] :
    finrank R ((A.yawl h).Nh 1) = A.rank ↔ Finite (A.ShaPrimary p) := by
  have := (A.stripe_yawl hp h).fg
  rw [(A.yawlIso hp h).finrank_eq,
    (A.rope hp h A.approx).finite_iff (Module.Finite.equiv (A.yawlIso hp h)), A.rank_quay p, eq_comm]

end AV

namespace GS.splitTorus
open BlochArithmetic

variable {ι : Type} [_root_.Finite ι] (hp : p ∈ S) (h : (splitTorus ℚ ι).cof.Small S p)
local notation "T" => splitTorus ℚ ι
local notation "s" => yawl T h

lemma sha : Subsingleton (T).Sha := by
  have : Subsingleton ((T).galPts.H 1) :=
    subsingleton_of_forall_eq 0 ((Split.of_pi (Iso.refl _)).hilbert90)
  have := (T).galPts.h1Equiv.surjective.subsingleton
  exact Subtype.val_injective.subsingleton

include hp

lemma one :
    _root_.Finite ((s).Nh 1) ∧
      alog p ((s).Nh 1) = padicValNat p (2 ^ Nat.card ι) := by
  have : Subsingleton (T).Sha := sha
  have : _root_.Finite (T).allBounded :=
    Nat.finite_of_card_ne_zero (card_torus (ι := ι) ▸ pow_ne_zero _ (by decide))
  have e := Equiv.ofBijective _ ((T).descent hp h torus_approx).1
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← alog_congr p e, PadicCompletion.alog_of_finite, alog, card_torus]

lemma three :
    finrank R ((s).Nh 3) = Nat.card ι ∧ IsTorsionFree R ((s).Nh 3) := by
  obtain ⟨eq, tf⟩ := torus_three hp _ r ((T).bark h)
  let e := ((T).cof.bay h).nThree.symm
  exact ⟨e.finrank_eq.trans eq, Injective.moduleIsTorsionFree _ e.injective e.map_smul⟩

lemma two : Subsingleton ((s).Nh 2) := by
  have : Subsingleton (T).Sha := sha
  have w := (T).stripe_yawl hp h
  have := w.fg
  have t : finrank ℤ (T).realLattice = 0 := by rw [realLattice_splitTorus]; simp
  have e : (finrank R ((s).Nh 1) : ℤ) - finrank R ((s).Nh 2) + finrank R ((s).Nh 3) =
      (T).dim - (finrank ℤ (T).realLattice : ℤ) := w.rank
  rw [t, (three hp h).1, (FGP.finite_iff p _).mp (one hp h).1, dim_splitTorus] at e
  have : _root_.Finite ((s).Nh 2) := (FGP.finite_iff p _).mpr (by omega)
  have : Nonempty ((T).ShaPrimary p) := ⟨0⟩
  rw [← FGP.alog_zero_iff p, ← FGP.alog_torsion,
    ((T).rope hp h torus_approx).alog_torsion, alog_unique]

end GS.splitTorus

namespace AV
open GS

variable (A : AV ℚ) [A.BlochSetup]
local notation "I" => Fin A.rank
local notation "T" => GS.splitTorus ℚ I

lemma yawl_stripe (hp : p ∈ S) (h : A.G.cof.Small S p) :
    Stripe (A.G.yawl h).N A.rank := by
  have t := A.G.stripe_yawl hp h
  rw [finrank_eq_card_basis A.realBasisG, ← A.G.finrank_lie, finrank_eq_card_basis A.basisG,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_add, add_sub_cancel_left] at t
  exact t

variable (hp : p ∈ S) (h : A.G.cof.Small S p)

include h

lemma yawl_T : (T).cof.Small S p := (A.smoothExact_G.small_side h).1
lemma yawl_A : A.cof.Small S p := (A.smoothExact_G.small_side h).2

local notation "sT" => GS.yawl T (A.yawl_T h)
local notation "s" => GS.yawl A.G h
local notation "sA" => GS.yawl A.toGS (A.yawl_A h)

/-- The central triangle. -/
lemma yawl_central :
    Foredeck.Fit sT s sA
      ((Ordinary.model S p).map (A.inclG.cof.repS (A.yawl_T h) h))
      ((Ordinary.model S p).map (A.projG.cof.repS h (A.yawl_A h))) := by
  refine GS.yawl_fit _ _ _ A.smoothExact_G ?_ (fun _ => A.surjective_bounded_projG _)
  obtain ⟨t, ht, hc⟩ := A.bloch_csplit A.blochQ A.even_blochMult
  exact GS.arch_split _ _ t ht hc

abbrev yawl_proj (n : ℤ) : (s).Nh n →ₗ[R] (sA).Nh n :=
  (homologyMap (A.yawl_central h).right.N n).hom

include hp

lemma yawl_three :
    _root_.Finite ((s).Nh 3) ∧
      alog p ((s).Nh 3) = padicValNat p (A.blochMult ^ A.rank * A.dual.torsCount) :=
  let k := BlochArithmetic.bloch_three hp _ A r (A.G.bark h)
  let e := (A.G.cof.bay h).nThree.toEquiv
  letI := k.1
  ⟨Finite.of_equiv _ e, (alog_congr p e.symm).trans k.2⟩

lemma yawl_proj_keel :
    Keel (A.yawl_proj h 1) (padicValNat p (2 ^ A.rank)) := by
  obtain ⟨one, len⟩ := splitTorus.one hp (A.yawl_T h)
  rw [Nat.card_fin] at len
  rw [← len]
  have e := (A.yawl_central h).ses_N
  exact Keel.of_exact (inj_of_exact (e.exact₁' 0 1 rfl).exₗ
    (A.regular_yawl hp (A.yawl_A h)).zeroN) (e.exact₂ 1).exₗ
    (surj_of_exact (e.exact₃' 1 2 rfl).exₗ (splitTorus.two hp (A.yawl_T h)))

lemma yawl_one_iff :
    finrank R ((s).Nh 1) = A.rank ↔ _root_.Finite (A.ShaPrimary p) := by
  have := (A.stripe_yawl hp (A.yawl_A h)).fg
  rw [(A.yawl_proj_keel hp h).rank]
  exact A.yawl_rank_iff hp (A.yawl_A h)

lemma yawl_two_iff :
    _root_.Finite ((s).Nh 2) ↔ _root_.Finite (A.ShaPrimary p) := by
  have w := A.yawl_stripe hp h
  have := w.fg
  have e : (finrank R ((s).Nh 1) : ℤ) - finrank R ((s).Nh 2) + finrank R ((s).Nh 3) =
      A.rank := w.rank
  rw [(FGP.finite_iff p _).mp (A.yawl_three hp h).1] at e
  rw [FGP.finite_iff p, ← A.yawl_one_iff hp h]
  omega

lemma yawl_two [_root_.Finite (A.ShaPrimary p)] :
    _root_.Finite ((s).Nh 2) ∧ alog p ((s).Nh 2) = alog p (A.ShaPrimary p) := by
  have two := (A.yawl_two_iff hp h).mpr inferInstance
  refine ⟨two, ?_⟩
  have := (splitTorus.three hp (A.yawl_T h)).2
  have := (A.stripe_yawl hp (A.yawl_A h)).fg
  have e := (A.yawl_central h).ses_N
  have inj := inj_of_exact (e.exact₂ 2).exₗ (splitTorus.two hp (A.yawl_T h))
  have ran : (A.yawl_proj h 2).range = Submodule.torsion R ((sA).Nh 2) := by
    have := Finite.of_surjective _ (A.yawl_proj h 2).surjective_rangeRestrict
    refine le_antisymm (le_tors_of_finite _) (fun x hx => ?_)
    exact ((e.exact₃' 2 3 rfl).exₗ x).mp (tors_le_ker _ hx)
  rw [← (A.rope hp (A.yawl_A h) A.approx).alog_torsion, ← ran]
  exact alog_congr p (LinearEquiv.ofInjective _ inj).toEquiv

abbrev yawl_post (i : I) : (s).Nh 1 :=
  (A.G.yawlIso hp h).symm (A.G.moor p (A.liftJetty i))

abbrev yawl_toA : (s).Nh 1 →ₗ[R] A.selmerAbs p r :=
  (A.yawlIso hp (A.yawl_A h)).toLinearMap.comp (A.yawl_proj h 1)

lemma yawl_toA_post (i) :
    A.yawl_toA hp h (A.yawl_post hp h i) = A.moor p (A.jetty i) := by
  refine Subtype.ext ((GS.yawl_natural hp _ _ A.projG (A.yawl_central h).right _).trans ?_)
  rw [yawl_post, LinearEquiv.apply_symm_apply]
  exact A.liftJetty_moor p i

lemma yawl_inj (z : (I → R) →ₗ[R] (s).Nh 1) (m : ℕ) (hm : m ≠ 0)
    (hz : ∀ i, z (nail p i) = m • A.yawl_post hp h i) :
    Injective z :=
  fun _ _ e => (A.jetty_inj p ((A.yawl_toA hp h).comp z) m hm
    (fun i => by rw [LinearMap.comp_apply, hz, map_nsmul, yawl_toA_post]))
      (by rw [LinearMap.comp_apply _ z, LinearMap.comp_apply _ z, e])

lemma yawl_one [_root_.Finite (A.ShaPrimary p)] :
    ∃ f : (s).Nh 1 →ₗ[R] (I → R),
      Keel f (padicValNat p (2 ^ A.rank * A.torsCount)) ∧
      ∀ i, f (A.yawl_post hp h i) = nail p i := by
  obtain ⟨f, hf, e⟩ := A.jetty_keel p
  have k := hf.pull (e := (A.yawlIso hp (A.yawl_A h)).toLinearMap)
    (A.yawlIso hp (A.yawl_A h)).bijective
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) A.torsCount_pos.ne', Nat.cast_add]
  refine ⟨_, (A.yawl_proj_keel hp h).thenMap k, fun i => ?_⟩
  exact (congrArg f (A.yawl_toA_post hp h i)).trans (e i)

end AV
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
