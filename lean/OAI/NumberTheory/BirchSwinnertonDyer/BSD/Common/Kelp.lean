module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Infinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateModPow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact

/-!
# For semiabelian varieties: bounded Kummer equals the integral exponential condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open P4 _root_.CategoryTheory CategoryTheory Function
open Module hiding Finite Injective
open ZWeight CRep

variable (Y : GS ℚ) [Y.IsSemiAV] {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "r" => Ref.canon ℚ

namespace GS

abbrev tablets (Y : GS ℚ) (p q : Nat.Primes) :=
  PadicCompletion p (Y.boundedOver ℚ_[q])

variable (p) in
abbrev tabletsLog : Y.tablets p p →ₛₗ[toK] Y.LieOver K :=
  (Y.bc (algebraMap ℚ K)).completionLog p

variable (p) in
lemma tabletsLog_inv : InvertsP (Y.tabletsLog p) :=
  completionLog_invertsP ..

variable (p) in
lemma tablets_rank : finrank R (Y.tablets p p) = finrank K (Y.LieOver K) :=
  (Y.tabletsLog_inv p).finrank.symm

lemma finite_tablets {q} (ne : q ≠ p) : Finite (Y.tablets p q) :=
  (Y.bc (algebraMap ℚ ℚ_[q])).finite_bounded_completion p
    (Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop p.prop).mpr
      (fun e => ne (Subtype.ext e))))

end GS

namespace CRep
variable {Y} {M : CRep ℤ_[p] (GalS ℚ S)} (e : M.absGal ≅ Y.TpRep p)

abbrev rune (q : Nat.Primes) : Y.tablets p q →ₗ[R] (M.shore q).H1 :=
  M.kummerBounded e r (ratPlace q)

def kelp : M.Plan :=
  fun q => (rune e q).range

lemma kelp_keeps : (kelp e).keeps = M.selmer e r :=
  Submodule.ext fun x => ((kelp e).mem_keeps x).trans (M.mem_selmer_rat ..).symm

lemma rune_inj (q) : Injective (rune e q) :=
  M.kummerBounded_injective ..

lemma crisp_kelp (q) : Crisp (kelp e q) :=
  fun _ hc _ => (M.smul_mem_range_kummerBounded _ _ _ hc _).mp

abbrev tabletIso (q) : Y.tablets p q ≃ₗ[R] kelp e q :=
  LinearEquiv.ofInjective _ (rune_inj e q)

lemma finite_kelp {q} (ne : q ≠ p) : Finite (kelp e q) :=
  letI := Y.finite_tablets ne
  Finite.of_equiv _ (tabletIso e q).toEquiv

lemma kelp_rank : finrank R (kelp e p) = finrank K (Y.LieOver K) :=
  (tabletIso e p).finrank_eq.symm.trans (Y.tablets_rank p)

end CRep

namespace GS
section

variable (X : Coeff) (e : (X.matRep p).toCRep ≅ Y.TpRep p) (h : X.Small S p)

abbrev atBark : (X.repS h).absGal ≅ Y.TpRep p := e

lemma rune_inc (x) :
    (X.localRep p).zInc.H1 (rune (Y.atBark X e h) p x) =
      X.bub p ((Y.atChart p X e).symm (Y.tabletsLog p x)) := by
  obtain ⟨x,rfl⟩ := (Y.bc (algebraMap ℚ K)).bounded_completion_surjective p x
  obtain ⟨z,hz⟩ := (H1.mk_surjective (M := (X.localRep p).toCRep))
    (rune (Y.atBark X e h) p (PadicCompletion.of p x))
  have k := ((X.repS h).kummerBounded_of_mk_iff (Y.atBark X e h) r (ratPlace p) _ _).mp hz.symm
  erw [← hz, SHom.H1_mk,tabletsLog,completionLog_of]
  symm
  refine (Hodge.bkExp_eq_iff ..).mpr ?_
  exact Y.at_hasLog p X e x z k

lemma at_kelp_eq : kelp (Y.atBark X e h) = X.bay h := by
  funext q
  by_cases ne : q = p
  · subst q
    have : Module.Finite R (X.bay h p) := X.fg_raft p p
    apply (crisp_kelp ..).of_le
    · rintro _ ⟨x,rfl⟩
      change (X.localRep p).zInc.H1 _ ∈ X.sheet p p
      rw [Coeff.sheet_self]
      exact ⟨_,(Y.rune_inc X e h x).symm⟩
    · exact (kelp_rank _).trans ((Coeff.raft_rank (Y.at_noCrisFixed p X e)).trans
        (Y.atChart p X e).finrank_eq).symm
  · have := finite_kelp (Y.atBark X e h) ne
    have : Finite (X.bay h q) := X.finite_raft_of_ne ne
    exact (crisp_kelp ..).of_finite (X.crisp ..)

abbrev atTabletRaft (q) : Y.tablets p q ≃ₗ[R] X.raft p q :=
  (tabletIso (Y.atBark X e h) q).trans
    (LinearEquiv.ofEq _ _ (congrFun (Y.at_kelp_eq X e h) q))

include e h

lemma at_alog_raft (q) : alog p (X.raft p q) = alog p (Y.tablets p q) :=
  (alog_congr p (Y.atTabletRaft X e h q).toEquiv).symm

lemma at_weight_tablets {ι : Type} [Finite ι] (b : Basis ι K (Y.LieOver K)) :
    weight p (X.raftInc p p) (X.bub p ∘ b.map (Y.atChart p X e).symm) =
      weight p (Y.tabletsLog p) b := by
  rw [Basis.coe_map]
  have : Module.Finite R (Y.tablets p p) :=
    (inferInstance : Module.Finite R (PadicCompletion p (Y.bc (algebraMap ℚ K)).bounded))
  exact (based (Y.tabletsLog_inv p) b).weight_transport (Y.atTabletRaft X e h p)
    ((X.bub p).comp (Y.atChart p X e).symm.toLinearMap)
    (Y.rune_inc X e h) (by
      have i := (Coeff.based_page (Y.at_noCrisFixed p X e) (b.map (Y.atChart p X e).symm)).indep
      rw [Basis.coe_map] at i
      exact i)

omit h

lemma at_h0 (q : Nat.Primes) : Subsingleton (X.atPrime q p).V.invariants :=
  letI := Y.subsingleton_vpInv_loc p (ratPlace q).prolong
  (invCongr ((resFunctor (GalAbs.restrict (ratPlace q).prolong)).mapIso
    (OneMotive.extendIso _ e))).toEquiv.subsingleton

end

variable (h : Y.cof.Small S p)

abbrev bark : (Y.cof.repS h).absGal ≅ Y.TpRep p := Y.tpCofIso p

lemma tangent_rank (p : Nat.Primes) :
    finrank ℚ_[p] (Y.cof.tangent p) = finrank ℚ_[p] (Y.LieOver ℚ_[p]) :=
  (Y.cofLieChart p).finrank_eq

lemma kelp_eq : kelp (Y.bark h) = Y.cof.bay h :=
  Y.at_kelp_eq _ (Y.tpCofIso p) h

abbrev tabletRaft (q) : Y.tablets p q ≃ₗ[R] Y.cof.raft p q :=
  Y.atTabletRaft _ (Y.tpCofIso p) h q

include h

lemma alog_raft (q) : alog p (Y.cof.raft p q) = alog p (Y.tablets p q) :=
  Y.at_alog_raft _ (Y.tpCofIso p) h q

lemma weight_tablets {ι : Type} [Finite ι] (b : Basis ι K (Y.LieOver K)) :
    weight p (Y.cof.raftInc p p) (Y.cof.bub p ∘ b.map (Y.cofLieChart p).symm) =
      weight p (Y.tabletsLog p) b :=
  Y.at_weight_tablets _ (Y.tpCofIso p) h b

omit h

lemma cof_h0 (p q : Nat.Primes) : Subsingleton (Y.cof.atPrime q p).V.invariants :=
  Y.at_h0 _ (Y.tpCofIso p) q

end GS
namespace CRep
variable {Y} {M : CRep ℤ_[p] (GalS ℚ S)} [IsModuleTopology ℤ_[p] M]
  (e : M.absGal ≅ Y.TpRep p) (a : ℕ)

abbrev runeIso : (M.modPow a).absGal ≅ Y.torsGalP p a :=
  Y.modPowIsoOf e a

lemma runeIso_square :
    (M.toModPow a).absGal ≫ (runeIso e a).hom = e.hom ≫ Y.galProj p a :=
  Y.toModPow_modPowIsoOf e a

lemma kelp_pow (q : Nat.Primes) :
    (kelp e).pow a q = ((M.modPow a).kummerPowBounded (runeIso e a) r (ratPlace q)).range := by
  have h := kummerBounded_reduce _ _ _ (runeIso_square e a) r (ratPlace q)
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨_,(h x).symm⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := PadicCompletion.eval_surjective p a z
    exact ⟨_,⟨x,rfl⟩,h x⟩

local notation "arch" => Place.infinite ratInf

lemma kelp_pow_keeps :
    ((kelp e).pow a).keeps ⊓ ((M.toModPow a).loc r arch).H1.range.comap
      ((M.modPow a).locH1 r arch) = (M.modPow a).selmerPow (runeIso e a) r := by
  rw [range_reduce_infinite _ _ _ (runeIso_square e a)]
  refine Submodule.ext fun x => ?_
  rw [mem_selmerPow_rat,Submodule.mem_inf,Plan.mem_keeps]
  simp_rw [kelp_pow]
  rfl

end CRep

namespace CRep
variable {M N P : CRep ℤ_[p] (GalS ℚ S)}
  {X Y Z : GS ℚ} [X.IsSemiAV] [Y.IsSemiAV] [Z.IsSemiAV]

def Caps (e : M.absGal ≅ X.TpRep p) (e' : N.absGal ≅ Y.TpRep p)
    (i : X ⟶ Y) (f : M ⟶ N) : Prop :=
  f.absGal ≫ e'.hom = e.hom ≫ i.onTpRep p

namespace Caps
variable {e : M.absGal ≅ X.TpRep p} {e' : N.absGal ≅ Y.TpRep p}
  {i : X ⟶ Y} {f : M ⟶ N} (h : Caps e e' i f)

include h

lemma inflate (x) :
    N.inflateH1 e' (f.H1 x) = (i.onTpRep p).H1 (M.inflateH1 e x) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rw [Hom.H1_mk,inflateH1_mk,inflateH1_mk,Hom.H1_mk]
  refine congrArg H1.mk (Z1.ext (fun g => ?_))
  exact congrArg (fun a : M.absGal ⟶ Y.TpRep p => a (z (GalS.proj _ _ g))) h

lemma spot (v) (x) :
    (f.loc r v).H1 (M.kummerLoc e r v x) =
      N.kummerLoc e' r v (PadicCompletion.map p (i.onPts v.Completion) x) := by
  have k : f.loc r v ≫ (N.inflateLocIso e' r v).hom =
      (M.inflateLocIso e r v).hom ≫ (i.onTpRep p).res ((r).loc v) :=
    congrArg (fun a : M.absGal ⟶ Y.TpRep p => a.res ((r).loc v)) h
  apply (h1Congr (N.inflateLocIso e' r v)).injective
  rw [kummerLoc_inflate,h1Congr_apply, ← LinearMap.comp_apply, ← Hom.H1_comp,k,
    Hom.H1_comp,LinearMap.comp_apply, ← h1Congr_apply,kummerLoc_inflate]
  exact X.kummerLocCompletion_natural ..

end Caps

abbrev Hom.surf (f : M ⟶ N) (q : Nat.Primes) : (M.shore q).H1 →ₗ[R] (N.shore q).H1 :=
  (f.loc r (.finite (ratPlace q))).H1

abbrev splash (i : X ⟶ Y) (q : Nat.Primes) : X.tablets p q →ₗ[R] Y.tablets p q :=
  PadicCompletion.map p (i.bc (algebraMap ℚ ℚ_[q])).bounded

lemma Caps.rune_natural {e : M.absGal ≅ X.TpRep p} {e' : N.absGal ≅ Y.TpRep p}
    {i : X ⟶ Y} {f : M ⟶ N} (h : Caps e e' i f) (q : Nat.Primes) (x) :
    f.surf q (rune e q x) = rune e' q (splash i q x) := by
  rw [Hom.surf, rune, rune]
  erw [M.kummerBounded_apply e r (ratPlace q) x,
    N.kummerBounded_apply e' r (ratPlace q) (splash i q x), h.spot, splash,
    ← LinearMap.comp_apply (PadicCompletion.map ..), ← PadicCompletion.map_comp,
    ← LinearMap.comp_apply (PadicCompletion.map ..), ← PadicCompletion.map_comp]
  rfl

lemma local_pull
    {A B C D E F : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [Module R A] [Module R B] [Module R C] [Module R D] [Module R E] [Module R F]
    {i : A →ₗ[R] B} {j : B →ₗ[R] C} {a : A →ₗ[R] D} {b : B →ₗ[R] E} {c : C →ₗ[R] F}
    {f : D →ₗ[R] E} {g : E →ₗ[R] F}
    (h : Exact i j) (hj : Surjective j) (k : Exact f g) (hf : Injective f)
    (hc : Injective c) (hf' : ∀ x, f (a x) = b (i x)) (hg : ∀ y, g (b y) = c (j y)) :
    b.range.comap f = a.range ∧ b.range.map g = c.range := by
  constructor
  · apply le_antisymm
    · rintro x ⟨y,hy⟩
      have e : j y = 0 := hc (by rw [map_zero, ← hg, hy, k.apply_apply_eq_zero])
      obtain ⟨z,rfl⟩ := (h y).mp e
      exact ⟨z,hf ((hf' z).trans hy)⟩
    · rintro _ ⟨x,rfl⟩; exact ⟨_,(hf' x).symm⟩
  · apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨_,(hg x).symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hj x
      exact ⟨_,⟨y,rfl⟩,hg y⟩

lemma kelp_pull
    {i : X ⟶ Y} {j : Y ⟶ Z} {f : M ⟶ N} {g : N ⟶ P}
    {a : M.absGal ≅ X.TpRep p} {b : N.absGal ≅ Y.TpRep p} {c : P.absGal ≅ Z.TpRep p}
    (h : GS.SmoothExact i j) (hf : Caps a b i f) (hg : Caps b c j g)
    (s : StrictSES f g) (q : Nat.Primes)
    (hj : Surjective (j.bc (algebraMap ℚ ℚ_[q])).bounded) :
    (kelp b q).comap (f.surf q) = kelp a q ∧ (kelp b q).map (g.surf q) = kelp c q := by
  let v := Place.finite (ratPlace q)
  have t : LeftStrictSES (f.loc r v) (g.loc r v) := ⟨s.injective,s.inducing,s.exact,s.surjective⟩
  refine local_pull ?_ ?_ t.H1_exact ?_ (rune_inj ..) (hf.rune_natural q) (hg.rune_natural q)
  · exact PadicCompletion.map_exact p (h.bc _).bounded_exact hj
      ((Z.bc (algebraMap ℚ ℚ_[q])).boundedPTorsion_bounded p)
  · exact PadicCompletion.map_surjective p _ hj
  · have : Subsingleton (P.loc r v).invariants := P.subsingleton_loc_invariants c r _
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (t.exact_connecting_right x).mp hx
    rw [Subsingleton.elim y 0,map_zero]

end CRep
namespace CRep

lemma StrictSES.unram {M N P : CRep ℤ_[p] (GalAbs ℚ)} {i : M ⟶ N} {j : N ⟶ P}
    (s : StrictSES i j) (g : N.UnramOutside S) :
    M.UnramOutside S ∧ P.UnramOutside S := by
  constructor
  · intro v hv σ hσ
    have t : N.ρ σ = 1 := g v hv hσ
    change M.ρ σ = 1
    exact LinearMap.ext fun x => s.injective ((i.comm σ x).trans (by rw [t];rfl))
  · intro v hv σ hσ
    have t : N.ρ σ = 1 := g v hv hσ
    change P.ρ σ = 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y,rfl⟩ := s.surjective x
    rw [← j.comm,t]
    rfl

end CRep

private lemma ses_rep {X Y Z : Coeff} {i : X ⟶ Y} {j : Y ⟶ Z}
    (s : Matrix.Splitting i.matrix j.matrix) (p : Nat.Primes) :
    StrictSES (i.rep p) (j.rep p) := by
  let t := s.map (Int.castRingHom ℤ_[p])
  have h : Injective (i.rep p) := t.injective
  refine ⟨h,t.exact_iff,((i.rep p).cont.isClosedEmbedding h).isEmbedding.isInducing,
    ⟨⟨t.s.mulVec,by fun_prop⟩, fun z => ?_⟩⟩
  exact (Matrix.mulVec_mulVec ..).trans (by erw [t.ps,Matrix.one_mulVec])

namespace GS
variable {X Y Z : GS ℚ} [X.IsSemiAV] [Y.IsSemiAV] [Z.IsSemiAV]
  {i : X ⟶ Y} {j : Y ⟶ Z}

namespace SmoothExact
variable (s : SmoothExact i j)
include s

private lemma aux (p : Nat.Primes) :
    StrictSES (i.cof.rep p) (j.cof.rep p) :=
  ses_rep s.cof_splitting.some p

lemma small_side (h : Y.cof.Small S p) :
    X.cof.Small S p ∧ Z.cof.Small S p :=
  (s.aux p).unram h

lemma ses_rep (x : X.cof.Small S p) (y : Y.cof.Small S p) (z : Z.cof.Small S p) :
    StrictSES (i.cof.repS x y) (j.cof.repS y z) :=
  let t := s.aux p
  ⟨t.injective,t.exact,t.inducing,t.split⟩

end SmoothExact

end GS

lemma GS.NatHom.caps {X Y : GS ℚ} [X.IsSemiAV] [Y.IsSemiAV]
    (i : X ⟶ Y) (x : X.cof.Small S p) (y : Y.cof.Small S p) :
    Caps (X.bark x) (Y.bark y) i (i.cof.repS x y) :=
  i.tpCofIso_cof p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
