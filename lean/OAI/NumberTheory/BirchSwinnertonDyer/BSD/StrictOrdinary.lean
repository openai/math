module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.Stripe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic

/-!
# Ordinary Galois adapter

Make strict and non-strict complexes for given finite-place plan and
real condition. The ordinary coefficient restriction SES remains a
SES if conditions pull back on left and push forward on right on H¹.
In particular this applies to reduction of coefficients.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Function Common

variable {p : Nat.Primes} {ι : Type} [Finite ι]

local notation "R" => ℤ_[p]
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

namespace Plumb

variable (X : Plumb ι (PMod p))

abbrev finitePi (i : ℤ) : X.Ph i ≃ₗ[R] ∀ v, (X.L v).homology i :=
  (X.isoPH i ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv

lemma finitePi_apply (i : ℤ) (x : X.Ph i) (v : ι) :
    X.finitePi i x v = homologyMap (X.proj v) i x := by
  let e := ModuleCat.biproductIsoPi (fun v => (X.L v).homology i)
  have h : ((X.isoPH i).hom ≫ e.hom) ≫ ModuleCat.ofHom (LinearMap.proj v) =
      homologyMap (X.proj v) i := by
    rw [← ModuleCat.biproductIsoPi_inv_comp_π, Category.assoc, Iso.hom_inv_id_assoc,
      isoPH_π]
  exact ConcreteCategory.congr_hom h x

lemma finitePi_gp (i : ℤ) (x : X.Gh i) (v : ι) :
    X.finitePi i (X.gp i x) v = homologyMap (X.fin v) i x := by
  rw [finitePi_apply]
  have h : homologyMap X.tot.fin i ≫ homologyMap (X.proj v) i =
      homologyMap (X.fin v) i := by rw [← homologyMap_comp, biproduct.lift_π]
  exact ConcreteCategory.congr_hom h x

lemma finitePi_natural {Y : Plumb ι (PMod p)} (u : X ⟶ Y)
    (i : ℤ) (x : X.Ph i) (v : ι) :
    Y.finitePi i (homologyMap u.P i x) v =
      homologyMap (u.L v) i (X.finitePi i x v) := by
  rw [finitePi_apply, finitePi_apply]
  exact ConcreteCategory.congr_hom (homologyMap_square (biproduct.map_π u.L v) i) x

lemma finitePi_LP [DecidableEq ι] (i : ℤ) (v : ι) (x : (X.L v).homology i) :
    X.finitePi i (X.LP v i x) = Pi.single v x := by
  funext w
  rw [finitePi_apply, ← ModuleCat.comp_apply, ← homologyMap_comp]
  by_cases h : v = w
  · subst w
    rw [biproduct.ι_π_self, homologyMap_id, Pi.single_eq_same]
    rfl
  · rw [biproduct.ι_π_ne _ h, homologyMap_zero, Pi.single_eq_of_ne (Ne.symm h)]; rfl

end Plumb

namespace Ordinary

variable {S : Finset Nat.Primes}

local notation "r" => Ref.canon ℚ

abbrev model (S : Finset Nat.Primes) (p : Nat.Primes) :=
  Plumb.gal S ℤ_[p] r

variable (M : CRep ℤ_[p] (GalS ℚ S))

abbrev diagram := (model S p).obj M

abbrev atArch := M.loc r (SPlace.arch S)
abbrev atFin (q : S) := M.loc r (SPlace.rat q q.prop)

abbrev isoc : M.compact r ≅ (diagram M).C :=
  (Plumb.galRegroup S _ _).app M

abbrev hce (i : ℤ) : M.Hc r i ≃ₗ[R] (diagram M).Ch i :=
  ((homologyFunctor _ _ i).mapIso (isoc M)).toLinearEquiv

/-! ### Archimedean-relative classes -/

variable {M} {N : CRep ℤ_[p] (GalS ℚ S)}
abbrev dmap (u : M ⟶ N) : (diagram M).Dh 1 ⟶ (diagram N).Dh 1 :=
  homologyMap ((model S p).map u).D 1

lemma mono_dmap (u : M ⟶ N) (hu : Injective u) : Mono (dmap u) := by
  rw [ModuleCat.mono_iff_injective]
  change Injective (u.plusH 1)
  rintro x y e
  obtain ⟨x, rfl⟩ := M.prEquiv.surjective x
  obtain ⟨y, rfl⟩ := M.prEquiv.surjective y
  rw [CRep.prEquiv_natural, CRep.prEquiv_natural] at e
  have h := N.prEquiv.injective e
  exact congrArg _ (Subtype.ext <| funext fun g => hu (congrArg (fun z => z.val g) h))

variable (M)

abbrev global : (diagram M).Gh 1 ≃ₗ[R] M.H1 := M.h1Equiv
abbrev arch : (diagram M).Bh 1 ≃ₗ[R] (atArch M).H1 := (atArch M).h1Equiv
abbrev fin : (diagram M).Ph 1 ≃ₗ[R] ∀ q : S, (atFin M q).H1 :=
  ((diagram M).finitePi 1).trans (LinearEquiv.piCongrRight (fun q => (atFin M q).h1Equiv))

lemma arch_gb (x : (diagram M).Gh 1) :
    arch M ((diagram M).gb 1 x) = M.locH1 r (.infinite ratInf) (global M x) :=
  CRep.h1Equiv_rest (GalS.loc S r (.infinite ratInf)) x

lemma fin_gp (x : (diagram M).Gh 1) (q : S) :
    fin M ((diagram M).gp 1 x) q = M.locH1 r (.finite (ratPlace q)) (global M x) := by
  change (atFin M q).h1Equiv ((diagram M).finitePi 1 _ q) = _
  rw [Plumb.finitePi_gp]
  exact CRep.h1Equiv_rest (GalS.loc S r (.finite (ratPlace q))) x

lemma fin_LP (q : S) (x : ((diagram M).L q).homology 1) :
    fin M ((diagram M).LP q 1 x) = Pi.single q ((atFin M q).h1Equiv x) := by
  funext v
  change (atFin M v).h1Equiv ((diagram M).finitePi 1 _ v) = _
  rw [Plumb.finitePi_LP]
  by_cases e : v = q
  · subst v; simp
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, map_zero]

variable {M}

lemma arch_natural (u : M ⟶ N) (x : (diagram M).Bh 1) :
    arch N (homologyMap ((model S p).map u).B 1 x) =
      (u.loc r (.infinite ratInf)).H1 (arch M x) :=
  CRep.h1Equiv_natural _ x

lemma fin_natural (u : M ⟶ N) (x : (diagram M).Ph 1) (q : S) :
    fin N (homologyMap ((model S p).map u).P 1 x) q =
      (u.loc r (.finite (ratPlace q))).H1 (fin M x q) := by
  change (atFin N q).h1Equiv ((diagram N).finitePi 1 _ q) = _
  rw [Plumb.finitePi_natural]
  exact CRep.h1Equiv_natural (u.loc r (.finite (ratPlace q))) _

private lemma neg {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (L : CRep R G) (i : ℤ) (hi : i < 0) : Subsingleton (L.H i) :=
  letI : Subsingleton (L.cochains.X i) :=
    ModuleCat.isZero_iff_subsingleton.mp (CRep.cochains_isZero_neg hi)
  (L.cochains.clsMap_surjective i).subsingleton

variable (M)
variable [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

lemma integral (hp : p ∈ S) : (diagram M).Integral where
  stripe := {
    fg i := letI := M.fg_Hc r hp i; Module.Finite.equiv (hce M i)
    outside i hi := letI := M.Hc_support r hp i hi; (hce M i).surjective.subsingleton
    rank := by
      rw [← (hce M 1).finrank_eq, ← (hce M 2).finrank_eq,
        ← (hce M 3).finrank_eq, M.Hc_euler r hp]
      omega }
  fgB i := (atArch M).fg_H_local i
  negB := neg (atArch M)
  fgP i := by
    have (q : S) : Module.Finite R (((diagram M).L q).homology i) :=
      (atFin M q).fg_H_local i
    exact Module.Finite.equiv ((diagram M).finitePi i).symm
  negP i hi := by
    have (q : S) : Subsingleton (((diagram M).L q).homology i) := neg (atFin M q) i hi
    exact ((diagram M).finitePi i).injective.subsingleton

lemma regular (hp : p ∈ S) (hinv : ∀ q, Subsingleton (atFin M q).invariants) :
    (diagram M).Regular where
  toIntegral := integral M hp
  zeroP := by
    have (q : S) : Subsingleton (((diagram M).L q).homology 0) :=
      (atFin M q).h0Equiv.injective.subsingleton
    exact ((diagram M).finitePi 0).injective.subsingleton
  zeroG := by
    have : Subsingleton M.invariants :=
      ⟨fun x y => by
        have h := congrArg Subtype.val ((hinv ⟨p, hp⟩).allEq (M.restInv _ x) (M.restInv _ y))
        exact Subtype.ext h⟩
    exact M.h0Equiv.injective.subsingleton
  finB := by
    have := (integral M hp).fgB 1
    refine FGP.finite_of_torsion p _ (fun x => ?_)
    have : Finite (GalAbs ℝ) := finite_gal_arch ratInf
    let n := Nat.card (GalAbs ℝ)
    refine ⟨⟨(n : R), mem_nonZeroDivisors_of_ne_zero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')⟩, ?_⟩
    change (n : R) • x = 0
    apply (arch M).injective
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_zero]
    exact (atArch M).card_smul_H1 _

end Ordinary
end BSD.P4.Strict

namespace BSD.Common.CRep
open BSD.P4 Strict Ordinary _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Function

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "r" => Ref.canon ℚ

namespace Plan

variable {M : CRep ℤ_[p] (GalS ℚ S)}
variable (T : M.Plan) (L : Submodule ℤ_[p] (atArch M).H1)

abbrev span : Submodule R ((diagram M).Ph 1) :=
  (Submodule.pi Set.univ fun q : S => T q).comap (fin M).toLinearMap

lemma mem_span (x) : x ∈ T.span ↔ ∀ q : S, fin M x q ∈ T q :=
  show (∀ (q : S), q ∈ Set.univ → _) ↔ _ from
    ⟨fun h q => h q trivial, fun h q _ => h q⟩

abbrev store : Foredeck p S :=
  ⟨diagram M, T.span, L.comap (arch M).toLinearMap⟩

abbrev deck := T.store ⊤

abbrev piIso {ι : Type} {f : ι → Type} [∀ i, AddCommGroup (f i)] [∀ i, Module R (f i)]
    (U : ∀ i, Submodule R (f i)) : Submodule.pi Set.univ U ≃ₗ[R] ∀ i, U i where
  toFun x i := ⟨x.val i, x.prop i trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i => (y i).val, fun i _ => (y i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev spanIso : T.span ≃ₗ[R] ∀ q : S, T q :=
  ((fin M).ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective (fin M).surjective _)).trans (piIso _)

lemma gp_iff (x) :
    (diagram M).gp 1 x ∈ T.span ↔ global M x ∈ T.keeps := by
  simp_rw [mem_span, mem_keeps, fin_gp]
  exact Subtype.forall

def imageIso {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (e : B ≃ₗ[R] C)
    (hf : Injective f) (U : Submodule R C) (h : ∀ b, (∃ a, f a = b) ↔ e b ∈ U) : A ≃ₗ[R] U :=
  LinearEquiv.ofBijective
    ((e.toLinearMap.comp f).codRestrict _ (fun a => (h _).mp ⟨a, rfl⟩)) (by
      refine ⟨fun _ _ he => hf (e.injective (congrArg Subtype.val he)), ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨a, rfl⟩ := (h x).mpr hy
      exact ⟨a, rfl⟩)

abbrev creel : Submodule R M.H1 :=
  T.keeps ⊓ L.comap (M.locH1 r (.infinite ratInf))

def net : (T.store L).Nh 1 ≃ₗ[R] T.creel L :=
  imageIso _ (global M) (T.store L).ng_inj _ (by
    intro x
    rw [Foredeck.ng_image]
    exact and_congr (T.gp_iff x) (show arch M _ ∈ L ↔ _ by rw [arch_gb]; rfl))

def catchIso : T.deck.Nh 1 ≃ₗ[R] T.keeps :=
  (T.net ⊤).trans (LinearEquiv.ofEq _ _ (by simp [creel]))

lemma pr_down (x : M.Pr) :
    global M ((diagram M).dg 1 (M.prEquiv x)) = H1.mk (M.toZ x) :=
  (congrArg (global M) (M.prEquiv_fst x)).trans (M.h1Equiv_cls1 _)

def brace : (T.store L).Kh 1 ≃ₗ[R] T.stays :=
  imageIso _ M.prEquiv.symm (T.store L).kd_inj _ (by
    intro x
    obtain ⟨z, rfl⟩ := M.prEquiv.surjective x
    rw [LinearEquiv.symm_apply_apply, Foredeck.kd_image, ← Plumb.gp_dg, T.gp_iff, pr_down]
    rfl)

lemma brace_pr (x) : M.prEquiv (T.brace L x).val = (T.store L).kd 1 x :=
  M.prEquiv.apply_symm_apply _

lemma kn (x : T.deck.Kh 1) :
    (T.catchIso (T.deck.kn 1 x)).val = H1.mk (M.toZ (T.brace ⊤ x).val) := by
  exact (congrArg (global M) (T.deck.ng_kn 1 x)).trans
    ((congrArg (fun y => global M ((diagram M).dg 1 y)) (T.brace_pr ⊤ x).symm).trans (pr_down _))

variable {N P : CRep ℤ_[p] (GalS ℚ S)} (U : N.Plan) (V : P.Plan)
  (J : Submodule ℤ_[p] (atArch N).H1) (I : Submodule ℤ_[p] (atArch P).H1)
  {f : M ⟶ N} {g : N ⟶ P}

lemma catch_natural (h : Foredeck.Holds T.deck U.deck ((model S p).map f)) (x) :
    (U.catchIso (homologyMap h.N 1 x)).val = f.H1 (T.catchIso x).val := by
  change global N (U.deck.ng 1 _) = _
  rw [h.ng]
  exact h1Equiv_natural f _

local notation "F(" q ")" => Place.finite (ratPlace q)
local notation "A" => Place.infinite ratInf

lemma fit (s : StrictSES f g)
    (ha : J.comap (f.loc r A).H1 = L ∧ J.map (g.loc r A).H1 = I)
    (hf : ∀ q : S, (U q).comap (f.loc r F(q)).H1 = T q ∧ (U q).map (g.loc r F(q)).H1 = V q) :
    Foredeck.Fit (T.store L) (U.store J) (V.store I) ((model S p).map f) ((model S p).map g) := by
  have b := (s.loc r A).cochains
  have d := Plumb.ses_port ((model S p).map f) ((model S p).map g) s.cochains b
    (fun q => (s.loc r F(q)).cochains) .P
  refine ⟨s.cochains, ⟨b, ?_, ?_⟩, ⟨d, ?_, ?_⟩⟩
  · ext x
    change arch N (homologyMap ((model S p).map f).B 1 x) ∈ J ↔ arch M x ∈ L
    rw [arch_natural, ← ha.1]; rfl
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change arch P (homologyMap ((model S p).map g).B 1 x) ∈ I
      rw [arch_natural]
      exact ha.2.le ⟨_, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, e⟩ := ha.2.ge (show arch P y ∈ I from hy)
      obtain ⟨z, rfl⟩ := (arch N).surjective x
      exact ⟨z, hx, (arch P).injective ((arch_natural ..).trans e)⟩
  · ext x
    change homologyMap ((model S p).map f).P 1 x ∈ U.span ↔ x ∈ T.span
    rw [U.mem_span, T.mem_span]
    refine forall_congr' fun q => ?_
    rw [fin_natural, ← (hf q).1]; rfl
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change homologyMap ((model S p).map g).P 1 x ∈ V.span
      rw [V.mem_span]
      intro q
      rw [fin_natural]
      exact (hf q).2.le ⟨_, (U.mem_span x).mp hx q, rfl⟩
    · intro y hy
      choose x hx e using fun q => (hf q).2.ge ((V.mem_span y).mp hy q)
      obtain ⟨z, rfl⟩ := (fin N).surjective x
      exact ⟨z, (U.mem_span z).mpr hx,
        (fin P).injective (funext fun q => (fin_natural ..).trans (e q))⟩

variable (M) [IsModuleTopology ℤ_[p] M]

abbrev redRange (a : ℕ) : Submodule R (atArch (M.modPow a)).H1 :=
  LinearMap.range ((atArch M).toModPow a).H1

variable {M}

abbrev red (a : ℕ) := (T.pow a).store (redRange M a)

variable [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

lemma strictSES (a : ℕ) :
    StrictSES (p.val ^ a • 𝟙 M) (M.toModPow a) := by
  have := FGP.compact p M
  have := FGP.t2Space p M
  have e : ⇑(p.val ^ a • 𝟙 M).hom = fun x => (p : R) ^ a • x := by
    funext x
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; rfl
  refine .of_compact_discrete ?_ ?_ (M.toModPow_surjective a)
  · rw [e]
    exact smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
  · rw [e]
    exact M.toModPow_exact a

abbrev Firm := ∀ q : S, Crisp (T q)

variable {T} (h : T.Firm)

namespace Firm
include h

lemma red_fit (a : ℕ) :
    Foredeck.Fit T.deck T.deck (T.red a)
      ((model S p).map (p.val ^ a • 𝟙 M)) ((model S p).map (M.toModPow a)) := by
  refine fit _ _ _ _ _ _ (strictSES _) ⟨Submodule.comap_top _, Submodule.map_top _⟩ ?_
  intro q
  refine ⟨?_, rfl⟩
  change (T q).comap (p.val ^ a • 𝟙 (M.shore q)).H1 = _
  rw [Hom.H1_nsmul, Hom.H1_id]
  ext x
  change p.val ^ a • x ∈ T q ↔ _
  rw [← Nat.cast_smul_eq_nsmul R]
  exact ⟨fun hx => h q (Nat.cast_ne_zero.mpr (pow_ne_zero a p.2.ne_zero)) hx,
    fun hx => (T q).smul_mem _ hx⟩

lemma reductions (a : ℕ) :
    IsReduction a (h.red_fit a).right.K ∧ IsReduction a (h.red_fit a).right.N := by
  have hm (x : Plumb.Port S) :
      (Plumb.port _ x).map ((model S p).map (p.val ^ a • 𝟙 M)) = p.val ^ a • 𝟙 _ := by
    have := Plumb.gal_port_additive S R r x
    change (Plumb.gal S R r ⋙ Plumb.port _ x).map _ = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨hk, hn⟩ := (h.red_fit a).left.scalars _ hm
  unfold IsReduction
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← hk, ← hn]
  exact ⟨(h.red_fit a).ses_K, (h.red_fit a).ses_N⟩

end Firm
end Plan
end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
