module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShapiroH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier

/-!
# Top degree duality criterion

For an additive functor preserving surjections, perfect duality reduces
to the calculation of the size on coinduced modules and the existence
of a trace map. We'll use this criterion both locally and globally.

We test perfection in the direction Hom(M,Y) → Dual(T M). Injectivity
passes to quotient modules. Then surjectivity passes to quotients, too,
since T preserves surjections. We do not even need full right exactness
as input here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory Function Topology

variable {G : Type} [Group G] [TopologicalSpace G]

lemma StrictSES.exists_post {R : Type} [CommRing R] {X Y Z W : CRep R G}
    {u : X ⟶ Y} {v : Y ⟶ Z} (e : StrictSES u v) (f : Y ⟶ W) (h : u ≫ f = 0) :
    ∃ g : Z ⟶ W, v ≫ g = f := by
  have hk : LinearMap.ker v.hom ≤ LinearMap.ker f.hom := by
    intro y hy
    obtain ⟨x,rfl⟩ := (e.exact y).mp hy
    exact congrArg (·.hom x) h
  let q := v.hom.quotKerEquivOfSurjective e.surjective
  let g := ((LinearMap.ker v.hom).liftQ f.hom hk).comp q.symm.toLinearMap
  have hx (y : Y) : g (v y) = f.hom y := by
    exact congrArg ((LinearMap.ker v.hom).liftQ f.hom hk)
      (q.symm_apply_apply ((LinearMap.ker v.hom).mkQ y))
  refine ⟨⟨g, ?_, ?_⟩, hom_ext hx⟩
  · intro σ z
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [← v.comm,hx,hx,f.comm]
  · obtain ⟨s,hs⟩ := e.split
    exact (f.cont.comp s.continuous).congr fun z => by rw [Function.comp_apply, ← hx,hs]

namespace TopDuality

variable {n : ℕ} (T : CRep ℤ G ⥤ ModuleCat ℤ) [T.Additive]
    {Y : CRep ℤ G} (τ : QModZ.Dual (T.obj Y))
    {M N : CRep ℤ G}

def test : (M ⟶ Y) →+ QModZ.Dual (T.obj M) where
  toFun f := τ.comp (T.map f).hom.toAddMonoidHom
  map_zero' := by
    rw [T.map_zero]
    ext
    exact τ.map_zero
  map_add' f g := by
    rw [T.map_add]
    ext
    exact τ.map_add _ _

lemma test_apply (f : M ⟶ Y) (x : T.obj M) :
    test T τ f x = τ (T.map f x) := rfl

lemma test_comp (u : N ⟶ M) (f : M ⟶ Y) :
    test T τ (u ≫ f) = QModZ.dual (T.map u).hom.toAddMonoidHom (test T τ f) := by
  ext
  rw [test_apply, T.map_comp]
  rfl

variable {T τ}

lemma extend (hM : Injective (test T τ (M := M))) (hN : Surjective (test T τ (M := N)))
    (i : M ⟶ N) (hi : Injective (T.map i)) (f : M ⟶ Y) : ∃ g : N ⟶ Y, i ≫ g = f := by
  obtain ⟨ψ, hψ⟩ := QModZ.dual_surjective (T.map i).hom.toAddMonoidHom hi (test T τ f)
  obtain ⟨g,rfl⟩ := hN ψ
  exact ⟨g, hM ((test_comp _ _ _ _).trans hψ)⟩

private lemma bijective_pi {I : Type} [Finite I] {X : I → CRep ℤ G}
    (h : ∀ i, Bijective (test T τ (M := X i))) :
    Bijective (test T τ (M := pi X)) := by
  let := Fintype.ofFinite I
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hh (i) : pi.ι X i ≫ f = 0 := (h i).1 (by rw [test_comp, hf,map_zero,map_zero])
    rw [← Category.id_comp f, ← pi.total, Preadditive.sum_comp]
    simp [hh]
  · intro χ
    choose f hf using fun i => (h i).2 (test T χ (pi.ι X i))
    refine ⟨∑ i, pi.π X i ≫ f i, ?_⟩
    have hh (i) : test T τ (pi.π X i ≫ f i) = test T χ (pi.π X i ≫ pi.ι X i) := by
      rw [test_comp, hf, ← test_comp]
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hh i), ← map_sum, pi.total]
    ext
    rw [test_apply,T.map_id]
    rfl

private lemma bijective_order (hn : n ≠ 0) (h : Nat.card (M ⟶ Y) = n)
    (hc : Nat.card (T.obj M) = n)
    (f : M ⟶ Y) (x : T.obj M) (hx : test T τ f x = QModZ.generator n) :
    Bijective (test T τ (M := M)) := by
  have := NeZero.mk hn
  have : Finite (T.obj M) := Nat.finite_of_card_ne_zero (hc ▸ hn)
  have : Finite (M ⟶ Y) := Nat.finite_of_card_ne_zero (h ▸ hn)
  rw [Nat.bijective_iff_surjective_and_card,QModZ.card_dual,hc,h, ← AddMonoidHom.range_eq_top]
  refine ⟨AddSubgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (AddSubgroup.card_addSubgroup_dvd_card _)
    ?_),rfl⟩
  have hg := addOrderOf_map_dvd
    ((AddMonoidHom.eval x).comp (test T τ (M := M)).range.subtype)
    ((test T τ).rangeRestrict f)
  change addOrderOf (test T τ f x) ∣ _ at hg
  rw [hx, QModZ.order_generator] at hg
  rw [QModZ.card_dual, hc]
  exact hg.trans (addOrderOf_dvd_natCard _)

variable [IsTopologicalGroup G] [CompactSpace G] [DiscreteTopology Y]


private lemma bijective
    (hy : CyclicOf n Y)
    (hτ : QModZ.generator n ∈ Set.range τ)
    (hs : ∀ {M N : CRep ℤ G} [Finite M] [DiscreteTopology M] [DiscreteTopology N],
      KilledBy n M → ∀ f : M ⟶ N, Surjective f → Surjective (T.map f))
    (hc : ∀ U : Subgroup G, IsOpen (U : Set G) →
      ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
        (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ), φ.range ≤ U ∧
        Nat.card (T.obj ((Y.res φ).coind φ hφ)) = n)
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M] (k : KilledBy n M) :
    Bijective (test T τ (M := M)) := by
  have := hy.finite
  have cover (M : CRep ℤ G) [Finite M] [DiscreteTopology M] (k : KilledBy n M) :
      ∃ X : CRep ℤ G, Finite X ∧ DiscreteTopology X ∧ KilledBy n X ∧
        Bijective (test T τ (M := X)) ∧ ∃ f : X ⟶ M, Surjective f := by
    obtain ⟨U,hu,he⟩ := exists_cover_coind M k hy
    obtain ⟨H,_,_,φ,hφ,hle,hc⟩ := hc U hu
    obtain ⟨I,_,f,hf⟩ := he φ hφ hle
    have ky : KilledBy n ((Y.res φ).coind φ hφ) := KilledBy.coind _ _ hy.killed
    have := finite_coind φ hφ (Y.res φ)
    have := discrete_coind φ hφ (Y.res φ)
    refine ⟨_,inferInstance,inferInstance, KilledBy.piRep (fun _ => ky),
      bijective_pi (fun _ => ?_), f,hf⟩
    obtain ⟨x,hx⟩ := hτ
    obtain ⟨x,rfl⟩ := hs ky _ (coindTrace_surjective Y φ hφ) x
    exact bijective_order hy.ne_zero
      ((Nat.card_congr (coindAdjLeft φ hφ)).trans (card_end_cyclic hy)) hc
      (Y.coindTrace φ hφ) x hx
  have inj (M : CRep ℤ G) [Finite M] [DiscreteTopology M] (k : KilledBy n M) :
      Injective (test T τ (M := M)) := by
    obtain ⟨X,-,-,-,b,f,hf⟩ := cover M k
    intro g h eq
    have he : f ≫ g = f ≫ h := b.1 (by rw [test_comp, test_comp, eq])
    ext x
    obtain ⟨x,rfl⟩ := hf x
    exact congrArg (·.hom x) he
  refine ⟨inj M k, fun χ => ?_⟩
  obtain ⟨X,_,_,kX,b,f,hf⟩ := cover M k
  obtain ⟨g,hg⟩ := b.2 (test T χ f)
  have e := f.strictSES_ker hf
  have hg' : f.kerι ≫ g = 0 :=
    inj _ (kX.of_injective f.kerι.hom Subtype.val_injective) (by
      rw [test_comp, hg, ← test_comp, e.zero, map_zero, map_zero])
  obtain ⟨h,rfl⟩ := e.exists_post g hg'
  exact ⟨h, QModZ.dual_injective (T.map f).hom.toAddMonoidHom
    (hs kX _ hf) ((test_comp _ _ _ _).symm.trans hg)⟩

section Trace

structure Good (n : ℕ) {A : Type} [AddCommGroup A] (t : QModZ.Dual A) : Prop where
  inj : Injective t
  range : ∀ z, z ∈ Set.range t ↔ n • z = 0

variable [NeZero n] {A : Type} [AddCommGroup A] {t : QModZ.Dual A} (h : Good n t)

include h

private lemma Good.card : Nat.card A = n := by
  let f : A → QModZ.torsion n := fun a => ⟨t a, (h.range _).mp ⟨_,rfl⟩⟩
  have hf : Bijective f := by
    refine ⟨fun _ _ e => h.inj (Subtype.ext_iff.mp e), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := (h.range _).mpr hz
    exact ⟨a,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), QModZ.card_torsion]

private lemma Good.gen : QModZ.generator n ∈ Set.range t := by
  rw [h.range, ← addOrderOf_dvd_iff_nsmul_eq_zero, QModZ.order_generator]

end Trace

section Local

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] [NeZero n]
    (X : CRep ℤ (GalAbs F)) [Finite X] [DiscreteTopology X]

private lemma good_local : Good n (muInv F n) :=
  ⟨muInv_injective F n, muInv_range F n⟩

private lemma bijective_local (k : KilledBy n X) :
    Bijective (test (HFunctor ℤ (GalAbs F) 2) (muInv F n) (M := X)) := by
  refine bijective (muRep.isCyclicOf n F) good_local.gen ?_ ?_ X k
  · intros; apply surjective_H_local_two; assumption
  · intro U hu
    obtain ⟨L,_,_,_,_,i,hi,-⟩ := GalAbs.exists_local_extension U hu
    refine ⟨_,_,_,GalAbs.restrict i,GalAbs.restrict_isOpenEmbedding i,hi.le,?_⟩
    let e := (HFunctor ℤ (GalAbs L) 2).mapIso (muRep.restrictIso n i)
    exact (Nat.card_congr ((shapiroH _ (GalAbs.restrict_isOpenEmbedding i) _ 2)
      ≪≫ e).toLinearEquiv.toEquiv).trans good_local.card

lemma card_local (k : KilledBy n X) :
    Nat.card (X.H 2) = Nat.card (X ⟶ muRep F n) :=
  have := X.finite_H_local 2
  (QModZ.card_dual _).symm.trans (Nat.card_congr
    (Equiv.ofBijective _ (bijective_local X k)).symm)

lemma extend_local {Z : CRep ℤ (GalAbs F)} [Finite Z] [DiscreteTopology Z]
    (k : KilledBy n X) (l : KilledBy n Z)
    (i : X ⟶ Z) (hi : Injective (i.H 2)) (f : X ⟶ muRep F n) :
    ∃ g, i ≫ g = f :=
  extend (bijective_local X k).1 (bijective_local Z l).2 i hi f

lemma detect_local (k : KilledBy n X) (f : X ⟶ muRep F n)
    (h : ∀ x, f.H 2 x = 0) : f = 0 := by
  apply (bijective_local X k).1
  rw [map_zero]
  ext x
  change muInv F n (f.H 2 x) = 0
  rw [h,map_zero]

end Local

section Global
variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (r : Ref K) (hn : SupportedOn S n)


/-- Normalized by the boundary, including archimedean contributions.
This determines the trace: toCompact at μ is surjective. -/
def Normalized (t : QModZ.Dual ((muS K n hn).Hc r 3)) : Prop :=
  letI := Fintype.ofFinite (SPlace K S)
  ∀ x, t ((muS K n hn).toCompact r 2 x) =
    ∑ v : SPlace K S, muInv v.val.Completion n
      ((muS.atPlace K n hn r v).H 2 ((muS K n hn).localProj r v 2 x))

lemma exists_good :
    ∃ t : QModZ.Dual ((muS K n hn).Hc r 3), Normalized r hn t ∧ Good n t := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let := Fintype.ofFinite (SPlace K S)
  let Z := muS K n hn
  have kz := (muS.isCyclicOf hn K).killed
  let q : Z.localH r 2 →+ Z.Hc r 3 := (Z.toCompact r 2).hom.toAddMonoidHom
  have hq : Surjective q := Z.surjective_toCompact_two r (kz.admissible hn)
  let a (v : SPlace K S) := (muS.atPlace K n hn r v).H 2
  let f : QModZ.Dual (Z.localH r 2) := {
    toFun x := ∑ v : SPlace K S, muInv v.val.Completion n (a v (Z.localProj r v 2 x))
    map_zero' := by simp
    map_add' := by simp [Finset.sum_add_distrib]
  }
  have hh (x) : q x = 0 ↔ f x = 0 :=
    ((Z.loc_exact₃ r 2).ex x).trans (muS.range_locH hn r x)
  obtain ⟨t,ht⟩ := QModZ.factor q f (fun x hx => (hh x).mp hx)
  have he (x) : t (q x) = f x := DFunLike.congr_fun ht x
  refine ⟨t,he,?_,fun z => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := hq x
    rw [hh, ← he,hx]
  constructor
  · rintro ⟨x,rfl⟩
    rw [← map_nsmul, Z.killedBy_Hc r kz, map_zero]
  · intro hz
    by_cases hon : n = 1
    · rw [hon,one_smul] at hz
      exact ⟨0, by rw [hz,map_zero]⟩
    obtain ⟨m,hm,hd⟩ := Nat.exists_prime_and_dvd hon
    obtain ⟨w,hw⟩ := FPlace.below_surjective ℚ K (ratPlace ⟨m,hm⟩)
    let v := SPlace.finite w (by rw [← FPlace.p_below ℚ,hw]; exact hn ⟨m,hm⟩ hd)
    have ha (v : SPlace K S) : Surjective (a v) :=
      ((HFunctor ℤ _ 2).mapIso
        (asIso (muS.atPlace K n hn r v))).toLinearEquiv.surjective
    obtain ⟨y,hy⟩ := (muInv_range w.Completion n z).mpr hz
    obtain ⟨x,rfl⟩ := ha v y
    refine ⟨q (Z.localIncl r v 2 x), (he _).trans ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Fintype.sum_eq_single v]
    · rw [← ConcreteCategory.comp_apply (Z.localIncl r v 2), localIncl_proj]
      exact hy
    · intro v' hv'
      rw [← ConcreteCategory.comp_apply (Z.localIncl r v 2), localIncl_proj_ne _ _ hv'.symm]
      simp

def trace : QModZ.Dual ((muS K n hn).Hc r 3) := (exists_good r hn).choose

lemma normalized_trace : Normalized r hn (trace r hn) := (exists_good r hn).choose_spec.1

lemma good_trace : Good n (trace r hn) := (exists_good r hn).choose_spec.2

lemma trace_inclusion {m : ℕ} (d : m ∣ n) (hm : SupportedOn S m) (x : (muS K m hm).Hc r 3) :
    trace r hn ((muS.inclusion K n hn d).Hc r 3 x) = trace r hm x := by
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨y,rfl⟩ := (muS K m hm).surjective_toCompact_two r (muS.admissible K m hm) x
  let i := muS.inclusion K n hn d
  have hz := ConcreteCategory.congr_hom (toCompact_naturality r i 2) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hz
  refine (congrArg _ hz.symm).trans ((normalized_trace r hn _).trans
    (Eq.trans ?_ (normalized_trace r hm y).symm))
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have h : i.loc r v ≫ muS.atPlace K n hn r v =
      muS.atPlace K m hm r v ≫ muRep.inclusion _ d :=
    hom_ext fun x => muRep.ext
      (((muRep.val_along n (r v) (muRep.inclusion K d x)).trans
        (congrArg (r v) (muRep.val_inclusion K d x))).trans
        ((muRep.val_inclusion _ d _).trans (muRep.val_along m (r v) x)).symm)
  have h' : (i.loc r v).H 2 ≫ (muS.atPlace K n hn r v).H 2 =
      (muS.atPlace K m hm r v).H 2 ≫ (muRep.inclusion _ d).H 2 := by
    have h' := congrArg (HFunctor ℤ _ 2).map h
    rw [Functor.map_comp,Functor.map_comp] at h'
    exact h'
  rw [← ConcreteCategory.comp_apply (i.localH r 2),
    localProj_naturality,ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,h',ConcreteCategory.comp_apply,muInv_inclusion]

variable (X : CRep ℤ (GalS K S)) [Finite X] [DiscreteTopology X]

lemma bijective_global (k : KilledBy n X) :
    Bijective (test (HcFunctor ℤ S r 3) (trace r hn) (M := X)) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  refine bijective (muS.isCyclicOf hn K) (good_trace r hn).gen ?_ ?_ X k
  · intro _ _ _ _ _ k f hf
    exact surjective_Hc_three r (k.admissible hn) f hf
  · intro U hu
    obtain ⟨L,_,_,_,_,i,h,hi,-⟩ := GalRam.exists_extension U hu
    refine ⟨_,_,_,_,GalRam.restrict_isOpenEmbedding i h,hi.le,?_⟩
    let s := Ref.canon L
    let e := (HcFunctor ℤ S s 3).mapIso (muS.restrictIso i hn)
    exact (Nat.card_congr ((compactShapiro i h r s _ 3)
      ≪≫ e).toLinearEquiv.toEquiv).trans (good_trace s hn).card

lemma card_global (k : KilledBy n X) :
    Nat.card (X.Hc r 3) = Nat.card (X ⟶ muS K n hn) :=
  have := X.finite_Hc r (k.admissible hn) 3
  (QModZ.card_dual _).symm.trans (Nat.card_congr
    (Equiv.ofBijective _ (bijective_global r hn X k)).symm)

lemma retract_global (k : KilledBy n X) (i : muS K n hn ⟶ X)
    (hi : Injective (i.Hc r 3)) : ∃ g, i ≫ g = 𝟙 _ :=
  haveI : NeZero n := ⟨hn.ne_zero⟩
  extend (bijective_global r hn _ (muS.isCyclicOf hn K).killed).1
    (bijective_global r hn X k).2 i hi (𝟙 _)

end Global
end TopDuality
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
