module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cycl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CupCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTSecond
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.TopDuality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.Mu

/-!
# Finite duality implementation

Apply degree two/card computations of Cohom PTSecond. Left radical
vanishes because its member induces additive splitting of the coefficient
extension, by top duality.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

namespace FiniteImpl

open _root_.CategoryTheory CategoryTheory Function
variable {R : Type} [CommRing R]
variable {n : ℕ} [NeZero n]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : CRep R G} {Y : CRep ℤ G}

private def bridge (e : M.ab ≅ Y) (i : ℤ) : M.H i ≃+ Y.H i :=
  ((M.HAb i).symm ≪≫ (HFunctor ℤ G i).mapIso e).toLinearEquiv.toAddEquiv

private lemma bridge_zero {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : M.ab ≅ Y) (φ : H →ₜ* G) (i : ℤ) (x : M.H i) :
    Y.restH φ i (bridge e i x) = 0 ↔ M.restH φ i x = 0 := by
  obtain ⟨x, rfl⟩ := (M.HAb i).toLinearEquiv.surjective x
  have a : M.restH φ i ((M.HAb i).toLinearEquiv x) =
      ((M.res φ).HAb i).toLinearEquiv (M.ab.restH φ i x) :=
    (ConcreteCategory.congr_hom
      (forgetHIso_naturality _ _ i _ _ (M.cochainsAb_rest φ)) x).symm
  change Y.restH φ i (e.hom.H i ((M.HAb i).toLinearEquiv.symm _)) = 0 ↔ _
  rw [LinearEquiv.symm_apply_apply, a, ← ConcreteCategory.comp_apply (e.hom.H i),
      ← restH_naturality, ConcreteCategory.comp_apply]
  let q := ((HFunctor ℤ H i).mapIso ((resFunctor φ).mapIso e)).toLinearEquiv
  exact (map_eq_zero_iff _ q.injective).trans
    (map_eq_zero_iff _ ((M.res φ).HAb i).toLinearEquiv.injective).symm

private lemma ab_inj (f : M ⟶ N) (i : ℤ) (h : Injective (f.H i)) :
    Injective (f.ab.H i) := by
  intro x y e
  apply (M.HAb i).toLinearEquiv.injective
  apply h
  exact (ConcreteCategory.congr_hom (HAb_naturality f i) x).symm.trans
    ((congrArg (N.HAb i).hom e).trans (ConcreteCategory.congr_hom (HAb_naturality f i) y))

variable {T : CRep R G} (P : Pair M N T)
  (c : CyclicOf n T) (nd : P.map.Nondegenerate)
include c nd

omit [NeZero n] [IsTopologicalGroup G] in
private lemma killed (a : M.Z1) : KilledBy n (P.extension a).ab :=
  fun z => Prod.ext (c.killed z.1) (c.killed_right nd z.2)

variable [Finite M] [Finite N]

omit [NeZero n] [IsTopologicalGroup G] in
private lemma split (a : M.Z1) (r : (P.extension a).ab ⟶ T.ab)
    (hr : (P.ι a).ab ≫ r = 𝟙 _) : H1.mk a = 0 := by
  let f : N →+ T := r.hom.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
  obtain ⟨x, hx⟩ := c.exists_left nd f
  change ∀ y, P.map x y = r (0, y) at hx
  refine (H1.mk_eq_zero_iff _).mpr ⟨x, ?_⟩
  ext g
  rw [coboundary_apply, sub_eq_iff_eq_add, ← sub_eq_zero]
  apply nd.1
  intro z
  obtain ⟨z, rfl⟩ : ∃ y, N.ρ g y = z := ⟨N.ρ g⁻¹ z, by simp⟩
  have e := r.comm g (0, z)
  change r (T.ρ g 0 + _, _) = T.ρ g _ at e
  rw [map_zero, zero_add] at e
  rw [map_sub, LinearMap.sub_apply, P.comm, hx, ← e, map_add, LinearMap.add_apply, hx]
  rw [sub_eq_zero]
  have hh t : r (t, 0) = t := congrArg (·.hom t) hr
  conv => rhs; rw [← hh (P.map (a g) (N.ρ g z))]
  rw [← map_add]
  congr 1
  simp

variable [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology T]

omit [NeZero n] in
private lemma ch [DiscreteTopology Y] (e : T.ab ≅ Y) (i : ℤ) :
    Nat.card ((N.ab.cartier Y).H i) = Nat.card (M.H i) := by
  let f : M.ab ⟶ N.ab.cartier T.ab := by
    refine Hom.ofAdd
      ((N.ab.cartierEquiv T.ab).symm.toAddMonoidHom.comp {
        toFun := fun x => (P.map x).toAddMonoidHom
        map_zero' := by rw [map_zero]; rfl
        map_add' := by intros; rw [map_add]; rfl
      })
      ?_ continuous_of_discreteTopology
    intro g x
    ext y
    change P.map (M.ρ g x) y = T.ρ g (P.map x (N.ρ g⁻¹ y))
    rw [← P.comm]
    simp
  have hf : IsIso f := by
    apply Hom.isIso_of_bijective_discrete
    exact ⟨(injective_iff_map_eq_zero f.hom).mpr (fun x hx => nd.1 x fun y => DFunLike.congr_fun hx y),
      fun z => (c.exists_left nd ((N.ab.cartierEquiv T.ab) z)).imp fun _ eq => cartier_ext eq⟩
  exact Nat.card_congr (bridge (asIso f ≪≫ N.ab.cartierPushIso e) i).symm.toEquiv

end

private lemma good {A : Type} [AddCommGroup A] {t : QModZ.Dual A}
    (h : TopDuality.Good n t) : CyclicOf n A := by
  have c : CyclicOf n (QModZ.torsion n) := ⟨NeZero.ne _, inferInstance, QModZ.card_torsion n⟩
  let f : A →+ QModZ.torsion n := t.codRestrict _ fun _ => (h.range _).mp ⟨_, rfl⟩
  apply c.of_equiv (AddEquiv.ofBijective f ?_).symm
  refine ⟨fun _ _ e => h.inj (Subtype.ext_iff.mp e), ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨a, rfl⟩ := (h.range _).mpr hz
  exact ⟨_, rfl⟩

private def mu {F : Type} [Field F] [CharZero F] {T : CRep R (GalAbs F)}
    [DiscreteTopology T] (h : T.IsCycl n) :
    T.ab ≅ muRep F n := by
  have c : CyclicOf n (muRep F n) := ⟨NeZero.ne _, inferInstance, muRep.card _ _⟩
  let e := h.cyclic.equiv.trans c.equiv.symm
  let f : T.ab ⟶ muRep F n := Hom.ofAdd e.toAddMonoidHom
    (fun g x => by
      change e (T.ρ g x) = _
      rw [h.rho, map_nsmul, muRep.rho_eq_cycMod]; rfl)
    continuous_of_discreteTopology
  have : IsIso f := f.isIso_of_bijective_discrete e.bijective
  exact asIso f

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  {M N T : CRep R (GalAbs F)} [DiscreteTopology T]

lemma cyclic_H_two (h : T.IsCycl n) : CyclicOf n (T.H 2) :=
  (good ⟨muInv_injective F n, muInv_range F n⟩).of_equiv (bridge (mu h) 2).symm

variable [DiscreteTopology M] [DiscreteTopology N] [Finite M] [Finite N]
  (P : Pair M N T)

lemma card_two (h : T.IsCycl n) (nd : P.map.Nondegenerate) :
    Nat.card (N.H 2) = Nat.card (M.H 0) :=
  (Nat.card_congr (bridge (Iso.refl N.ab) 2).toEquiv).trans
    ((N.ab.card_H_local_two (h.cyclic.killed_right nd)).trans
      (ch P h.cyclic nd (mu h) 0))

omit [DiscreteTopology M] in
private lemma left (h : T.IsCycl n) (nd : P.map.Nondegenerate) :
    P.cup.SeparatingLeft := by
  intro x hx
  obtain ⟨a, rfl⟩ := H1.mk_surjective x
  have inj : Injective ((P.ι a).H 2) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, rfl⟩ := (((P.strict a).exact₁ 1).ex z).mp hz
    simpa [P.cup_eq_δ] using hx (N.h1Equiv b)
  have := h.cyclic.finite
  obtain ⟨g, hg⟩ := TopDuality.extend_local T.ab h.cyclic.killed
    (killed P h.cyclic nd a) (P.ι a).ab (ab_inj _ _ inj) (mu h).hom
  exact split P h.cyclic nd a (g ≫ (mu h).inv)
    (by rw [← Category.assoc, hg, Iso.hom_inv_id])

lemma nondegenerate_cup (h : T.IsCycl n) (nd : P.map.Nondegenerate) :
    P.cup.Nondegenerate :=
  ⟨left P h nd, fun b hb => left P.flip h ⟨nd.2, nd.1⟩ b fun a => by
    rw [P.cup_flip, hb, neg_zero]⟩

end Local

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

lemma one_place {T : CRep R (GalAbs K)} [DiscreteTopology T] (h : T.IsCycl n)
    (r : Ref K) (v : Place K) (x : T.H 2)
    (h0 : ∀ w, w ≠ v → T.restH (r.loc w) 2 x = 0) :
    T.restH (r.loc v) 2 x = 0 := by
  let y := bridge (mu h) 2 x
  have he (w : Place K) :
      muInv _ n (muRep.res₂ n (r w) y) = 0 ↔ T.restH (r.loc w) 2 x = 0 :=
    (map_eq_zero_iff _ (muInv_injective_place n w)).trans
      ((map_eq_zero_iff _ ((HFunctor ℤ _ 2).mapIso
        (asIso (muRep.along n (r w)))).toLinearEquiv.injective).trans
        (bridge_zero (mu h) _ _ x))
  have hh := muRep.sum_muInv_res₂ n r y
  rw [finsum_eq_single _ v (fun w hw => (he w).mpr (h0 w hw))] at hh
  exact (he v).mp hh

lemma arch {v : IPlace K} {T : CRep R (GalAbs v.Completion)}
    [DiscreteTopology T] (h : T.IsCycl n) (x : T.H 2) : (2 : ℕ) • x = 0 := by
  apply (bridge (mu h) 2).injective
  apply muInv_injective_arch n v
  rw [map_nsmul, map_nsmul, map_zero, map_zero]
  have hx := ((muInv_range_arch n v _).mp ⟨bridge (mu h) 2 x, rfl⟩).2
  split at hx
  · exact hx
  · rw [hx, smul_zero]

variable {M N T : CRep R (GalS K S)} [DiscreteTopology T]

private def cycl (h : T.absGal.IsCycl n) (hn : SupportedOn S n) :
    T.ab ≅ muS K n hn where
  hom := ofRes _ (GalRam.proj_surjective K _) (mu h).hom
  inv := ofRes _ (GalRam.proj_surjective K _) (mu h).inv
  hom_inv_id := hom_ext fun x => congrArg (·.hom x) (mu h).hom_inv_id
  inv_hom_id := hom_ext fun x => congrArg (·.hom x) (mu h).inv_hom_id

private def bridgeC {Y : CRep ℤ (GalS K S)}
    (e : M.ab ≅ Y) (r : Ref K) (i : ℤ) : M.Hc r i ≃+ Y.Hc r i :=
  ((M.HcAb r i).symm ≪≫ (HcFunctor ℤ S r i).mapIso e).toLinearEquiv.toAddEquiv

lemma cyclic_Hc_three (h : T.absGal.IsCycl n) (hn : SupportedOn S n) (r : Ref K) :
    CyclicOf n (T.Hc r 3) :=
  (good (TopDuality.good_trace r hn)).of_equiv (bridgeC (cycl h hn) r 3).symm

lemma injective_toCompactAt (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (r : Ref K) (v : SPlace K S) : Injective (T.toCompactAt r v 2) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x, hx⟩ := ((T.loc_exact₃ r 2).ex (T.localIncl r v 2 z)).mp hz
  let := Fintype.ofFinite (SPlace K S)
  let A := muS K n hn
  let y := bridge (cycl h hn) 2 x
  have he (w : SPlace K S) :
      muInv _ n ((muS.atPlace K n hn r w).H 2 (A.localProj r w 2 (A.locH r 2 y))) = 0 ↔
        (T.localIncl r v 2 ≫ T.localProj r w 2) z = 0 := by
    rw [map_eq_zero_iff _ (muInv_injective_place n w.val),
        ← ConcreteCategory.comp_apply (A.locH r 2), locH_proj,
        ConcreteCategory.comp_apply, ← hx, ← ConcreteCategory.comp_apply (T.locH r 2), locH_proj]
    exact (map_eq_zero_iff _ ((HFunctor ℤ _ 2).mapIso
      (asIso (muS.atPlace K n hn r w))).toLinearEquiv.injective).trans
      (bridge_zero (cycl h hn) _ _ x)
  have hh := (muS.range_locH hn r (A.locH r 2 y)).mp ⟨y, rfl⟩
  rw [Fintype.sum_eq_single v] at hh
  · rw [he v, localIncl_proj] at hh
    exact hh
  · intro w hw
    rw [he w, localIncl_proj_ne _ _ hw.symm]
    rfl

lemma bijective_toCompactAt (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (r : Ref K) (v : FPlace K) (hv : v.p ∈ S) :
    Bijective (T.toCompactAt r (SPlace.finite v hv) 2) := by
  have c := cyclic_Hc_three h hn r
  have l := cyclic_H_two (F := v.Completion) (h.loc r (.finite v))
  have : Finite (T.Hc r (2+1)) := c.finite
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨injective_toCompactAt h hn r _, l.card.trans c.card.symm⟩

private lemma abc_inj (r : Ref K) (f : M ⟶ N) (i : ℤ) (h : Injective (f.Hc r i)) :
    Injective (f.ab.Hc r i) := by
  intro x y e
  apply (M.HcAb r i).toLinearEquiv.injective
  apply h
  exact (ConcreteCategory.congr_hom (HcAb_naturality r f i) x).symm.trans
    ((congrArg (N.HcAb r i).hom e).trans (ConcreteCategory.congr_hom (HcAb_naturality r f i) y))

variable [DiscreteTopology M] [DiscreteTopology N] [Finite M] [Finite N]
  (P : Pair M N T)

lemma card_three (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (nd : P.map.Nondegenerate) (r : Ref K) :
    Nat.card (N.Hc r 3) = Nat.card (M.H 0) :=
  (Nat.card_congr (bridgeC (Iso.refl N.ab) r 3).toEquiv).trans
    ((N.ab.card_Hc_three r hn (h.cyclic.killed_right nd)).trans
      (ch P h.cyclic nd (cycl h hn) 0))

lemma nondegenerate_cupC (h : T.absGal.IsCycl n) (hn : SupportedOn S n)
    (nd : P.map.Nondegenerate) (r : Ref K) :
    (P.cupC r).Nondegenerate := by
  have c : CyclicOf n T := h.cyclic
  have k := c.killed_right nd
  have := N.finite_Hc r (k.admissible hn) 2
  let e := cycl h hn
  have cnt : Nat.card (N.Hc r 2) = Nat.card (M.H 1) :=
    (Nat.card_congr (bridgeC (Iso.refl N.ab) r 2).toEquiv).trans
      ((N.ab.card_Hc_two r hn k).trans (ch P c nd e 1))
  refine (cyclic_Hc_three h hn r).nondegenerate ?_
    (cnt.trans (Nat.card_congr M.h1Equiv.toEquiv)).symm
  intro x hx
  obtain ⟨a, rfl⟩ := H1.mk_surjective x
  have inj : Injective ((P.ι a).Hc r 3) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, rfl⟩ := (((P.strict a).exactc₁ r 2).ex z).mp hz
    exact (P.cupC_mk r a b).symm.trans (hx b)
  have := c.finite
  obtain ⟨g, hg⟩ := TopDuality.extend
    (TopDuality.bijective_global r hn T.ab c.killed).1
    (TopDuality.bijective_global r hn _ (killed P c nd a)).2
    (P.ι a).ab (abc_inj r _ _ inj) e.hom
  exact split P c nd a (g ≫ e.inv) (by rw [← Category.assoc, hg, Iso.hom_inv_id])

end FiniteImpl

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
