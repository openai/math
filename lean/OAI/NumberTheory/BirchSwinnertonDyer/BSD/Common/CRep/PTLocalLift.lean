module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTSecond
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Detecting outside local boundaries

Strictly exact extensions with Tate kernel split locally at v whenever their
compact connecting map kills v-boundaries (within coefficients killed by n).
Indeed their local connecting map then vanishes, giving a retraction by top
local duality over a p-adic field or by an explicit norm argument at infinity.
Consequently compact H² outside the image of v is detected by extensions split at v.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function

section Retraction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y X M : CRep ℤ G} {f : Y ⟶ X} {g : X ⟶ M} {n : ℕ}

omit [IsTopologicalGroup G] in
private lemma section_of_retract (e : StrictSES f g)
    (hr : ∃ r, f ≫ r = 𝟙 _) : ∃ s, s ≫ g = 𝟙 _ := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨s,hs⟩ := e.exists_post (𝟙 X - r ≫ f) (by
    rw [Preadditive.comp_sub, ← Category.assoc, hr]
    simp)
  have h : g ≫ s ≫ g = g := by
    rw [← Category.assoc,hs,Preadditive.sub_comp,Category.assoc,e.zero]
    simp
  refine ⟨s, hom_ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  exact congrArg (·.hom x) h

private lemma surjective_Z1 (e : StrictSES f g) (h : e.δ 1 = 0) :
    Surjective g.Z1 := by
  intro z
  obtain ⟨x,hx⟩ := ((e.exact₃ 1).ex (M.cls1 z)).mp (by rw [h]; rfl)
  have he := h1Equiv_natural g x
  rw [hx, h1Equiv_cls1] at he
  obtain ⟨z',hz⟩ := H1.mk_surjective (X.h1Equiv x)
  rw [← hz,Hom.H1_mk,H1.mk_eq_mk_iff] at he
  obtain ⟨y,hy⟩ := he
  obtain ⟨y,rfl⟩ := e.surjective y
  exact ⟨X.coboundary y + z', by rw [map_add,Hom.Z1_coboundary,hy,sub_add_cancel]⟩

open Sign

private lemma retract_sign [DiscreteTopology G] [DiscreteTopology X]
    (cy : CyclicOf n Y) (e : StrictSES f g) (k : KilledBy n X) (he : e.δ 1 = 0)
    (hs : ∀ s : G, s ≠ 1 → Generates s ∧ ∀ y, Y.ρ s y = -y) :
    ∃ r, f ≫ r = 𝟙 _ := by
  rcases subsingleton_or_nontrivial G with t | nt
  · obtain ⟨r,hr⟩ := cy.extend k f.hom.toAddMonoidHom e.injective (AddMonoidHom.id _)
    exact ⟨Hom.ofAdd r (by intro s; rw [Subsingleton.elim s 1]; simp)
      continuous_of_discreteTopology, hom_ext fun y => DFunLike.congr_fun hr y⟩
  obtain ⟨s,ne⟩ := exists_ne (1 : G)
  obtain ⟨gs,hy⟩ := hs s ne
  refine retract_of_disjoint_norm X gs cy hy k f (fun y x h => ?_)
  obtain ⟨z,hz⟩ := exists_eval M gs (g x) (by
    rw [norm_apply, ← g.comm, ← map_add, ← norm_apply,h]
    exact (e.exact _).mpr ⟨_,rfl⟩)
  obtain ⟨z,rfl⟩ := surjective_Z1 e he z
  rw [Hom.Z1_apply] at hz
  obtain ⟨y',e'⟩ := (e.exact (x - z s)).mp (by rw [map_sub,hz,sub_self])
  have h' : norm X s (f y') = 0 := by
    rw [norm_apply,← f.comm,hy,map_neg,neg_add_cancel]
  rw [e',map_sub,h,norm_eval X gs,sub_zero] at h'
  exact e.injective (h'.trans (map_zero _).symm)

end Retraction

public section
variable {K : Type} [Field K] [NumberField K] [Places K]
    {n : ℕ}

private lemma retract_place [NeZero n] (v : Place K)
    (Y X M : CRep ℤ (GalAbs v.Completion)) [Finite Y] [DiscreteTopology Y]
    [Finite X] [DiscreteTopology X] (u : Y ≅ muRep v.Completion n)
    (f : Y ⟶ X) (g : X ⟶ M) (e : StrictSES f g) (k : KilledBy n X) (he : e.δ 1 = 0) :
    ∃ r, f ≫ r = 𝟙 _ := by
  cases v with
  | finite v =>
    have hi : Injective (f.H 2) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y,rfl⟩ := ((e.exact₁ 1).ex x).mp hx
      rw [he]
      rfl
    obtain ⟨r,hr⟩ := TopDuality.extend_local (F := v.Completion) Y
      (k.of_injective f.hom e.injective) k f hi u.hom
    exact ⟨r ≫ u.inv, by rw [← Category.assoc,hr,u.hom_inv_id]⟩
  | infinite v =>
    have : DiscreteTopology (GalAbs (Place.infinite v).Completion) := discrete_arch v
    have cy : CyclicOf n Y :=
      (show CyclicOf n (muRep (Place.infinite v).Completion n)
        from ⟨NeZero.ne n,inferInstance,muRep.card ..⟩).of_equiv
          (linearEquiv u.symm).toAddEquiv
    refine retract_sign cy e k he (fun s hs => ⟨generates_arch v hs,fun y => ?_⟩)
    apply (Hom.bijective u.hom).1
    rw [u.hom.comm,map_neg]
    exact sign_arch v hs _

variable {S : Finset Nat.Primes}

private lemma splits {X M : CRep ℤ (GalS K S)} [Finite X] [DiscreteTopology X]
    {hn : SupportedOn S n} {f : muS K n hn ⟶ X} {g : X ⟶ M}
    (e : StrictSES f g) (k : KilledBy n X) (r : Ref K) (v : SPlace K S)
    (h : ∀ y, e.δc r 2 (M.toCompactAt r v 1 y) = 0) :
    ∃ s, s ≫ g.loc r v = 𝟙 _ := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have c : (muS K n hn).absGal.IsCycl n :=
    ⟨⟨NeZero.ne _, inferInstance, muRep.card ..⟩, muRep.rho_eq_cycMod⟩
  apply section_of_retract (e.loc r v)
  refine retract_place v.val _ _ _ (asIso (muS.atPlace K n hn r v)) _ _ (e.loc r v) k ?_
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  apply c.injective_toCompactAt hn r v
  refine Eq.trans ?_ (map_zero ((muS K n hn).toCompactAt r v 2).hom).symm
  exact neg_eq_zero.mp ((e.δc_toCompactAt r v 1 y).symm.trans (h y))

open SecondDuality CocycleExt in
lemma detected_outside_impl (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (r : Ref K) {n : ℕ} (hn : SupportedOn S n) (k : KilledBy n M)
    (v : SPlace K S) (x : M.Hc r 2) (hx : x ∉ Set.range (M.toCompactAt r v 1)) :
    ∃ (X : CRep ℤ (GalS K S)), Finite X ∧ DiscreteTopology X ∧ KilledBy n X ∧
      ∃ (f : muS K n hn ⟶ X) (g : X ⟶ M) (e : StrictSES f g),
        e.δc r 2 x ≠ 0 ∧ ∃ s, s ≫ g.loc r v = 𝟙 _ := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let i : (M.loc r v).H 1 ⟶ M.Hc r 2 := M.toCompactAt r v 1
  have hx := mt (QModZ.mem_range_iff i.hom.toAddMonoidHom x).mpr hx
  obtain ⟨χ,h'⟩ := not_forall.mp hx
  obtain ⟨hχ,hχx⟩ := Classical.not_imp.mp h'
  obtain ⟨c,rfl⟩ := (bijective_test M r hn k).2 χ
  obtain ⟨z,rfl⟩ := cls1_surj M hn c
  rw [test_cls1] at hχx
  have kz := killedBy z k (muRep.killedBy K n)
  refine ⟨ext z,inferInstance,inferInstance,kz,_,_,strict z,
    mt (fun h => (congrArg _ h).trans (map_zero _)) hχx,
    splits (strict z) kz r v (fun y => ?_)⟩
  apply (TopDuality.good_trace r hn).inj
  exact (test_cls1 M r hn z _).symm.trans
    ((DFunLike.congr_fun hχ y).trans (map_zero (TopDuality.trace r hn)).symm)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
