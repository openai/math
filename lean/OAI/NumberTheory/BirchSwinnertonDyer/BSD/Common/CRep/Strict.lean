module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import Mathlib.Algebra.Exact.Basic

/-!
# Exact sequences of continuous representations, basic constructions

We call the SES *strict* here when the left map is an embedding and the
right map admits a continuous (set-theoretic) section; these ensure short
exactness on continuous cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory Function Topology

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {W X Y Z : CRep R G}

structure StrictSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  injective : Injective f
  exact : Function.Exact f g
  inducing : IsInducing f
  split : ∃ s : C(Z,Y), ∀ z, g (s z) = z

namespace StrictSES
variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma surjective (h : StrictSES f g) : Surjective g :=
  h.split.elim fun _ e z => ⟨_,e z⟩

lemma embedding (h : StrictSES f g) : IsEmbedding f :=
  ⟨h.inducing,h.injective⟩

lemma zero (h : StrictSES f g) : f ≫ g = 0 :=
  hom_ext fun _ => (h.exact _).mpr ⟨_,rfl⟩

lemma of_discrete_right [DiscreteTopology Z] (hf : IsEmbedding f)
    (hex : Function.Exact f g) (hg : Surjective g) : StrictSES f g :=
  ⟨hf.injective, hex, hf.isInducing,
    ⟨⟨_, continuous_of_discreteTopology⟩, hg.hasRightInverse.choose_spec⟩⟩

lemma of_discrete [DiscreteTopology Y] [DiscreteTopology Z]
    (hf : Injective f) (hex : Function.Exact f g) (hg : Surjective g) : StrictSES f g :=
  of_discrete_right ((IsOpenEmbedding.of_continuous_injective_isOpenMap
    f.cont hf (fun _ _ => isOpen_discrete _)).isEmbedding) hex hg

lemma of_compact_discrete [CompactSpace X] [T2Space Y] [DiscreteTopology Z]
    (hf : Injective f) (hex : Function.Exact f g) (hg : Surjective g) : StrictSES f g :=
  of_discrete_right (f.cont.isClosedEmbedding hf).isEmbedding hex hg

lemma res {H : Type} [Group H] [TopologicalSpace H] (h : StrictSES f g) (φ : H →ₜ* G) :
    StrictSES (f.res φ) (g.res φ) :=
  ⟨h.injective,h.exact,h.inducing,h.split⟩

lemma ab (h : StrictSES f g) : StrictSES f.ab g.ab :=
  ⟨h.injective,h.exact,h.inducing,h.split⟩

end StrictSES

section Iso

def linearEquiv (e : X ≅ Y) : X ≃ₗ[R] Y where
  __ := e.hom.hom
  invFun := e.inv
  left_inv x := congrArg (fun f : X ⟶ X => f x) e.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y => f y) e.inv_hom_id

lemma Hom.bijective (f : X ⟶ Y) [IsIso f] : Bijective f :=
  (linearEquiv (asIso f)).bijective

lemma Hom.isIso (f : X ⟶ Y) (hf : IsEmbedding f) (hs : Surjective f) : IsIso f := by
  let e := LinearEquiv.ofBijective f.hom ⟨hf.injective, hs⟩
  have comm (g : G) (y) : e.symm (Y.ρ g y) = X.ρ g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply, show e (X.ρ g (e.symm y)) = Y.ρ g (e _) from f.comm ..,
      e.apply_symm_apply]
  have cont : Continuous e.symm :=
    hf.isInducing.continuous_iff.mpr (continuous_id.congr (fun y => (e.apply_symm_apply y).symm))
  exact ⟨⟨⟨e.symm.toLinearMap, comm, cont⟩,
    hom_ext e.symm_apply_apply, hom_ext e.apply_symm_apply⟩⟩

lemma Hom.isIso_of_bijective_discrete [DiscreteTopology Y] (f : X ⟶ Y) (hf : Bijective f) :
    IsIso f :=
  f.isIso ((IsOpenEmbedding.of_continuous_injective_isOpenMap f.cont hf.1
    (fun _ _ => isOpen_discrete _)).isEmbedding) hf.2

lemma Hom.isIso_of_bijective_compact [CompactSpace X] [T2Space Y] (f : X ⟶ Y) (hf : Bijective f) :
    IsIso f :=
  f.isIso (f.cont.isClosedEmbedding hf.1).isEmbedding hf.2

end Iso

section Sub

abbrev Stable (X : CRep R G) (S : Submodule R X) := ∀ g, S ≤ S.comap (X.ρ g)

abbrev subrep (X : CRep R G) (S : Submodule R X) (h : X.Stable S) : CRep R G :=
  letI : ContinuousConstSMul R S := ⟨fun r => continuous_induced_rng.mpr
    (continuous_subtype_val.const_smul r)⟩
  of (X.ρ.subrepresentation S h) (continuous_induced_rng.mpr
    (continuous_ρ continuous_fst (continuous_subtype_val.comp continuous_snd)))

abbrev quotient (X : CRep R G) (S : Submodule R X) (h : X.Stable S) : CRep R G :=
  letI : ContinuousConstSMul R (X ⧸ S) := ⟨fun r =>
    S.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff.mpr
      (S.isOpenQuotientMap_mkQ.continuous.comp (continuous_id'.const_smul r))⟩
  of (X.ρ.quotient S h) (by
    have hq : IsOpenQuotientMap (Prod.map (id : G → G) S.mkQ) :=
      .prodMap .id S.isOpenQuotientMap_mkQ
    exact hq.isQuotientMap.continuous_iff.mpr (S.isOpenQuotientMap_mkQ.continuous.comp X.cont))

variable (S : Submodule R X) (h : X.Stable S)

def subtype : X.subrep S h ⟶ X :=
  ⟨S.subtype, fun _ _ => rfl, continuous_subtype_val⟩

def mkQ : X ⟶ X.quotient S h :=
  ⟨S.mkQ, fun _ _ => rfl, S.isOpenQuotientMap_mkQ.continuous⟩

lemma isEmbedding_subtype : IsEmbedding (subtype S h) :=
  .subtypeVal

lemma surjective_mkQ : Surjective (mkQ S h) := S.mkQ_surjective

lemma exact_subtype_mkQ : Function.Exact (subtype S h) (mkQ S h) :=
  fun x => (Submodule.Quotient.mk_eq_zero S).trans (by
    constructor
    · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩; exact y.2)

lemma strictSES_quotient [DiscreteTopology (X.quotient S h)] :
    StrictSES (subtype S h) (mkQ S h) :=
  .of_discrete_right (isEmbedding_subtype S h) (exact_subtype_mkQ S h) (surjective_mkQ S h)

lemma finite_quotient [Finite X] : Finite (X.quotient S h) :=
  Finite.of_surjective _ (surjective_mkQ S h)

lemma discrete_quotient [DiscreteTopology X] : DiscreteTopology (X.quotient S h) :=
  discreteTopology_iff_forall_isOpen.mpr fun _ =>
    S.isOpenQuotientMap_mkQ.isQuotientMap.isOpen_preimage.mp (isOpen_discrete _)

def liftSub (f : W ⟶ X) (hf : ∀ x, f x ∈ S) : W ⟶ X.subrep S h where
  hom := f.hom.codRestrict S hf
  comm g x := Subtype.ext (f.comm g x)
  cont := continuous_induced_rng.mpr f.cont

def liftQ (f : X ⟶ Y) (hf : S ≤ LinearMap.ker f.hom) :
    X.quotient S h ⟶ Y where
  hom := S.liftQ f.hom hf
  comm g y := by
    obtain ⟨x,rfl⟩ := surjective_mkQ S h y
    exact f.comm g x
  cont := S.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff.mpr f.cont

end Sub

namespace Hom
variable (f : X ⟶ Y)

lemma stable_ker : X.Stable (LinearMap.ker f.hom) := by
  intro g x hx
  change f (X.ρ g x) = 0
  rw [f.comm, show f x = 0 from hx, map_zero]

lemma stable_range : Y.Stable (LinearMap.range f.hom) := by
  intro g y hy
  obtain ⟨x,rfl⟩ := hy
  exact ⟨_,f.comm g x⟩

abbrev ker := X.subrep _ f.stable_ker

abbrev coker := Y.quotient _ f.stable_range

abbrev kerι : f.ker ⟶ X := subtype _ _
abbrev cokerπ : Y ⟶ f.coker := mkQ _ _

lemma exact_kerι : Function.Exact f.kerι f := by
  intro x
  constructor
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨y,rfl⟩; exact y.2

lemma exact_cokerπ : Function.Exact f f.cokerπ :=
  fun _ => Submodule.Quotient.mk_eq_zero _

lemma finite_coker [Finite Y] : Finite f.coker := finite_quotient ..

lemma discrete_coker [DiscreteTopology Y] : DiscreteTopology f.coker := discrete_quotient ..

lemma strictSES_ker [DiscreteTopology Y] (hf : Surjective f) : StrictSES f.kerι f :=
  .of_discrete_right (isEmbedding_subtype ..) f.exact_kerι hf

lemma strictSES_coker [DiscreteTopology Y] (hf : Injective f) : StrictSES f f.cokerπ :=
  letI := f.discrete_coker
  .of_discrete hf f.exact_cokerπ (surjective_mkQ _ _)

end Hom

section Prod

abbrev prod (X Y : CRep R G) : CRep R G :=
  of (X.ρ.prod Y.ρ) ((continuous_ρ continuous_fst (continuous_fst.comp continuous_snd)).prodMk
    (continuous_ρ continuous_fst (continuous_snd.comp continuous_snd)))

abbrev fst (X Y : CRep R G) : X.prod Y ⟶ X :=
  ⟨LinearMap.fst .., fun _ _ => rfl, continuous_fst⟩

abbrev snd (X Y : CRep R G) : X.prod Y ⟶ Y :=
  ⟨LinearMap.snd .., fun _ _ => rfl, continuous_snd⟩

abbrev Hom.prod (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ X.prod Y :=
  ⟨f.hom.prod g.hom, fun σ w => Prod.ext (f.comm σ w) (g.comm σ w), f.cont.prodMk g.cont⟩

end Prod

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
