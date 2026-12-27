module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SpreadModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Properties of special fibers; cofinite good reduction
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open AlgebraicGeometry CategoryTheory Module NumberField Filter

variable {K : Type} [Field K] {F : Type} [NontriviallyNormedField F] [LocalFld F]

lemma dim_neutral (G : GS K) [G.IsSmooth] [G.FiniteType] : G.neutral.dim = G.dim := by
  rw [← GS.finrank_lie, ← GS.finrank_lie]
  exact (LinearEquiv.ofBijective _ G.neutralι_lie).finrank_eq

lemma dim_special (A : AV F) : A.special.dim = A.toGS.dim := by
  rw [← GS.finrank_lie, ← GS.finrank_lie, AV.special, GS.finrank_lie_bc]
  exact A.localNeron.isBaseChange_lie.finrank_eq.symm

variable {R S : Type} [CommRing R] [CommRing S]

private lemma proper_bc (X : GS R) [h : IsProper X.scheme.hom] (f : R →+* S) :
    IsProper (X.bc f).scheme.hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (X.space.isPullback_bc f) h

lemma good_of_neron (A : AV F) (M : GroupModel (LocalInt F) A.toGS) (h : M.IsNeron)
    [M.scheme.GeomConnected] [hp : IsProper M.scheme.scheme.hom] : A.Good := by
  let e := A.localNeron_spec.mapIso h (.refl _)
  let m := GS.modelOfIso e M.scheme.model
  have : IsProper A.localNeron.scheme.scheme.hom :=
    (Sch.prop_model_iff @IsProper m A.localNeron.scheme.model).mp hp
  have : A.localNeron.scheme.GeomConnected :=
    ⟨m,inferInstanceAs (GeometricallyConnected M.scheme.scheme.hom)⟩
  have : A.special.GeomConnected := by unfold AV.special; infer_instance
  have : IsProper A.special.scheme.hom := proper_bc _ _
  exact ⟨A.special.isAV_of_proper,inferInstance⟩

lemma good_of_proper (A : AV F) (M : GroupModel (LocalInt F) A.toGS)
    [M.scheme.IsSmooth] [M.scheme.GeomConnected] [IsProper M.scheme.scheme.hom] [IsIso M.generic] :
    A.Good := good_of_neron A M M.isNeron_of_proper

lemma span_lie_bc (X : GS R) [X.IsSmooth] (f : R →+* S) {t : Set X.Lie}
    (ht : Submodule.span R t = ⊤) :
    Submodule.span S (X.lieBaseChange f '' t) = ⊤ := by
  let U := Submodule.span S (X.lieBaseChange f '' t)
  apply top_unique
  intro x hx; clear hx
  induction x using X.lie_bc_induction with
  | add _ _ hx hy => exact U.add_mem hx hy
  | smul _ _ hx => exact U.smul_mem _ hx
  | bc y =>
    have : y ∈ Submodule.span R t := ht.symm ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem _ h => exact Submodule.subset_span ⟨_,h,rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul _ _ _ hx => rw [LinearMap.map_smulₛₗ]; exact U.smul_mem _ hx

section Model

variable [Algebra R K] (A : AV K) (M : GroupModel R A.toGS)
    [M.scheme.IsSmooth] [IsIso M.generic] {t : Set M.scheme.Lie}

private lemma span_lie (ht : Submodule.span R t = ⊤) :
    Submodule.span K (M.lie '' t) = ⊤ := by
  let e := GS.lieEquiv (asIso M.generic)
  change Submodule.span K ((e.toLinearMap ∘ M.scheme.lieBaseChange (algebraMap R K)) '' t) = _
  rw [Set.image_comp, ← Submodule.map_span, span_lie_bc _ _ ht, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

variable [M.scheme.GeomConnected] [IsProper M.scheme.scheme.hom]

private lemma span_local (ht : Submodule.span R t = ⊤)
    (f : R →+* LocalInt F) (g : K →+* F)
    (h : (algebraMap (LocalInt F) F).comp f = g.comp (algebraMap R K)) :
    (A.bc g).Good ∧ (A.bc g).localLie =
      Submodule.span (LocalInt F) (A.toGS.lieBaseChange g '' (M.lie '' t)) := by
  let N : GroupModel (LocalInt F) (A.bc g).toGS := M.bc f g h
  have : N.scheme.IsSmooth := inferInstanceAs (M.scheme.bc f).IsSmooth
  have : N.scheme.GeomConnected := inferInstanceAs (M.scheme.bc f).GeomConnected
  have : IsProper N.scheme.scheme.hom := proper_bc M.scheme f
  have : IsIso N.generic := M.bc_generic_isIso f g h
  have hN := N.isNeron_of_proper
  refine ⟨good_of_neron (A.bc g) N hN, ((A.bc g).localNeron_spec.lie_range_eq hN).trans ?_⟩
  have e : N.lie ∘ M.scheme.lieBaseChange f = A.toGS.lieBaseChange g ∘ M.lie :=
    funext (M.lie_bc f g h)
  erw [← Set.image_comp, ← e, Set.image_comp, ← Submodule.map_span N.lie,
    span_lie_bc _ _ ht, Submodule.map_top]

variable [NumberField K] [Places K]

include M in
private lemma adelic_of_model (h : ∀ᶠ v : FPlace K in cofinite,
    ∃ f : R →+* LocalInt v.Completion,
      (algebraMap (LocalInt v.Completion) v.Completion).comp f =
        (algebraMap K v.Completion).comp (algebraMap R K)) :
    ∃ s : Set A.toGS.Lie, s.Finite ∧ Submodule.span K s = ⊤ ∧
      ∀ᶠ v : FPlace K in cofinite, A.GoodAt v ∧
        (A.locAV v).localLie =
          Submodule.span (LocalInt v.Completion) (A.toGS.lieExtend v.Completion '' s) := by
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R := R) (M := M.scheme.Lie)
  refine ⟨_,(Finset.finite_toSet t).image M.lie,span_lie A M ht,?_⟩
  filter_upwards [h] with v hv
  obtain ⟨f,hf⟩ := hv
  exact span_local A M ht f _ hf

end Model

variable [NumberField K] [Places K]

open scoped nonZeroDivisors

private lemma eventually_loc (a : 𝓞 K) (ha : a ∈ (𝓞 K)⁰) :
    ∀ᶠ v : FPlace K in cofinite, ∃ f : Localization.Away a →+* LocalInt v.Completion,
      (algebraMap (LocalInt v.Completion) v.Completion).comp f =
        (algebraMap K v.Completion).comp (RingNet.locι K (𝓞 K)⁰ a ha) := by
  have : (a : K) ≠ 0 := fun e => (nonZeroDivisors.ne_zero ha) (Subtype.ext e)
  filter_upwards [FPlace.eventually_norm_eq_one this] with v hv
  have hu : IsUnit (v.intMap a) := LocalInt.isUnit_iff.mpr (by
    change ‖(v.intMap a : v.Completion)‖ = 1
    rwa [v.coe_intMap])
  refine ⟨IsLocalization.Away.lift a hu, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  ext b
  simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingNet.locι_eq]
  exact v.coe_intMap b

/-- Good reduction and lattice generation by a fixed global family,
outside a finite set. -/
theorem adelic (A : AV K) :
    ∃ s : Set A.toGS.Lie, s.Finite ∧ Submodule.span K s = ⊤ ∧
      ∀ᶠ v : FPlace K in cofinite, A.GoodAt v ∧
        (A.locAV v).localLie =
          Submodule.span (LocalInt v.Completion) (A.toGS.lieExtend v.Completion '' s) := by
  obtain ⟨a,ha,H,_,hs,hc,_,hp,⟨e⟩⟩ := GS.exists_model_away (𝓞 K) K A.toGS
  let := (RingNet.locι K (𝓞 K)⁰ a ha).toAlgebra
  let M : GroupModel (Localization.Away a) A.toGS := ⟨H,e.hom⟩
  have : M.scheme.IsSmooth := hs
  have : M.scheme.GeomConnected := hc
  have : IsProper M.scheme.scheme.hom := hp inferInstance
  have : IsIso M.generic := inferInstanceAs (IsIso e.hom)
  exact adelic_of_model A M (eventually_loc a ha)

theorem eventually_goodAt (A : AV K) : ∀ᶠ v in cofinite, A.GoodAt v := by
  obtain ⟨_,_,_,h⟩ := adelic A
  exact h.mono fun _ => And.left

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
