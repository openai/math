module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Flat.Tensor

/-!
# A fiberwise criterion for flatness in the case of a trait

Over a DVR, a morphism of flat schemes is flat if its generic and special fibers are flat.

The algebra (see `flat_of_regular`) is: test flatness of the module by tensoring ideal
inclusions. Injectivity after inverting the uniformizer follows from generic flatness.
For the remaining uniformizer-torsion, we show: tensoring by our module preserves
regularity of the uniformizer, by considering free presentations reduced mod uniformizer
and using special flatness.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.FiniteHeight
open Function Module TensorProduct

universe u
variable {A : Type u} [CommRing A] (B : Type u) [AddCommGroup B] [Module A B] {a : A}

section algebra

variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

open TensorProduct.AlgebraTensorModule in
lemma fiber_rTensor_injective (k : Type u) [CommRing k] [Algebra A k] (hs : Flat k (k ⊗[A] B))
    (f : M →ₗ[A] N) (hf : Injective (f.baseChange k)) :
    Injective ((f.rTensor B).baseChange k) := by
  suffices h : distribBaseChange A k N B ∘ₗ ((f.rTensor B).baseChange k) =
      (f.baseChange k).rTensor (k ⊗[A] B) ∘ₗ distribBaseChange A k M B by
    intro x y e
    apply (distribBaseChange A k M B).injective
    apply Flat.rTensor_preserves_injective_linearMap (M := k ⊗[A] B) _ hf
    exact (DFunLike.congr_fun h x).symm.trans
      ((congrArg (distribBaseChange A k N B) e).trans (DFunLike.congr_fun h y))
  ext
  simp

local notation "A₀" => A ⧸ Ideal.span (singleton a)

lemma spec_zero_iff (x : M) :
    (1 : A₀) ⊗ₜ[A] x = 0 ↔ ∃ y, a • y = x := by
  rw [← (quotTensorEquivQuotSMul M _).injective.eq_iff, map_zero,
    ← map_one (Ideal.Quotient.mk _), quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

lemma spec_ker_injective (g : M →ₗ[A] N) (hn : IsSMulRegular N a) :
    Injective (g.ker.subtype.baseChange A₀) := by
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨x,rfl⟩ := mk_surjective A _ _ Ideal.Quotient.mk_surjective z
  rw [mk_apply, LinearMap.baseChange_tmul, spec_zero_iff, spec_zero_iff]
  rintro ⟨y,hy⟩
  have : y ∈ g.ker := by
    apply hn.right_eq_zero_of_smul
    rw [← g.map_smul, hy]
    exact x.2
  exact ⟨⟨y,this⟩,Subtype.ext hy⟩

lemma regular_exact {P : Type u} [AddCommGroup P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (he : Exact f g) (hg : Surjective g)
    (hn : IsSMulRegular N a) (hf : Injective (f.baseChange A₀)) :
    IsSMulRegular P a := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun x hx => ?_
  obtain ⟨y,rfl⟩ := hg x
  rw [← map_smul] at hx
  obtain ⟨z,hz⟩ := (he _).mp hx
  have hz₀ : (1 : A₀) ⊗ₜ[A] z = 0 := by
    apply hf
    rw [LinearMap.baseChange_tmul, map_zero, spec_zero_iff]
    exact ⟨y,hz.symm⟩
  obtain ⟨z',rfl⟩ := (spec_zero_iff z).mp hz₀
  rw [map_smul] at hz
  exact (he _).mpr ⟨z',hn hz⟩

lemma regular_tensor_aux (hs : Flat A₀ (A₀ ⊗[A] B))
    [Flat A N] (hm : IsSMulRegular M a) (hb : IsSMulRegular B a)
    (g : N →ₗ[A] M) (hg : Surjective g) : IsSMulRegular (M ⊗[A] B) a := by
  exact regular_exact _ _ (rTensor_exact B g.exact_subtype_ker_map hg)
    (LinearMap.rTensor_surjective B hg) (hb.lTensor N)
    (fiber_rTensor_injective B A₀ hs _ (spec_ker_injective g hm))

lemma regular_tensor (hs : Flat A₀ (A₀ ⊗[A] B))
    (hm : IsSMulRegular M a) (hb : IsSMulRegular B a) :
    IsSMulRegular (M ⊗[A] B) a :=
  regular_tensor_aux B hs hm hb _ (Finsupp.linearCombination_surjective A surjective_id)

local notation "Aη" => Localization.Away a

lemma generic_injective (hm : IsSMulRegular M a) :
    Injective (TensorProduct.mk A Aη M 1) := by
  intro x y e
  obtain ⟨⟨_,n,rfl⟩,h⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) e
  exact hm.pow n h

/-- Flatness criterion along a principal divisor. -/
public theorem flat_of_regular (ha : IsSMulRegular A a) (hb : IsSMulRegular B a)
    (hs : Flat A₀ (A₀ ⊗[A] B)) (hg : Flat Aη (Aη ⊗[A] B)) : Flat A B := by
  refine Flat.iff_rTensor_injective'.mpr fun I x y e => ?_
  apply generic_injective (regular_tensor B hs (ha.submodule I a) hb)
  apply fiber_rTensor_injective B Aη hg I.subtype
    (Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)
  simp only [mk_apply, LinearMap.baseChange_tmul, e]

end algebra

end BSD.Common.FiniteHeight

namespace BSD.Common.FiniteHeight
open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y S : Scheme.{u}}

/-- A morphism property on the fiber over `t` (and all its base changes). -/
@[expose] public def Along (P : MorphismProperty Scheme.{u})
    {T : Scheme.{u}} (f : X ⟶ Y) (s : Y ⟶ S) (t : T ⟶ S) : Prop :=
  ∀ ⦃U V : Scheme.{u}⦄ ⦃a : U ⟶ X⦄ ⦃b : V ⟶ Y⦄ ⦃g : U ⟶ V⦄, IsPullback a g f b →
    ∀ k : V ⟶ T, b ≫ s = k ≫ t → P g

variable {T X' Y' : Scheme.{u}} {f : X ⟶ Y} {s : Y ⟶ S} {t : T ⟶ S}
  {f' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}

public theorem along_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {s' : Y' ⟶ T}
    (hf : IsPullback a f' f b) (hs : IsPullback b s' s t)
    (h : P f') : Along P f s t := by
  intro U V c d g hsq k e
  obtain ⟨l,rfl,_⟩ := hs.exists_lift _ _ e
  exact MorphismProperty.of_isPullback (hsq.of_right' hf) h

lemma along_flat_comp (a : X' ⟶ X) [Flat a] (h : Along @Flat f s t) :
    Along @Flat (a ≫ f) s t := by
  intro U V c d g hsq k e
  have : Flat (pullback.snd f d) := h (.of_hasPullback _ _) k e
  let l : U ⟶ pullback f d := pullback.lift (c ≫ a) g (by rw [Category.assoc,hsq.w])
  have he : l ≫ pullback.snd _ _ = g := pullback.lift_snd ..
  have hl : IsPullback c l a (pullback.fst f d) :=
    .of_bot (by rwa [he]) (pullback.lift_fst ..).symm (.of_hasPullback _ _)
  have : Flat l := MorphismProperty.of_isPullback hl inferInstance
  rw [← he]
  infer_instance

lemma along_flat_res [Flat a] [Mono b] (w : f' ≫ b = a ≫ f) (h : Along @Flat f s t) :
    Along @Flat f' (b ≫ s) t := by
  intro U V c d g hsq k e
  have hb : IsPullback (𝟙 X') f' (a ≫ f) b :=
    .of_horiz_isIso_mono ⟨(Category.id_comp _).trans w.symm⟩
  exact along_flat_comp a h (hsq.paste_horiz hb) k (by rwa [Category.assoc])

lemma affine_flat_stalk (x : X) {U : X.Opens} (h : IsAffineOpen U) (hx : x ∈ U) :
    Flat (h.fromSpecStalk hx) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have := h.isLocalization_stalk ⟨x,hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) :=
    Flat.SpecMap_iff.mpr (IsLocalization.flat (X.presheaf.stalk x)
      (h.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl)
  unfold IsAffineOpen.fromSpecStalk
  infer_instance

public lemma flat_stalk (x : X) : Flat (X.fromSpecStalk x) := affine_flat_stalk x _ _

section

open scoped TensorProduct

local notation "spMap" f:max => Spec.map (CommRingCat.ofHom f)

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

lemma spec_regular (s : R →+* A) (hs : Flat (spMap s))
    {r : R} (hr : IsSMulRegular R r) : IsSMulRegular A (s r) :=
  letI := s.toAlgebra
  have : Module.Flat R A := Flat.SpecMap_iff.mp hs
  hr.of_flat

lemma spec_specialize [Algebra A B] (s : Spec (.of A) ⟶ S)
    (h : Along @Flat (spMap (algebraMap A B)) s t)
    (C : Type u) [CommRing C] [Algebra A C]
    (e : ∃ k, spMap (algebraMap A C) ≫ s = k ≫ t) :
    Module.Flat C (C ⊗[A] B) :=
  let ⟨k,he⟩ := e
  RingHom.flat_algebraMap_iff.mp <| Flat.SpecMap_iff.mp (h (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A C B)).flip k he)

/-- A regular element and two fibers detecting it as zero or invertible. -/
public structure Trait (R : Type u) [CommRing R] where
  r : R
  regular : IsSMulRegular R r
  k : Scheme.{u}
  closed : k ⟶ Spec (.of R)
  K : Scheme.{u}
  generic : K ⟶ Spec (.of R)
  zero : ∀ {A : Type u} [CommRing A] (f : R →+* A), f r = 0 →
    ∃ i, spMap f = i ≫ closed
  unit : ∀ {A : Type u} [CommRing A] (f : R →+* A), IsUnit (f r) →
    ∃ i, spMap f = i ≫ generic

lemma trait_affine [Algebra A B] (t : Trait R) (s : R →+* A) (hs : Flat (spMap s))
    (hx : Flat (spMap (algebraMap A B) ≫ spMap s))
    (hc : Along @Flat (spMap (algebraMap A B)) (spMap s) t.closed)
    (hg : Along @Flat (spMap (algebraMap A B)) (spMap s) t.generic) :
    Module.Flat A B := by
  apply flat_of_regular B (spec_regular s hs t.regular)
  · have hb := spec_regular ((algebraMap A B).comp s) (by rwa [CommRingCat.ofHom_comp,Spec.map_comp])
      t.regular
    intro x y hxy
    beta_reduce at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    exact hb hxy
  · apply spec_specialize _ hc
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply t.zero
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  · apply spec_specialize _ hg
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply t.unit
    rw [RingHom.comp_apply]
    exact IsLocalization.Away.algebraMap_isUnit _

lemma trait_spec {A B : CommRingCat.{u}} (t : Trait R) (f : A ⟶ B)
    (s : Spec A ⟶ Spec (.of R)) (hs : Flat s)
    (hx : Flat (Spec.map f ≫ s))
    (hc : Along @Flat (Spec.map f) s t.closed)
    (hg : Along @Flat (Spec.map f) s t.generic) : f.hom.Flat := by
  obtain ⟨p,rfl⟩ : ∃ p, Spec.map p = s := ⟨_,Spec.map_preimage s⟩
  let := f.hom.toAlgebra
  exact trait_affine t p.hom hs hx hc hg

/-- Flatness of a morphism of flat schemes can be detected on the two fibers. -/
public theorem flat_of_fibers (t : Trait R) (f : X ⟶ Y)
    (s : Y ⟶ Spec (.of R)) (hs : Flat s)
    (hx : Flat (f ≫ s))
    (hc : Along @Flat f s t.closed)
    (hg : Along @Flat f s t.generic) : Flat f := by
  refine Flat.of_stalkMap f fun x => ?_
  have := flat_stalk x
  have := flat_stalk (f x)
  have e := Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x)
  exact trait_spec t _ _ (Flat.comp (Y.fromSpecStalk (f x)) s)
    (by rw [← Category.assoc, e, Category.assoc]; infer_instance)
    (along_flat_res e hc) (along_flat_res e hg)

open IsLocalRing IsDiscreteValuationRing

/-- Flatness over a DVR by fibers. -/
public theorem flat_of_dvr [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (f : X ⟶ Y) (s : Y ⟶ Spec (.of R)) (hs : Flat s) (hx : Flat (f ≫ s))
    (hc : Along @Flat f s (spMap (residue R)))
    (hg : Along @Flat f s (spMap (algebraMap R K))) : Flat f := by
  obtain ⟨r,hr⟩ := exists_irreducible R
  refine flat_of_fibers ⟨r, mul_right_injective₀ hr.ne_zero,
    _, spMap (residue R), _, spMap (algebraMap R K), ?_, ?_⟩ f s hs hx hc hg
  · intro A _ g e
    have hg : maximalIdeal R ≤ RingHom.ker g := by
      rwa [hr.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    let i : ResidueField R →+* A := Ideal.Quotient.lift _ g (fun _ h => hg h)
    have hi : i.comp (residue R) = g := RingHom.ext fun _ => rfl
    exact ⟨spMap i, by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi]⟩
  · intro A _ g e
    have hg (y : nonZeroDivisors R) : IsUnit (g y) := by
      obtain ⟨n,u,h⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero y.2) hr
      rw [h, map_mul, map_pow]
      exact (u.isUnit.map g).mul (e.pow n)
    exact ⟨spMap (IsLocalization.lift hg), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.lift_comp]⟩

end
end BSD.Common.FiniteHeight

end OAI.NumberTheory.BirchSwinnertonDyer
