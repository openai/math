module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import OAI.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Stalks of closed subschemes and their components

Pullback and radical commute with taking stalks. On an integral locally
noetherian scheme, a generator of an ideal stalk extends to a generator
on sufficiently small affine neighborhoods. Prime ideals in the stalk
correspond to irreducible closed subsets passing through the point.
-/

public section

universe u

open CategoryTheory

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.AlgebraicGeometry.IdealSheaf

variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

/-- A point given on an affine chart factors through the closed subscheme
iff the defining ideal there maps to zero. -/
theorem ideal_le_ker_iff {R : CommRingCat.{u}} (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    I.ideal U ≤ RingHom.ker φ.hom ↔
      I ≤ (Spec.map φ ≫ U.property.fromSpec).ker := by
  let Q := CommRingCat.of (Γ(X, U) ⧸ I.ideal U)
  let q : Γ(X, U) ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk _)
  let i : Spec Q ⟶ I.subscheme := I.subschemeCover.f U
  have hi : i ≫ I.subschemeι = Spec.map q ≫ U.property.fromSpec :=
    (subschemeCover_map_subschemeι _ _).trans (glueDataObjι_ι _ _)
  constructor
  · intro h
    let ψ : Q ⟶ R := CommRingCat.ofHom (Ideal.Quotient.lift _ φ.hom (fun _ hx => h hx))
    have he : q ≫ ψ = φ := by ext; rfl
    rw [← he, Spec.map_comp, Category.assoc, ← hi, ← Category.assoc]
    exact I.ker_subschemeι.ge.trans (Hom.le_ker_comp _ _)
  · intro h
    rw [← I.ker_subschemeι] at h
    obtain ⟨f, hf⟩ : ∃ f, f ≫ I.subschemeι = Spec.map φ ≫ U.property.fromSpec :=
      ⟨_, IsClosedImmersion.lift_fac _ _ h⟩
    have : IsOpenImmersion i := I.subschemeCover.map_prop U
    have hi' : i.opensRange = I.subschemeι ⁻¹ᵁ U.val :=
      opensRange_subschemeCover_map _ _
    have hf' : Set.range f ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      change f x ∈ i.opensRange
      rw [hi']
      change I.subschemeι (f x) ∈ U.val
      rw [← Hom.comp_apply, hf, Hom.comp_apply]
      exact U.property.range_fromSpec.le ⟨_, rfl⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Q ⟶ R, Spec.map ψ ≫ i = f := by
      obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ hf')
      exact ⟨ψ, by rw [hψ, IsOpenImmersion.lift_fac]⟩
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    have hφ : φ = q ≫ ψ := Spec.map_injective (by
      rw [← cancel_mono U.property.fromSpec, Spec.map_comp, Category.assoc,
        ← hi, ← Category.assoc, hψ, hf])
    rw [hφ, CommRingCat.hom_comp]
    intro x hx
    have hx' : q.hom x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hx', map_zero])

/-- A point given on a stalk factors through the closed subscheme
iff the defining ideal there maps to zero. -/
theorem stalk_le_ker_iff {R : CommRingCat.{u}} (x : X) (φ : X.presheaf.stalk x ⟶ R) :
    stalk I x ≤ RingHom.ker φ.hom ↔
      I ≤ (Spec.map φ ≫ X.fromSpecStalk x).ker := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq I hx, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
    ideal_le_ker_iff I, Spec.map_comp, Category.assoc,
    ← U.property.fromSpecStalk_eq_fromSpecStalk hx]
  rfl

/-- Pulling back an ideal extends its stalk along the morphism on stalks. -/
theorem stalk_comap (f : Y ⟶ X) (y : Y) :
    stalk (I.comap f) y = (stalk I (f y)).map (f.stalkMap y).hom := by
  apply eq_of_forall_ge_iff
  intro J
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hj : RingHom.ker φ.hom = J := Ideal.mk_ker
  rw [← hj, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
    stalk_le_ker_iff, stalk_le_ker_iff, Spec.map_comp, Category.assoc,
    SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← le_map_iff_comap_le, ← Hom.ker_comp]

theorem stalk_ker_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f] (y : Y) :
    stalk f.ker (f y) = RingHom.ker (f.stalkMap y).hom := by
  have h₁ : stalk f.ker (f y) ≤ RingHom.ker (f.stalkMap y).hom := by
    rw [stalk_le_ker_iff, SpecMap_stalkMap_fromSpecStalk]
    exact Hom.le_ker_comp _ _
  refine h₁.antisymm ?_
  -- Lift the natural quotient at the stalk to a local point on Y.
  let R := CommRingCat.of (X.presheaf.stalk (f y) ⧸ stalk f.ker (f y))
  let φ : _ ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk (stalk f.ker (f y)))
  have kφ : RingHom.ker φ.hom = stalk f.ker (f y) := Ideal.mk_ker
  obtain ⟨g, hg⟩ : ∃ g, g ≫ f = Spec.map φ ≫ X.fromSpecStalk (f y) :=
    ⟨_, IsClosedImmersion.lift_fac _ _ ((stalk_le_ker_iff _ _ _).mp kφ.ge)⟩
  have : Nontrivial R :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top _) h₁)
  have hs : Function.Surjective φ.hom := Ideal.Quotient.mk_surjective
  have : IsLocalHom φ.hom := .of_surjective _ hs
  have : IsLocalRing R := .of_surjective _ hs
  have hy : g (IsLocalRing.closedPoint R) = y := by
    apply f.isClosedEmbedding.injective
    erw [← Hom.comp_apply, hg, Hom.comp_apply, Spec_closedPoint, fromSpecStalk_closedPoint]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ ≫ Y.fromSpecStalk y = g := by
    exact (congrArg (fun z => ∃ ψ, Spec.map ψ ≫ Y.fromSpecStalk z = g) hy).mp
      ⟨_, Spec_stalkClosedPointTo_fromSpecStalk g⟩
  -- Hence the quotient map factors through the stalk on Y.
  have hφ : φ = f.stalkMap y ≫ ψ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (f y)), Spec.map_comp, Category.assoc,
      SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hψ, hg]
  refine le_trans ?_ kφ.le
  rw [hφ, CommRingCat.hom_comp]
  intro t ht
  simp only [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp ht, map_zero]

/-- Stalk on the closed subscheme. -/
noncomputable def subschemeStalkEquiv (x : I.subscheme) :
    (X.presheaf.stalk (I.subschemeι x) ⧸ stalk I (I.subschemeι x))
      ≃+* I.subscheme.presheaf.stalk x :=
  let e := RingHom.quotientKerEquivOfSurjective (f := (I.subschemeι.stalkMap x).hom)
    (I.subschemeι.stalkMap_surjective x)
  have h := stalk_ker_of_isClosedImmersion I.subschemeι x
  (Ideal.quotEquivOfEq (by simpa only [ker_subschemeι] using h)).trans e

theorem stalk_radical (x : X) : stalk I.radical x = (stalk I x).radical := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, radical_ideal]
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ _ x hx).hom.toAlgebra
  have := U.property.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_radical (U.property.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U)

open Filter

/-- Affine neighborhoods, used to spread finitely many equations simultaneously. -/
abbrev AffineNeighborhood (x : X) := {U : X.affineOpens // x ∈ U.val}

namespace AffineNeighborhood

noncomputable abbrev germ {x : X} (U : AffineNeighborhood x) : Γ(X, U.val) →+* X.presheaf.stalk x :=
  (X.presheaf.germ _ x U.property).hom

theorem neBot (x : X) : (atBot (α := AffineNeighborhood x)).NeBot := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have : Nonempty (AffineNeighborhood x) := ⟨⟨U, hx⟩⟩
  have : IsCodirectedOrder (AffineNeighborhood x) := by
    constructor
    intro V W
    have hx : x ∈ V.val.val ⊓ W.val.val := ⟨V.property, W.property⟩
    obtain ⟨U, hU, hxU, h⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨⟨⟨U, hU⟩, hxU⟩, h.trans inf_le_left, h.trans inf_le_right⟩
  exact atBot_neBot

theorem eventually_exists_germ {x : X} (t : X.presheaf.stalk x) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∃ s, U.germ s = t := by
  obtain ⟨V, hx, s, rfl⟩ := X.presheaf.exists_germ_eq t
  obtain ⟨W, hW, hxW, h⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  filter_upwards [eventually_le_atBot (⟨⟨W, hW⟩, hxW⟩ : AffineNeighborhood x)] with U hU
  have hUW : U.val.val ≤ W := hU
  exact ⟨_, X.presheaf.germ_res_apply (homOfLE (hUW.trans h)) x U.property s⟩

theorem germ_injective [IsIntegral X] {x : X} (U : AffineNeighborhood x) :
    Function.Injective U.germ :=
  germ_injective_of_isIntegral X x U.property

end AffineNeighborhood

theorem eventually_exists_mem {x : X} {t : X.presheaf.stalk x} (ht : t ∈ stalk I x) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∃ s ∈ I.ideal U.val, U.germ s = t := by
  obtain ⟨V, hxV⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hxV, Ideal.map, Ideal.span] at ht
  induction ht using Submodule.span_induction with
  | zero => exact Eventually.of_forall fun U => ⟨0, Ideal.zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb] with U ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    exact ⟨s + t, Ideal.add_mem _ hs ht, by rw [map_add, hs', ht']⟩
  | smul a b _ hb =>
    filter_upwards [AffineNeighborhood.eventually_exists_germ a, hb] with U ⟨s, hs⟩ ⟨t, ht, ht'⟩
    exact ⟨s * t, Ideal.mul_mem_left _ s ht, by rw [map_mul, hs, ht', smul_eq_mul]⟩
  | mem _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    filter_upwards [eventually_le_atBot (⟨V, hxV⟩ : AffineNeighborhood x)] with U hU
    exact ⟨_, I.ideal_le_comap_ideal hU ha, X.presheaf.germ_res_apply _ x U.property a⟩

/-- Spread generation by one element, on an integral locally noetherian scheme.

Every stalk element is represented by sections on sufficiently small
neighborhoods (`AffineNeighborhood.eventually_exists_germ`). If it's a generator of an ideal,
eventually every such section generates the ideal on that neighborhood.
-/
theorem eventually_span_singleton [IsIntegral X] [IsLocallyNoetherian X] {x : X}
    {t : X.presheaf.stalk x} (ht : stalk I x = Ideal.span {t}) :
    ∀ᶠ U : AffineNeighborhood x in atBot, ∀ s, U.germ s = t → I.ideal U.val = Ideal.span {s} := by
  have ht' : t ∈ stalk I x := ht.ge (Ideal.subset_span rfl)
  obtain ⟨V, hxV⟩ := exists_mem_affineOpens x
  have hV : (I.ideal V).map (X.presheaf.germ _ x hxV).hom = Ideal.span {t} :=
    (stalk_eq I hxV).symm.trans ht
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨g, hg⟩ := _root_.IsNoetherian.noetherian (I.ideal V)
  change Ideal.span (g : Set _) = I.ideal V at hg
  -- Each generator on V is a multiple of t after shrinking.
  have hmul (a : g) : ∀ᶠ U : AffineNeighborhood x in atBot, ∃ b,
      (X.presheaf.germ _ x hxV).hom a.val = t * U.germ b := by
    have ha : a.val ∈ I.ideal V := hg.le (Ideal.subset_span a.property)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hV.le (Ideal.mem_map_of_mem _ ha))
    filter_upwards [AffineNeighborhood.eventually_exists_germ b] with U ⟨c, hc⟩
    exact ⟨c, by rw [hc, hb]⟩
  filter_upwards [eventually_le_atBot (⟨V, hxV⟩ : AffineNeighborhood x),
    eventually_exists_mem I ht', eventually_all.mpr hmul] with U hU ⟨s', hs', hs''⟩ hmul'
  intro s hs
  apply le_antisymm
  · rw [← I.map_ideal (show U.val ≤ V from hU), ← hg,
      Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro a ha
    obtain ⟨b, hb⟩ := hmul' ⟨a, ha⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    refine ⟨b, U.germ_injective ?_⟩
    rw [map_mul, hs, ← hb]
    exact X.presheaf.germ_res_apply _ x U.property a
  · rw [Ideal.span_singleton_le_iff_mem, U.germ_injective (hs.trans hs''.symm)]
    exact hs'

/-! ## Irreducible closed sets through a point -/

open TopologicalSpace
variable {x : X}

/-- The irreducible closed set through `x` corresponding to a prime in its stalk. -/
noncomputable def closureOfStalkPrime (p : PrimeSpectrum (X.presheaf.stalk x)) : Closeds X :=
  .closure {X.fromSpecStalk x p}

variable (p : PrimeSpectrum (X.presheaf.stalk x))

theorem mem_closureOfStalkPrime : x ∈ closureOfStalkPrime p :=
  specializes_iff_mem_closure.mp ((X.range_fromSpecStalk (x := x)).le ⟨p, rfl⟩)

theorem irreducible_closureOfStalkPrime : IsIrreducible (closureOfStalkPrime p : Set X) :=
  isIrreducible_singleton.closure

theorem exists_closureOfStalkPrime_eq {C : Closeds X} (hC : IsIrreducible (C : Set X)) (hx : x ∈ C) :
    ∃ p : PrimeSpectrum (X.presheaf.stalk x), closureOfStalkPrime p = C := by
  have he : closure {hC.genericPoint} = (C : Set X) := by
    rw [hC.genericPoint_closure_eq, C.isClosed.closure_eq]
  have hs : hC.genericPoint ⤳ x := specializes_iff_mem_closure.mpr (he.ge hx)
  obtain ⟨q, hq⟩ := (X.range_fromSpecStalk (x := x)).ge hs
  exact ⟨q, SetLike.ext' (by erw [closureOfStalkPrime, Closeds.coe_closure, hq, he])⟩

theorem closureOfStalkPrime_le_closureOfStalkPrime (q : PrimeSpectrum (X.presheaf.stalk x)) :
    closureOfStalkPrime p ≤ closureOfStalkPrime q ↔ q.asIdeal ≤ p.asIdeal := by
  unfold closureOfStalkPrime
  erw [Closeds.closure_le, Set.singleton_subset_iff, Closeds.coe_closure,
    ← specializes_iff_mem_closure,
    (X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes q p).symm

theorem closureOfStalkPrime_le_support :
    closureOfStalkPrime p ≤ I.support ↔ stalk I x ≤ p.asIdeal := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  erw [closureOfStalkPrime, Closeds.closure_le, Set.singleton_subset_iff,
    ← U.property.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    Hom.comp_apply, stalk_eq I hx, Ideal.map_le_iff_le_comap]
  let q : PrimeSpectrum Γ(X, U) := Spec.map (X.presheaf.germ _ x hx) p
  have hU : U.property.fromSpec q ∈ U.val := U.property.range_fromSpec.le ⟨_, rfl⟩
  calc
    U.property.fromSpec q ∈ (I.support : Set X) ↔
        U.property.fromSpec q ∈ (I.support : Set X) ∩ U.val := (and_iff_left hU).symm
    _ ↔ q ∈ PrimeSpectrum.zeroLocus (I.ideal U) := by
      rw [coe_support_inter, ← U.property.fromSpec_image_zeroLocus]
      have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
      exact U.property.fromSpec.isOpenEmbedding.injective.mem_set_image
    _ ↔ _ := PrimeSpectrum.mem_zeroLocus _ _

/-- The vanishing ideal of the irreducible closed set has stalk equal to the prime. -/
theorem stalk_vanishingIdeal_closureOfStalkPrime :
    stalk (vanishingIdeal (closureOfStalkPrime p)) x = p.asIdeal := by
  let J := vanishingIdeal (closureOfStalkPrime p)
  have hJ : J.support = closureOfStalkPrime p := SetLike.ext' (coe_support_vanishingIdeal _)
  have hr : J.radical = J := by
    rw [← vanishingIdeal_support, hJ]
  apply le_antisymm
  · exact (closureOfStalkPrime_le_support J p).mp hJ.ge
  · suffices p.asIdeal ≤ (stalk J x).radical by
      rwa [← stalk_radical J, hr] at this
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro q ⟨hq, hq'⟩
    exact (closureOfStalkPrime_le_closureOfStalkPrime ⟨q, hq'⟩ p).mp
      (((closureOfStalkPrime_le_support J _).mpr hq).trans hJ.le)

end OAI.AlgebraicGeometry.IdealSheaf
