module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions

/-!
# Rational homomorphisms over algebraically closed fields

An abstract group homomorphism on rational points of a smooth group,
if regular in a nonempty open subset, is induced by a group scheme homomorphism.

First glue as a morphism of schemes using translates, then use
point density to check it is a homomorphism.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {K : Type} [Field K] [IsAlgClosed K]

namespace Sch

variable {X Y : Sch K}

variable [LocallyOfFiniteType X.scheme.hom] [AlgebraicGeometry.IsReduced X.scheme.left]
  [IsSeparated Y.scheme.hom]

lemma ext_onPts {u v : X ⟶ Y} (h : ∀ x, u.onPts K x = v.onPts K x) : u = v := by
  have := Y.separated_iff.mp inferInstance
  obtain ⟨w,e⟩ := lift_closed_ac Y.diagonal (prodLift u v)
    (fun x ↦ ⟨_,Prod.ext rfl (h x)⟩)
  have eu : w = u := congrArg (· ≫ prodFst _ _) e
  have ev : w = v := congrArg (· ≫ prodSnd _ _) e
  exact eu.symm.trans ev

private lemma agree_overlap {V W : Sch K} (i : V ⟶ X) (j : W ⟶ X)
    [IsOpenImmersion i.scheme.left] [IsOpenImmersion j.scheme.left]
    (u : V ⟶ Y) (v : W ⟶ Y)
    (h : ∀ x y, i.onPts K x = j.onPts K y → u.onPts K x = v.onPts K y)
    {a : K →+* S} (x : V.pt a) (y : W.pt a) (e : i.app a x = j.app a y) :
    u.app a x = v.app a y := by
  have : IsOpenImmersion (fiberFst i j).scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare i j).scheme.flip inferInstance
  let t := fiberFst i j ≫ i
  have : IsOpenImmersion t.scheme.left := by
    rw [scheme_comp, Over.comp_left]; infer_instance
  have : LocallyOfFiniteType (fiberProd i j).scheme.hom := by
    rw [← Over.w t.scheme]
    infer_instance
  have := isReduced_of_isOpenImmersion t.scheme.left
  have eq : fiberFst i j ≫ u = fiberSnd i j ≫ v :=
    ext_onPts fun z ↦ h _ _ z.property
  exact congrArg (fun f : fiberProd i j ⟶ Y ↦ f.app a ⟨(x,y),e⟩) eq

lemma exists_of_regular (φ : X.pts K → Y.pts K)
    (h : ∀ x, ∃ (V : Sch K) (i : V ⟶ X) (u : V ⟶ Y),
      IsOpenImmersion i.scheme.left ∧ x ∈ Set.range (i.onPts K) ∧
      ∀ z, u.onPts K z = φ (i.onPts K z)) :
    ∃ f : X ⟶ Y, ∀ x, f.onPts K x = φ x := by
  choose V i u ho hr hu using h
  have cov : IsCover i := by
    refine ⟨ho,fun p ↦ ?_⟩
    obtain ⟨x,hx⟩ := X.exists_support_specializes p
    obtain ⟨z,hz⟩ := hr x
    refine ⟨x,hx.mem_open (i x).scheme.left.isOpenEmbedding.isOpen_range ⟨(V x).support z,?_⟩⟩
    exact (support_app (i x) z).symm.trans (congrArg X.support hz)
  obtain ⟨f,e⟩ := cov.exists_glue u (by
    intro a b _ _ _
    exact agree_overlap _ _ _ _ (fun x y e ↦ by rw [hu, hu, e]))
  refine ⟨f,fun x ↦ ?_⟩
  obtain ⟨z,hz⟩ := hr x
  rw [← hz]
  change (i x ≫ f).onPts K z = _
  rw [e, hu]

end Sch

namespace GS

variable {G H : GS K} [G.IsSmooth]

lemma ext_onPts {f g : G ⟶ H} (h : ∀ x, f.onPts K x = g.onPts K x) : f = g := by
  have := SmoothIntegral.reduced G.scheme.hom
  have := H.separated_field
  exact (forgetSpace K).map_injective (Sch.ext_onPts (u := f.space) h)

lemma of_add_pts (f : G.space ⟶ H.space)
    (h : ∀ x y : G.pts K,
      spaceApp f _ (x + y) = spaceApp f _ x + spaceApp f _ y) :
    ∃ u : G ⟶ H, u.space = f := by
  have := H.separated_field
  have := SmoothIntegral.reduced (G.prod G).scheme.hom
  let add (A : GS K) := (prodFst A A + prodSnd A A).space
  have e : add G ≫ f = Sch.cross f f ≫ add H :=
    Sch.ext_onPts fun x ↦ h x.1 x.2
  refine ⟨homOfAdd f (fun a x y ↦ ?_),rfl⟩
  exact congrArg (fun g : (G.prod G).space ⟶ H.space ↦ g.app a (x,y)) e

omit [G.IsSmooth] [IsAlgClosed K] in
lemma translate_onPts_id (y x : G.pts K) :
    (G.translate y).onPts K x = x + y :=
  (translate_app ..).trans (congrArg (x + ·) (G.map_id y))

lemma exists_of_rational (χ : G.pts K →+ H.pts K)
    {V : Sch K} (i : V ⟶ G.space) (g : V ⟶ H.space)
    [IsOpenImmersion i.scheme.left] [Nonempty V.scheme.left]
    (h : ∀ x, g.onPts K x = χ (i.onPts K x)) :
    ∃ f : G ⟶ H, f.onPts K = χ := by
  have := SmoothIntegral.reduced G.scheme.hom
  have := H.separated_field
  have : LocallyOfFiniteType V.scheme.hom := by
    rw [← Over.w i.scheme]
    infer_instance
  obtain ⟨_,z,-⟩ := (Sch.dense_support (X := V)).nonempty
  obtain ⟨f,hf⟩ := Sch.exists_of_regular (X := G.space) (Y := H.space) χ (by
    intro x
    change G.pts K at x
    let t : G.pts K := i.onPts K z
    let y : G.pts K := x - t
    refine ⟨V,i ≫ G.translate y,g ≫ H.translate (χ y),?_,⟨z,?_⟩,fun t ↦ ?_⟩
    · rw [Sch.scheme_comp, Over.comp_left]; infer_instance
    · exact (translate_onPts_id y t).trans (add_sub_cancel (G := G.pts K) t x)
    · change (H.translate _).onPts K (g.onPts K _) = χ ((G.translate _).onPts K _)
      rw [translate_onPts_id, translate_onPts_id, map_add, h])
  obtain ⟨u,rfl⟩ := of_add_pts f (by
    intro x y
    have hx : ∀ x : G.pts K, spaceApp f _ x = χ x := hf
    rw [hx,hx,hx,map_add])
  exact ⟨u,AddMonoidHom.ext hf⟩
end GS

namespace Sch

lemma eval_unit_ac {X : Sch K} [LocallyOfFiniteType X.scheme.hom] (r : X.Func)
    (h : ∀ z : X.pts K, X.eval z r ≠ 0) {a : K →+* S} (x : X.pt a) :
    IsUnit (X.eval x r) := by
  have all (p : X.scheme.left) : X.funcProbe p ∈ PrimeSpectrum.basicOpen r := by
    obtain ⟨z,hz⟩ := X.exists_support_specializes p
    apply (hz.map X.funcProbe.continuous).mem_open (PrimeSpectrum.basicOpen r).isOpen
    change (X.probe z ≫ X.funcProbe) (IsLocalRing.closedPoint K) ∈ _
    rw [show X.probe z ≫ X.funcProbe = _ from (spMap_eval z).symm]
    change X.eval z r ∉ IsLocalRing.maximalIdeal K
    exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_ne_zero.mpr (h z)))
  by_contra hn
  obtain ⟨m,_,hm⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
  have hp : spMap (X.eval x) ⟨m,inferInstance⟩ ∈ PrimeSpectrum.basicOpen r := by
    rw [spMap_eval]
    exact all _
  exact hp (hm (Ideal.subset_span rfl))

end Sch

namespace GS

variable {G : GS K} [G.IsSmooth] {V : Sch K}

lemma exists_of_rational_Ga (χ : G.pts K →+ K)
    (i : V ⟶ G.space) (r : V.Func)
    [IsOpenImmersion i.scheme.left] [Nonempty V.scheme.left]
    (h : ∀ x, V.eval x r = χ (i.onPts K x)) :
    ∃ f : G ⟶ Ga K, f.onPts K = χ :=
  exists_of_rational (H := Ga K) χ i
    ⟨fun _ x ↦ V.eval x r,fun _ _ _ ↦ Sch.eval_map_apply ..⟩ h

lemma exists_of_rational_Gm (χ : G.pts K →+ Additive Kˣ)
    (i : V ⟶ G.space) (r : V.Func)
    [IsOpenImmersion i.scheme.left] [Nonempty V.scheme.left]
    (h : ∀ x, V.eval x r = (χ (i.onPts K x)).toMul.val) :
    ∃ f : G ⟶ Gm K, f.onPts K = χ := by
  have : LocallyOfFiniteType V.scheme.hom := by
    rw [← Over.w i.scheme]
    infer_instance
  have hn (x : V.pts K) : V.eval x r ≠ 0 := by rw [h]; exact Units.ne_zero _
  let g : V ⟶ (Gm K).space := ⟨fun _ x ↦ Additive.ofMul (Sch.eval_unit_ac r hn x).unit, ?_⟩
  · refine exists_of_rational (H := Gm K) χ i g ?_
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    exact h x
  · intro S T _ _ _ _ j e x
    apply Additive.toMul.injective
    apply Units.ext
    exact Sch.eval_map_apply j e x r

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
