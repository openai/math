module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Cont

import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Compactify
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.SmoothVertical
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Completion to Nisnevich-local

Given a cohomology class over the function field vanishing over the completion,
obtain a pointed étale neighborhood of the place over whose generic fiber
it already vanishes. Indeed: write Spec of the completed DVR as a limit of models
of finite type over the curve, and use cohomological continuity on generic fibers.
But the valuation lifts to a resolution of the finite type model, necessarily
at a relatively smooth point: hence we can get an étale-local lift there.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Spread

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V

variable {B : Base} (v : B.V)


@[expose] public def arcPt : B.X.pt v.Ô := v.localPt.map v.completion

public lemma cres_arcPt : v.arcPt.map v.cres = v.pt := by
  rw [arcPt, Scheme.pt.map_map, v.cres_completion]
  rfl

section
-- (avoid heavy imports).

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

lemma dvr_away {t : R} (ht : Irreducible t) : IsLocalization.Away t K := by
  refine IsLocalization.Away.mk _ ?_ (fun s => ?_) (fun a b e =>
    ⟨0,by rw [IsFractionRing.injective R K e]⟩)
  · exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero)
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors R) s
  obtain ⟨n,h⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero b.2) ht
  obtain ⟨c,hc⟩ := h.dvd
  exact ⟨n,a*c,by rw [← map_pow,hc,map_mul,← mul_assoc, e,map_mul]⟩
end

public lemma arc_square :
    IsPullback (Sp.map v.cincl) (Sp.map v.loc) v.arcPt.hom B.η.hom := by
  have : Mono v.localPt.hom := inferInstanceAs (Mono (B.X.fromSpecStalk v.x))
  have rhs : IsPullback (𝟙 _) (Sp.map v.incl) B.η.hom v.localPt.hom :=
    .of_horiz_isIso_mono ⟨(Category.id_comp _).trans (congrArg Scheme.pt.hom v.localPt_incl).symm⟩
  rw [← Category.comp_id (Sp.map v.loc)]
  refine IsPullback.paste_vert ?_ rhs.flip
  let := v.completion.toAlgebra
  let := v.loc.toAlgebra
  let := (v.loc.comp v.incl).toAlgebra
  have : IsScalarTower v.O B.K v.K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower v.O v.Ô v.K := .of_algebraMap_eq (RingHom.congr_fun v.loc_incl)
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.O
  have ht' : Irreducible (v.completion t) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (by
      rw [v.completion_maximal,ht.maximalIdeal_eq,Ideal.map_span,Set.image_singleton])
  have : IsLocalization.Away t B.K := dvr_away ht
  apply isPullback_SpecMap_of_isPushout
  apply (CommRingCat.isPushout_iff_isPushout (R := v.O) (R' := v.Ô) (S := B.K) (S' := v.K)).mpr
  rw [← Algebra.isLocalization_iff_isPushout (.powers t),
    Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact dvr_away ht'


variable {P S : Scheme.{0}}

/-- A lift at the residue point in the smooth locus gives a pointed étale neighborhood. -/
private lemma lift_smooth {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R)
    [IsClosedImmersion s.hom] (f : P ⟶ S) (y : P.pt R)
    (e : y.hom ≫ f = s.hom) (h : f.SmoothAt y.support) :
    ∃ (U : Scheme.{0}) (u : U ⟶ P) (t : Sp R ⟶ U),
      Etale (u ≫ f) ∧ t ≫ u = y.hom := by
  obtain ⟨z,hz⟩ := h.exists_chart
  obtain ⟨V,hV,a,_,ha,-⟩ := hz.exists_affineSpace
  let x := y.lift V.ι ⟨⟨_,hV⟩, rfl⟩
  have hx : x.hom ≫ V.ι = y.hom := congrArg Scheme.pt.hom (y.pt_lift ..)
  obtain ⟨i,hi⟩ := S.affineCover.exists_eq s.support
  let j := S.affineCover.f i
  let b := s.lift j hi
  have hb : b.hom ≫ j = s.hom := congrArg Scheme.pt.hom (s.pt_lift ..)
  have : IsClosedImmersion (b.hom ≫ j) := by rw [hb]; infer_instance
  have := IsClosedImmersion.of_comp b.hom j
  choose c hc using fun k => (IsClosedImmersion.isAffine_surjective_of_isAffine b.hom).2
    ((x.hom ≫ a).appTop (AffineSpace.coord S k))

  have w : b.hom ≫ AffineSpace.homOfVector j c = x.hom ≫ a := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, hb, Category.assoc, ha,
        ← Category.assoc, hx, e]
    · intro k
      rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
        AffineSpace.homOfVector_appTop_coord,hc]
  refine ⟨_,pullback.snd .. ≫ V.ι,pullback.lift _ _ w,?_,by rw [pullback.lift_snd_assoc,hx]⟩
  rw [Category.assoc, ← ha, ← pullback.condition_assoc, AffineSpace.homOfVector_over]
  infer_instance

private lemma approx [Resolution.Available]
    (p : P ⟶ B.X) [IsQuasiProjective (p ≫ B.π)]
    (y : Sp v.Ô ⟶ P) (e : y ≫ p = v.arcPt.hom) :
    ∃ (U : B.X.EtChart) (u : U.left ⟶ P) (t : Sp v.k ⟶ U.left),
      u ≫ p = U.hom ∧ t ≫ U.hom = v.pt.hom := by
  obtain ⟨Q,f,z,h,-,rfl⟩ := Resolution.lift_valuation (by
    rw [ringChar.eq B.k B.p]; exact B.prime.pos) (p ≫ B.π) y
  let x : Q.pt v.Ô := ⟨z⟩
  have hx : (f ≫ p).pt x = v.arcPt := Scheme.pt.ext ((Category.assoc ..).symm.trans e)
  have : Smooth ((f ≫ p) ≫ B.π) := by rw [Category.assoc]; exact h
  have hs := smoothVertical B (f ≫ p) x
    (hx.symm ▸ maximalExact_of_ptOs _ _ v.completion_maximal.symm)
    (Scheme.Hom.smoothAt _ _)

  have : IsClosedImmersion v.pt.hom := isClosed_singleton_iff_isClosedImmersion.mp v.closed
  have eq : (x.map v.cres).hom ≫ f ≫ p = v.pt.hom := by
    change (Sp.map v.cres ≫ z) ≫ _ = _
    rw [Category.assoc, ← Category.assoc z, e]
    exact congrArg Scheme.pt.hom v.cres_arcPt
  obtain ⟨U,u,t,_,ht⟩ := lift_smooth v.pt (f ≫ p) _ eq
    (by rw [Scheme.pt.support_map]; exact hs)
  exact ⟨.of (u ≫ f ≫ p),u ≫ f,t,Category.assoc ..,
    ((Category.assoc ..).symm.trans (by rw [ht, eq]))⟩


private lemma model_tower :
    ∃ (I : Type) (_ : Preorder I) (_ : OrderTop I) (_ : Stages I)
      (X : Tower I) (_ : X.Good) (g : ∀ i, X.obj i ⟶ B.X)
      (a : Sp v.Ô ⟶ X.obj ⊤),
      IsIso a ∧ a ≫ g ⊤ = v.arcPt.hom ∧
      (∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ g i = g j) ∧
      ∀ i ≠ ⊤, IsQuasiProjective (g i ≫ B.π) := by
  obtain ⟨R,_,j,_,φ,e⟩ :
      ∃ (R : Type) (_ : CommRing R) (j : Sp R ⟶ B.X) (_ : IsOpenImmersion j)
        (φ : R →+* v.Ô), Sp.map φ ≫ j = v.arcPt.hom := by
    obtain ⟨k,hk⟩ := B.X.affineCover.exists_eq v.arcPt.support
    let x := v.arcPt.lift _ hk
    let U : Scheme := B.X.affineCover.X k
    let c := U.isoSpec
    have : IsIso c.inv := inferInstance
    have : IsOpenImmersion (B.X.affineCover.f k) := inferInstance
    have : IsOpenImmersion (c.inv ≫ B.X.affineCover.f k) := IsOpenImmersion.comp _ _
    refine ⟨Γ(U, ⊤), inferInstance, c.inv ≫ B.X.affineCover.f k, inferInstance,
      Sp.pre (x.hom ≫ c.hom), ?_⟩
    erw [Sp.map_pre,Category.assoc,c.hom_inv_id_assoc]
    exact congrArg Scheme.pt.hom (v.arcPt.pt_lift ..)
  let := φ.toAlgebra
  let X := (RingTower.fg R v.Ô).spec
  let D (i : Finset v.Ô) := Algebra.adjoin R (i : Set v.Ô)
  let p : ∀ i, X.obj i ⟶ Sp R :=
    WithTop.recTopCoe (Sp.map φ) (fun i => Sp.map (algebraMap R (D i)))

  have nat {i l} (h : i ≤ l) : X.map h ≫ p i = p l := by
    induction i with
    | top =>
      obtain rfl : l = ⊤ := top_unique h
      rw [X.map_refl, Category.id_comp]
    | coe i =>
      change Sp.map _ ≫ Sp.map (algebraMap R (D i)) = _
      rw [← Sp.map_comp]
      induction l <;> rfl
  refine ⟨_, _, _, inferInstance, X, inferInstance, fun i => p i ≫ j, 𝟙 (Sp v.Ô),
    inferInstanceAs (IsIso (𝟙 (Sp v.Ô))), (Category.id_comp _).trans e,
    fun i l h => by rw [← Category.assoc,nat], ?_⟩
  intro i hi
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  have := RingTower.finiteType_fg R v.Ô i
  have : LocallyOfFiniteType (Sp.map (algebraMap R (D i))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr this)
  exact IsQuasiProjective.of_affine ((Sp.map (algebraMap R (D i)) ≫ j) ≫ B.π)


end OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V

namespace OAI.NumberTheory.Transcendence.AGp

variable {S Y Z : Scheme.{0}} [IsLocallyNoetherian S] (A : AGp S) {n : ℤ}

public abbrev etRes (f : Y ⟶ S) : (A.et (𝟙 _)).H n →+ (A.et f).H n :=
  (A.etPull f (Category.comp_id f)).H n

public lemma etPull_res {f : Y ⟶ S} {g : Z ⟶ S}
    (h : Z ⟶ Y) (e : h ≫ f = g) (x : (A.et (𝟙 _)).H n) :
    (A.etPull h e).H n (A.etRes f x) = A.etRes g x := by
  subst g
  rw [etRes, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, etPull_comp]

public lemma etRes_zero {f : Y ⟶ S} {g : Z ⟶ S}
    (h : Z ⟶ Y) (e : h ≫ f = g)
    {x : (A.et (𝟙 _)).H n} (hx : A.etRes f x = 0) : A.etRes g x = 0 := by
  rw [← etPull_res _ h e,hx,map_zero]

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V

variable {B : Base} (v : B.V)


/-- Triviality over the local field implies triviality over the generic
fiber of some Nisnevich neighborhood of the place. -/
public lemma exists_et_neighborhood [Resolution.Available] [BasicFacts.{0}]
    [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
    (A : AGp (Sp B.K)) {n : ℤ} (x : (A.et (𝟙 _)).H n)
    (hx : A.etRes (Sp.map v.loc) x = 0) :
    ∃ (U : B.X.EtChart) (t : Sp v.k ⟶ U.left), t ≫ U.hom = v.pt.hom ∧
      A.etRes (pullback.fst B.η.hom U.hom) x = 0 := by
  obtain ⟨I,_,_,_,X,_,g,a,_,e,nat,qp⟩ := v.model_tower
  have c := Tower.cartesian_const (I := I) B.η.hom
  have d : X.Natural (.const _ _) g :=
    fun _ _ h => (nat h).trans (Category.comp_id _).symm
  let Y := Tower.pb c.natural d
  have : Y.Good :=
    (c.pb_snd d).good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance
  let f (i : I) : Y.obj i ⟶ Sp B.K := pullback.fst B.η.hom (g i)
  have m ⦃i j⦄ (h : i ≤ j) : Y.map h ≫ f i = f j :=
    (Tower.natural_pb_fst c.natural d h).trans (Category.comp_id _)

  have w : (pullback.snd B.η.hom (g ⊤) ≫ inv a) ≫ v.arcPt.hom = f ⊤ ≫ B.η.hom := by
    rw [Category.assoc,← e,IsIso.inv_hom_id_assoc]
    exact pullback.condition.symm
  have van := A.etRes_zero _ (v.arc_square.lift_snd _ _ w) hx
  obtain ⟨i⟩ : Nonempty (Stage I) := inferInstance
  obtain ⟨j,h,hj⟩ := (A.et_continuous Y f m n).eq_zero (i := i)
    ((A.etPull_res _ (m le_top) x).trans van)
  rw [AGp.etPull_res] at hj
  have := qp j j.property
  obtain ⟨U,u,t,l,ht⟩ := v.approx (g j) (a ≫ X.map le_top) (by rw [Category.assoc,nat,e])
  exact ⟨U,t,ht,A.etRes_zero
    (pullback.lift (pullback.fst ..) (pullback.snd .. ≫ u)
      (by rw [Category.assoc,l,pullback.condition]))
    (pullback.lift_fst ..) hj⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V
