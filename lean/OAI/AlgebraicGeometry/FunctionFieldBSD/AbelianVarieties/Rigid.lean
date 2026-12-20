module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.RingTheory.LocalAlgebra.Factorial

/-!
# Global functions in smooth proper families with section

We use a noetherian induction. Over affine base:
if domain, restrict to generic fibre. Otherwise, for a nonzero zero-divisor
`a`, use rigidity mod `a` and mod ann(`a`). A section vanishing at the origin
is divisible by `a` stalkwise. The (raw) quotient restricted mod ann(`a`)
is regular by flatness, hence constant. Multiplying by `a` gives the claim.
-/

noncomputable section
open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R]

private lemma raw_specΓ (f : X ⟶ Y) (s : Γ(Y, ⊤)) :
    f.rawMap (Y.toSpecΓ.spCoord s) = X.toSpecΓ.spCoord (f.appTop s) := by
  funext x
  rw [rawMap_apply, spCoord_toSpecΓ, spCoord_toSpecΓ]
  exact f.mapOs_germOs ⊤ x trivial s

private lemma inj_specΓ :
    Function.Injective X.toSpecΓ.spCoord :=
  fun _ _ h => X.germOs_ext fun y _ => by
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, h]

private def RigidBase (S : Scheme.{0}) : Prop :=
  ∀ ⦃X : Scheme.{0}⦄ (p : X ⟶ S) [Smooth p] [IsProper p] [GeometricallyConnected p]
    (o : S ⟶ X) (_ : o ≫ p = 𝟙 _) (s : Γ(X, ⊤)), (p ≫ o).appTop s = s

private lemma RigidBase.base (p : X ⟶ S) [Smooth p] [IsProper p] [GeometricallyConnected p]
    (o : S ⟶ X) (ho : o ≫ p = 𝟙 _) (i : Y ⟶ S) (rigid : RigidBase Y) (t : X.Raw)
    (ht : ∀ y, (pullback p i).RegAt y ((pullback.fst p i).rawMap t)) :
    (pullback.fst p i).rawMap (t - (p ≫ o).rawMap t) = 0 := by
  let o' := pullback.lift (f := p) (g := i) (i ≫ o) (𝟙 _) (by simp [ho])
  have eq : pullback.fst p i ≫ p ≫ o =
      (pullback.snd p i ≫ o') ≫ pullback.fst p i := by
    rw [pullback.condition_assoc, Category.assoc, pullback.lift_fst]
  obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (fun y _ => ht y)
  have hs' : (pullback.fst p i).rawMap t = (pullback p i).toSpecΓ.spCoord s :=
    funext fun y => by
      rw [spCoord_toSpecΓ]
      exact (hs y (show y ∈ (⊤ : (pullback p i).Opens) from trivial)).symm
  rw [map_sub, ← RingHom.comp_apply, ← comp_rawMap, eq, comp_rawMap, RingHom.comp_apply,
    hs', raw_specΓ, rigid _ o' (pullback.lift_snd ..) s, sub_self]

private lemma RigidBase.field (k : Type) [Field k] : RigidBase (Sp k) := by
  intro X p _ _ _ o ho s
  have := GeometricallyConnected.connectedSpace_of_subsingleton p
  have := p.isIntegral_of_smooth
  let := (isField_of_universallyClosed k p).toField
  apply (p ≫ o).appTop.hom.injective
  have : (p ≫ o) ≫ (p ≫ o) = p ≫ o := by simp [reassoc_of% ho]
  simpa only [comp_appTop, ConcreteCategory.comp_apply] using congrArg (fun f => f.appTop s) this

private lemma RigidBase.base_reg (p : X ⟶ S) [Smooth p] [IsProper p] [GeometricallyConnected p]
    (o : S ⟶ X) (ho : o ≫ p = 𝟙 _) (i : Y ⟶ S) (rigid : RigidBase Y) (s : Γ(X, ⊤)) :
    (pullback.fst p i).rawMap (X.toSpecΓ.spCoord (s - (p ≫ o).appTop s)) = 0 := by
  rw [map_sub, ← raw_specΓ]
  apply rigid.base p o ho i _ fun y => ?_
  rw [raw_specΓ]
  exact regAt_spCoord ..

private lemma RigidBase.domain (R : Type) [CommRing R] [IsDomain R] : RigidBase (Sp R) := by
  intro X p _ _ _ o ho s
  let i := Sp.map (algebraMap R (FractionRing R))
  have : IsSchemeTheoreticallyDominant i := dense_specMap _ (IsFractionRing.injective ..)
  symm
  apply sub_eq_zero.mp
  have hi : Function.Injective (pullback.fst p i).appTop := (pullback.fst p i).app_injective ⊤
  apply hi
  apply inj_specΓ
  rw [map_zero, map_zero, ← raw_specΓ]
  exact RigidBase.base_reg p o ho i (RigidBase.field _) s

private lemma mem_stalk (j : Y ⟶ X) [IsClosedImmersion j]
    (s : X.Raw) (hs : j.rawMap s = 0) (x : X) :
    s x ∈ j.ker.stalk x := by
  by_cases h : j.ker.stalk x = ⊤
  · rw [h]; trivial
  have : x ∈ (j.ker.support : Set X) := j.ker.mem_support_iff_stalk_ne_top.mpr h
  rw [j.support_ker, (j.isClosedEmbedding.isClosed_range).closure_eq] at this
  obtain ⟨y, rfl⟩ := this
  rw [stalk_ker]
  exact congrFun hs y

private abbrev res (p : X ⟶ Sp R) (I : Ideal R) := pullback.fst p (Sp.map (Ideal.Quotient.mk I))

private local instance (I : Ideal R) : IsClosedImmersion (Sp.map (Ideal.Quotient.mk I)) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) I

private lemma ker_res (p : X ⟶ Sp R) (I : Ideal R) (x : X) :
    (res p I).ker.stalk x = I.map (p.pt (X.ptOs x)).toRingHom := by
  unfold res
  rw [IdealSheafData.ker_fst_of_isClosedImmersion, Sp.ker_mk,
    ← IdealSheafData.eval_ptOs, ← IdealSheafData.eval_pt, Sp.eval_ideal]

private abbrev ann (a : R) := (⊥ : Ideal R).colon {a}

private lemma stalk_ann (p : X ⟶ Sp R) [Flat p] (a : R) (x : X) (b : X.Os x) :
    b ∈ (res p (ann a)).ker.stalk x ↔ p.spCoord a x * b = 0 := by
  rw [ker_res, spCoord_apply]
  let f := (p.pt (X.ptOs x)).toRingHom
  have h : Flat (Sp.map f) := by
    rw [← Sp.hom_pt, Sp.pt_toRingHom, Scheme.pt.hom_pt]
    infer_instance
  have hf : f.Flat := Flat.SpecMap_iff.mp h
  constructor
  · suffices (ann a).map f ≤ ann (f a) by
      intro hb
      rw [mul_comm]
      exact Submodule.mem_colon_singleton.mp (this hb)
    refine Ideal.map_le_iff_le_comap.mpr fun c hc => ?_
    rw [Ideal.mem_comap, ann, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    rw [show c * a = 0 from Submodule.mem_colon_singleton.mp hc, map_zero]; rfl
  · intro hb
    apply OAI.RingTheory.LocalAlgebra.mem_map_colon_of_flat hf
    simpa using hb

private lemma regular_ann (p : X ⟶ Sp R) [Flat p] (a : R) (t : X.Raw)
    (h : ∀ x, X.RegAt x (p.spCoord a * t)) :
    let Y := pullback p (Sp.map (Ideal.Quotient.mk (ann a)))
    ∀ y : Y, Y.RegAt y ((res p (ann a)).rawMap t) := by
  intro Y y
  let j := res p (ann a)
  obtain ⟨u, hu, eu⟩ := X.exists_regAt (t (j y))
  have e := ((p.regAt_spCoord a _).mul hu).eventuallyEq (h _) (by simp [eu])
  refine (hu.map j y).congr ?_
  filter_upwards [(j.continuous.tendsto y).eventually e] with z hz
  rw [rawMap_apply, rawMap_apply, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ← stalk_ker]
  rw [stalk_ann, mul_sub, sub_eq_zero]
  exact hz

private lemma RigidBase.step (a : R)
    (ih : RigidBase (Sp (R ⧸ Ideal.span {a}))) (jh : RigidBase (Sp (R ⧸ ann a))) :
    RigidBase (Sp R) := by
  intro X p _ _ _ o ho s
  let r := s - (p ≫ o).appTop s
  have hr : (p ≫ o).appTop r = 0 := by
    have : (p ≫ o) ≫ (p ≫ o) = p ≫ o := by simp [reassoc_of% ho]
    unfold r
    rw [map_sub, sub_eq_zero]
    symm
    simpa only [comp_appTop, ConcreteCategory.comp_apply] using congrArg (fun f => f.appTop s) this
  have (x : X) : p.spCoord a x ∣ X.toSpecΓ.spCoord r x := by
    have h := mem_stalk (res p _) _ (ih.base_reg p o ho _ s) x
    rw [ker_res, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
    rwa [spCoord_apply]
  choose t et using this
  have et' : X.toSpecΓ.spCoord r = p.spCoord a * t := funext et
  have h := jh.base p o ho _ t (regular_ann p a t (by rw [← et']; exact X.toSpecΓ.regAt_spCoord r))
  have h' : p.spCoord a * (t - (p ≫ o).rawMap t) = 0 := funext fun x =>
    (stalk_ann p a x _).mp (mem_stalk _ _ h x)
  have he : (p ≫ o).rawMap (p.spCoord a) = p.spCoord a := by
    rw [← comp_spCoord, Category.assoc, ho, Category.comp_id]
  rw [mul_sub, ← et', ← he, ← map_mul, ← et', raw_specΓ, hr, map_zero, sub_zero] at h'
  exact (sub_eq_zero.mp (inj_specΓ (h'.trans (map_zero _).symm))).symm

private lemma RigidBase.sp (R : Type) [CommRing R] [IsNoetherianRing R] :
    RigidBase (Sp R) := by
  suffices ∀ I : Ideal R, ∀ {T : Type} [CommRing T] (f : R →+* T),
      Function.Surjective f → RingHom.ker f = I → RigidBase (Sp T) from
    this _ (RingHom.id R) Function.surjective_id rfl
  intro I
  induction I using (wellFounded_gt (α := Ideal R)).induction with
  | h I ih =>
    rintro T _ f sur rfl
    cases subsingleton_or_nontrivial T
    · intro X p _ _ _ o ho s
      exact X.germOs_ext fun x => isEmptyElim (show PrimeSpectrum T from p x)
    by_cases h : ∀ b a : T, b * a = 0 → b = 0 ∨ a = 0
    · have : NoZeroDivisors T := ⟨h _ _⟩
      have := NoZeroDivisors.to_isDomain T
      exact RigidBase.domain T
    push Not at h
    obtain ⟨b,a,h,hb,ha⟩ := h
    have H (J : Ideal T) (c : T) (ne : c ≠ 0) (hc : c ∈ J) : RigidBase (Sp (T ⧸ J)) := by
      refine ih _ ?_ ((Ideal.Quotient.mk J).comp f) (Ideal.Quotient.mk_surjective.comp sur) rfl
      obtain ⟨x,rfl⟩ := sur c
      refine lt_of_le_not_ge (fun y hy => ?_) fun e => ne (e (show x ∈ _ from ?_))
      · simp [RingHom.mem_ker.mp hy]
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
    exact RigidBase.step a (H (Ideal.span {a}) a ha (Ideal.subset_span rfl))
      (H (ann a) b hb (Submodule.mem_colon_singleton.mpr h))

public lemma bijective_appTop_of_smooth_proper (p : X ⟶ S) [Smooth p] [IsProper p]
    [GeometricallyConnected p] [IsLocallyNoetherian S]
    (o : S ⟶ X) (ho : o ≫ p = 𝟙 _) :
    Function.Bijective p.appTop := by
  constructor
  · apply Function.LeftInverse.injective (g := o.appTop)
    intro s
    rw [← ConcreteCategory.comp_apply, ← comp_appTop, ho]
    simp
  intro s
  refine ⟨o.appTop s, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← comp_appTop]
  symm
  apply sub_eq_zero.mp
  apply inj_specΓ
  rw [map_zero]
  funext x
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let i := (X.ptOs x).hom ≫ p
  have h := (RigidBase.sp _).base_reg p o ho i s
  let b : (pullback p i).pt (X.Os x) :=
    ⟨pullback.lift (X.ptOs x).hom (𝟙 _) (Category.id_comp i).symm⟩
  have e : (pullback.fst p i).pt b = X.ptOs x := Scheme.pt.ext (pullback.lift_fst ..)
  refine (Scheme.pt.eval_ptOs x _).symm.trans ?_
  rw [← e, Scheme.pt.eval_pt, h, map_zero]
  rfl

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.AGp

public instance : RigidTheory where
  appTop {S} _ {A} h := by
    have := h.smooth
    have := h.geo
    have := h.proper
    exact A.alg.π.bijective_appTop_of_smooth_proper A.zeroHom.hom A.zeroHom.over

end OAI.NumberTheory.Transcendence.AGp
