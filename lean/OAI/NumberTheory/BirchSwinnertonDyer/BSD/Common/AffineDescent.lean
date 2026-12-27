module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Descent of affineness across faithfully flat maps

Main API: fpqc descent instances below (`IsAffineHom`, `IsIntegralHom`, `IsFinite`).
Also `isBaseChange_comodule`, the module form of effective descent: the equalizer for
a coaction base changes to the original module, by flatness preserving equalizers.

Proof: suppose X over R is affine after faithfully flat base change to S.
Then X has a universal point x over some S-algebra B in the sense of representing
`S-algebra map + X-point`. This gives B a coaction B→S⊗B, changing S-algebra map
but not point. Its invariants form a subalgebra A, depending only on point and
such that S⊗A=B by module descent. This gives a map X→Spec A by fpqc descent
since Spec B→X is an fpqc epimorphism; it is an iso because after S-base change
the pushout property matches universality of x.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open scoped TensorProduct

/-- Module descent via a coaction. -/
lemma isBaseChange_comodule [Algebra R S] [Module.Flat R S] {B : Type}
    [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
    (δ : B →ₗ[S] S ⊗[R] B) (inj : Function.Injective δ)
    (coassoc : ∀ b, (δ.restrictScalars R).baseChange S (δ b) =
      (TensorProduct.mk R S B 1).baseChange S (δ b)) :
    IsBaseChange S ((δ.restrictScalars R).eqLocus (TensorProduct.mk R S B 1)).subtype := by
  let i := ((δ.restrictScalars R).eqLocus (TensorProduct.mk R S B 1)).subtype
  have fac x : δ (i.liftBaseChange S x) = i.baseChange S x := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul s b =>
      have e : δ (i b) = 1 ⊗ₜ[R] i b := b.2
      rw [LinearMap.liftBaseChange_tmul, map_smul, e, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, LinearMap.baseChange_tmul]
  change Function.Bijective (i.liftBaseChange S)
  constructor
  · have hi : Function.Injective (i.baseChange S) :=
      Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
    exact fun x y e => hi (by rw [← fac, ← fac, e])
  · intro b
    have e := Module.Flat.eqLocus_lTensor_eq S S (δ.restrictScalars R)
      (TensorProduct.mk R S B 1)
    obtain ⟨x,hx⟩ := (SetLike.ext_iff.mp e (δ b)).mp (coassoc b)
    exact ⟨x,inj ((fac x).trans hx)⟩

namespace Sch
namespace AffineDescent

open IsScalarTower (toAlgHom)

variable {X : Sch R} [Algebra R S] {B : Type} [CommRing B]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- A universal point after base change. -/
structure Universal (S : Type) [CommRing S] [Algebra R S] [Algebra S B]
    [IsScalarTower R S B] (x : X.pts B) : Prop where
  lift {T : Type} [CommRing T] [Algebra R T] (i : S →ₐ[R] T) (y : X.pts T) :
    ∃ j : B →ₐ[R] T, j.comp (toAlgHom R S B) = i ∧ X.mapPts j x = y
  ext {T : Type} [CommRing T] [Algebra R T] {j k : B →ₐ[R] T}
    (h : j.comp (toAlgHom R S B) = k.comp (toAlgHom R S B))
    (e : X.mapPts j x = X.mapPts k x) : j = k

variable {x : X.pts B}

lemma Universal.split (h : Universal S x)
    {δ : B →ₐ[R] S ⊗[R] B}
    (hd : δ.comp (toAlgHom R S B) = Algebra.TensorProduct.includeLeft)
    (e : X.mapPts δ x = X.mapPts Algebra.TensorProduct.includeRight x)
    [Algebra R T] {j k : B →ₐ[R] T} (u : S ⊗[R] B →ₐ[R] T)
    (hl : u.comp Algebra.TensorProduct.includeLeft = j.comp (toAlgHom R S B))
    (hr : u.comp Algebra.TensorProduct.includeRight = k)
    (he : X.mapPts j x = X.mapPts k x) :
    u.comp δ = j := by
  apply h.ext
  · rw [AlgHom.comp_assoc, hd, hl]
  · rw [← mapPts_mapPts, e, mapPts_mapPts, hr, he]

lemma Universal.coassoc (h : Universal S x)
    {δ : B →ₐ[R] S ⊗[R] B}
    (hd : δ.comp (toAlgHom R S B) = Algebra.TensorProduct.includeLeft)
    (e : X.mapPts δ x = X.mapPts Algebra.TensorProduct.includeRight x) :
    (Algebra.TensorProduct.map (.id R S) δ).comp δ =
      (Algebra.TensorProduct.map (.id R S) Algebra.TensorProduct.includeRight).comp δ := by
  apply h.ext
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hd, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeLeft]
  · rw [← mapPts_mapPts, ← mapPts_mapPts, e, mapPts_mapPts, mapPts_mapPts,
      Algebra.TensorProduct.map_comp_includeRight, Algebra.TensorProduct.map_comp_includeRight,
      ← mapPts_mapPts, ← mapPts_mapPts, e]

def Compatible (x : X.pts B) (A : Subalgebra R B) : Prop :=
  ∀ {T} [CommRing T] [Algebra R T] (j k : B →ₐ[R] T), X.mapPts j x = X.mapPts k x →
    j.comp A.val = k.comp A.val

open Algebra.TensorProduct in
lemma Universal.descend (h : Universal S x) [Module.Flat R S] :
    ∃ A : Subalgebra R B, Algebra.IsPushout R S A B ∧ Compatible x A := by
  obtain ⟨δ,hd,e⟩ := h.lift (T := S ⊗[R] B) includeLeft (X.mapPts includeRight x)
  let d : B →ₐ[S] S ⊗[R] B := ⟨δ.toRingHom, DFunLike.congr_fun hd⟩
  refine ⟨δ.equalizer includeRight, ⟨isBaseChange_comodule d.toLinearMap ?_ ?_⟩, ?_⟩
  · let u := Algebra.TensorProduct.lift (toAlgHom R S B) (.id R B) (fun _ _ => Commute.all _ _)
    have eq : u.comp δ = .id R B := h.split hd e u
      (by unfold u; rw [lift_comp_includeLeft]; rfl) (by ext; simp [u]) rfl
    exact Function.LeftInverse.injective (g := u) (DFunLike.congr_fun eq)
  · intro b
    exact DFunLike.congr_fun (h.coassoc hd e) b
  · intro T _ _ j k hj
    let u := Algebra.TensorProduct.lift (j.comp (toAlgHom R S B)) k (fun _ _ => Commute.all _ _)
    have eq := h.split hd e u (by unfold u; rw [lift_comp_includeLeft]) (by ext; simp [u]) hj
    have uk : u.comp includeRight = k := by ext; simp [u]
    ext b
    exact (DFunLike.congr_fun eq.symm (b : B)).trans
      ((congrArg u b.2).trans (DFunLike.congr_fun uk (b : B)))

lemma Universal.fpqcEpi (h : Universal S x) (ff : (algebraMap R S).FaithfullyFlat) :
    FpqcEpi (X.ofPt x) := by
  intro T _ a y
  obtain ⟨U,_,i,j,hi,e⟩ := ff_square ff a
  algebraize [i.comp a]
  let k : S →ₐ[R] U := ⟨j, DFunLike.congr_fun e.symm⟩
  obtain ⟨l,-,hl⟩ := h.lift k (X.map i rfl y)
  exact ⟨_,_,_,hi,⟨_,l.comp_algebraMap⟩,hl⟩

variable {A : Subalgebra R B}

lemma Compatible.desc (h : Compatible x A) (epi : FpqcEpi (X.ofPt x)) :
    ∃ f : X ⟶ spec (algebraMap R A), (f.app _ x).val = A.val.toRingHom := by
  obtain ⟨f,e⟩ := epi.desc (specMap _ A.val.comp_algebraMap) (by
    intro T _ a j k he
    algebraize [a]
    let j' : B →ₐ[R] T := ⟨j.val, DFunLike.congr_fun j.property⟩
    let k' : B →ₐ[R] T := ⟨k.val, DFunLike.congr_fun k.property⟩
    exact Subtype.ext (congrArg AlgHom.toRingHom (h j' k' he)))
  refine ⟨f,?_⟩
  rw [← X.ofPt_app_id x]
  exact congr(($(e).app _ (specId _)).val)

lemma Universal.desc_bijective [Algebra.IsPushout R S A B] (h : Universal S x)
    (f : X ⟶ spec (algebraMap R A)) (e : (f.app _ x).val = A.val.toRingHom)
    [Algebra R T] (i : S →ₐ[R] T) :
    Function.Bijective (f.app (algebraMap R T)) := by
  have fac (j : B →ₐ[R] T) : (f.app (algebraMap R T) (X.mapPts j x)).val =
      (j.comp (toAlgHom R A B)).toRingHom := by
    rw [mapPts, f.naturality]
    exact congrArg (j.toRingHom.comp ·) e
  constructor
  · intro y z k
    obtain ⟨a,e₁,rfl⟩ := h.lift i y
    obtain ⟨b,e₂,rfl⟩ := h.lift i z
    have eq : a.comp (toAlgHom R A B) = b.comp (toAlgHom R A B) :=
      AlgHom.coe_ringHom_injective ((fac a).symm.trans ((congrArg Subtype.val k).trans (fac b)))
    rw [Algebra.IsPushout.algHom_ext B eq (e₁.trans e₂.symm)]
  · intro a
    let j := Algebra.pushoutDesc B i
      (⟨a.val, DFunLike.congr_fun a.property⟩ : A →ₐ[R] T) (fun _ _ => mul_comm _ _)
    exact ⟨X.mapPts j x, Subtype.ext ((fac j).trans (by
      unfold j; rw [Algebra.lift_algHom_comp_right]))⟩

lemma Universal.affine (h : Universal S x) (ff : (algebraMap R S).FaithfullyFlat) :
    IsAffineHom X.scheme.hom := by
  have := RingHom.faithfullyFlat_algebraMap_iff.mp ff
  obtain ⟨A,_,c⟩ := h.descend
  obtain ⟨f,e⟩ := c.desc (h.fpqcEpi ff)
  have : IsIso (f.bc (algebraMap R S)) := by
    rw [isIso_iff_app]
    intro T _ i
    algebraize [i.comp (algebraMap R S)]
    exact h.desc_bijective f e ⟨i,fun _ => rfl⟩
  have := isIso_of_bc_ff ff f
  apply (prop_model_iff (@IsAffineHom) (modelOfIso (asIso f) (specModel _)) X.model).mp
  change IsAffineHom (spMap (algebraMap R A))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma universal_of_isPullback
    (sq : IsPullback (spMap (algebraMap S B)) (X.probe x)
      (spMap (algebraMap R S)) X.scheme.hom) :
    Universal S x where
  lift {T} _ _ i y := by
    have w : spMap i.toRingHom ≫ spMap (algebraMap R S) = X.probe y ≫ X.scheme.hom := by
      rw [← spMap_comp, probe_over]; exact congrArg spMap i.comp_algebraMap
    obtain ⟨v,h₁,h₂⟩ := sq.exists_lift _ _ w
    obtain ⟨j,rfl⟩ : ∃ j, spMap j = v := ⟨_, spMap_spPreimage _⟩
    have hj : j.comp (algebraMap S B) = i.toRingHom :=
      spMap_injective (by rw [spMap_comp, h₁])
    have e : j.comp (algebraMap R B) = algebraMap R T := by
      rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, hj]; exact i.comp_algebraMap
    exact ⟨⟨j, DFunLike.congr_fun e⟩, AlgHom.coe_ringHom_injective hj,
      X.probe_injective (by rw [mapPts, probe_map]; exact h₂)⟩
  ext {T} _ _ {j k} h e := by
    apply AlgHom.coe_ringHom_injective
    apply spMap_injective
    apply sq.hom_ext
    · exact (spMap_comp _ _).symm.trans ((congrArg spMap (congrArg AlgHom.toRingHom h)).trans
        (spMap_comp _ _))
    · rw [← probe_map _ j.comp_algebraMap, ← probe_map _ k.comp_algebraMap]
      exact congrArg X.probe e

end AffineDescent

namespace AffineDescent

lemma of_spec_square {X : Sch R} {a : R →+* S} (ha : a.FaithfullyFlat)
    {i : Spec (.of T) ⟶ Spec (.of S)} {p : Spec (.of T) ⟶ X.scheme.left}
    (sq : IsPullback i p (spMap a) X.scheme.hom) : IsAffineHom X.scheme.hom := by
  obtain ⟨b,rfl⟩ : ∃ b, spMap b = i := ⟨_, spMap_spPreimage _⟩
  obtain ⟨x,rfl⟩ := exists_probe_of_over (f := b.comp a) p
    (sq.w.symm.trans (spMap_comp _ _).symm)
  algebraize [a,b,b.comp a]
  exact (universal_of_isPullback (x := x) sq).affine ha

set_option backward.isDefEq.respectTransparency false in
lemma of_square {a : R →+* S} (ha : a.FaithfullyFlat) (Y : Over (Spec (.of R)))
    {P : Scheme.{0}} [IsAffine P] {fst : P ⟶ Spec (.of S)} {snd : P ⟶ Y.left}
    (sq : IsPullback fst snd (spMap a) Y.hom) : IsAffineHom Y.hom := by
  obtain ⟨X,⟨e⟩⟩ : ∃ X : Sch R, Nonempty (X.scheme ≅ Y) :=
    ⟨_,⟨(toOver R).objObjPreimageIso Y⟩⟩
  rw [← Over.w e.inv]
  suffices IsAffineHom X.scheme.hom by infer_instance
  exact of_spec_square ha (i := P.isoSpec.inv ≫ fst)
    (p := P.isoSpec.inv ≫ snd ≫ e.inv.left)
    (sq.of_iso P.isoSpec (.refl _) ((Over.forget _).mapIso e.symm) (.refl _)
      (by simp) (by simp) (by simp) (by simp))

open MorphismProperty

set_option backward.isDefEq.respectTransparency false in
instance : DescendsAlong @IsAffineHom fpqcMap := by
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
  · rw [inf_comm]; exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  intro R S Y i f hi hfst
  have := isAffine_of_isAffineHom (pullback.fst (Spec.map i) f)
  exact of_square (a := i.hom) ((fpqc_spMap_iff i.hom).mp ⟨hi,inferInstance⟩)
    (Over.mk f) (IsPullback.of_hasPullback (Spec.map i) f)

instance : DescendsAlong @IsIntegralHom fpqcMap := by
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]; infer_instance

instance : DescendsAlong @IsFinite fpqcMap := by
  rw [IsFinite.eq_inf]; infer_instance

end AffineDescent
end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
