module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Geometric points of a restriction of scalars

As coinduction, or as a permutation module with label action for a
restriction of a base-changed group in a Galois extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open scoped RepNotation

namespace BSD.Common

section Criterion

open _root_.Representation Representation

variable {R G H V W : Type} [CommRing R] [Group G] [Group H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

structure IsCoindFamily (φ : H →* G) (ρ : Representation R G V)
    (σ : Representation R H W) (p : G → V →ₗ[R] W) : Prop where
  left (h : H) (g : G) (x : V) : p (φ h * g) x = σ h (p g x)
  right (g g' : G) (x : V) : p (g * g') x = p g (ρ g' x)
  bijective : Bijective fun x (i : G ⧸ φ.range) => p i.out⁻¹ x

variable {φ : H →* G} {ρ : Representation R G V}
    {σ : Representation R H W} {p : G → V →ₗ[R] W}

def IsCoindFamily.equiv (h : IsCoindFamily φ ρ σ p) : ρ ≃ᵣ coind φ σ :=
  let f : V →ₗ[R] coindV φ σ :=
    { toFun := fun x => ⟨fun g => p g x, fun s g => h.left s g x⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul _ _ _) }
  .ofLinearEquiv (.ofBijective f (by
    let e := IsTransversal.restrictLinear φ (fun i : G ⧸ φ.range => i.out⁻¹) σ
    have hb : Bijective (e ∘ f) := h.bijective
    refine ⟨hb.1.of_comp, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hb.2 (e y)
    exact ⟨x, (IsTransversal.standard φ).injective σ hx⟩))
    (fun g x => Subtype.ext (funext fun s => (h.right s g x).symm))

lemma IsCoindFamily.equiv_apply (h : IsCoindFamily φ ρ σ p) (x : V) (g : G) :
    (h.equiv x).val g = p g x := rfl

end Criterion

namespace GS

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "η" => algebraMap K L
local notation "Ω" => AlgebraicClosure K
local notation "Λ" => AlgebraicClosure L

/-- The action on geometric points. -/
abbrev geometricRep (X : GS K) : Representation ℤ (GalAbs K) (X.pts Ω) :=
  Representation.ofDistribMulAction _ _ _

section Coind

variable (X : GS L) [HasRes K X]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

lemma coindCoord_w (g : GalAbs K) :
    (algebraMap L Λ).comp η =
      (i.comp g.toAlgHom).toRingHom.comp (algebraMap K Ω) := by
  exact (IsScalarTower.algebraMap_eq K L Λ).symm.trans
    (i.comp g.toAlgHom).comp_algebraMap.symm

/-- The coinduced coordinate. -/
def coindCoord (g : GalAbs K) : (X.res K).pts Ω →ₗ[ℤ] X.pts Λ :=
  (X.resPt _ (coindCoord_w i g)).toIntLinearMap

lemma coindCoord_resMap {X X' : GS L} [HasRes K X] [HasRes K X'] (u : X ⟶ X')
    (g : GalAbs K) (x : (X.res K).pts Ω) :
    X'.coindCoord i g ((resMap K u).onPts Ω x) =
      u.onPts Λ (X.coindCoord i g x) :=
  resPt_resMap u _ (coindCoord_w i g) x

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "φ" => ContinuousMonoidHom.toMonoidHom (GalAbs.restrict i)
local notation "I" => GalAbs K ⧸ MonoidHom.range (φ)

private lemma finite_cosets : Finite (I) :=
  Finite.of_equiv _ (GalAbs.cosetEquiv i).symm

lemma coset_split :
    RingPushout η (algebraMap K Ω)
      (.pi fun _ : I => algebraMap L Λ)
      (.pi fun z : I => (i.comp z.out⁻¹.toAlgHom).toRingHom) := by
  have := finite_cosets i
  let e : (I) ≃ (L →ₐ[K] Ω) := GalAbs.cosetEquiv i
  have hcard : Nat.card (I) = Module.finrank K L := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
  refine (RingPushout.of_embeddings e e.injective hcard).ofEquiv (.piCongrRight fun z : I =>
    (z.out⁻¹.trans (GalAbs.liftEquiv i)).toRingEquiv) ?_ rfl
  ext x z
  change i (z.out⁻¹ (e z x)) = algebraMap L Λ x
  have he : e z = z.out.toAlgHom.comp (GalAbs.embedding i) :=
    (congrArg e z.out_eq.symm).trans (GalAbs.cosetEquiv_mk i z.out)
  rw [he]
  change i (z.out.symm (z.out (GalAbs.embedding i x))) = _
  rw [AlgEquiv.symm_apply_apply, GalAbs.embedding_commutes]

lemma coindCoord_family :
    IsCoindFamily (φ) (X.res K).geometricRep X.geometricRep (X.coindCoord i) where
  left h g x := by
    refine Eq.trans ?_ (X.map_resPt _ h.toAlgHom.comp_algebraMap _
      (coindCoord_w i g) x).symm
    change X.resPt _ (coindCoord_w i (φ h * g)) x = _
    apply X.resPt_congr
    exact RingHom.ext fun y => GalAbs.restrict_apply i h (g y)
  right g g' x :=
    (X.resPt_map _ (coindCoord_w i g) _ g'.toAlgHom.comp_algebraMap x).symm
  bijective := by
    have := finite_cosets i
    exact X.bijective_pi_resPt (coset_split i)

/-- Geometric points in coinduced coordinates. -/
def resGeometric :
    (X.res K).geometricRep ≃ᵣ X.geometricRep.coind (φ) :=
  (X.coindCoord_family i).equiv

lemma resGeometric_apply (x : (X.res K).pts Ω) (g : GalAbs K) :
    (X.resGeometric i x).val g = X.coindCoord i g x := rfl

end Coind

section Labels

variable (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]
  (i : L →ₐ[K] AlgebraicClosure K)

local notation "W" => GS.res K (Y.bc η)

/-- Coordinates indexed by `Gal(L/K)` using the anchor `i`. -/
def labelCoord (g : Gal(L/K)) : (W).pts Ω →ₗ[ℤ] Y.pts Ω :=
  ((Y.resBCoord _ _ (i.comp g.toAlgHom).comp_algebraMap).onPts Ω).toIntLinearMap

lemma labelCoord_resLabel (g g' : Gal(L/K)) (x : (W).pts Ω) :
    Y.labelCoord i g ((Y.resLabel L g').onPts Ω x) =
      Y.labelCoord i (g * g') x :=
  congrArg (fun u : (W).bc (algebraMap K Ω) ⟶ Y.bc (algebraMap K Ω) => NatHom.onPts u Ω x)
    (Y.resLabel_resBCoord g' (i.comp g.toAlgHom).comp_algebraMap)

lemma labelCoord_resMap {Y Z : GS K} [HasRes K (Y.bc η)] [HasRes K (Z.bc η)]
    (u : Y ⟶ Z) (g : Gal(L/K)) (x : ((Y.bc η).res K).pts Ω) :
    Z.labelCoord i g ((resMap K (u.bc η)).onPts Ω x) =
      u.onPts Ω (Y.labelCoord i g x) :=
  congrArg (fun v : ((Y.bc η).res K).bc (algebraMap K Ω) ⟶ Z.bc (algebraMap K Ω) =>
    NatHom.onPts v Ω x)
    (Y.resMap_resBCoord u (i.comp g.toAlgHom).comp_algebraMap)

lemma labelCoord_action (σ : GalAbs K) (τ : Gal(L/K)) (h : ∀ y, i (τ y) = σ (i y))
    (g : Gal(L/K)) (x : (W).pts Ω) :
    Y.labelCoord i g ((W).geometricRep σ x) =
      Y.geometricRep σ (Y.labelCoord i (τ⁻¹ * g) x) := by
  refine (Y.map_resBCoord
    (h := (i.comp (τ⁻¹ * g).toAlgHom).comp_algebraMap)
    (h' := (i.comp g.toAlgHom).comp_algebraMap)
    _ σ.toAlgHom.comp_algebraMap ?_ x).symm
  ext y
  change σ (i (τ.symm (g y))) = i (g y)
  rw [← h, AlgEquiv.apply_symm_apply]

lemma labels_split [FiniteDimensional K L] [IsGalois K L] :
    RingPushout η (algebraMap K Ω)
      (.pi fun g : Gal(L/K) => (i.comp g.toAlgHom).toRingHom) (.pi fun _ => .id Ω) :=
  RingPushout.of_embeddings _ (fun _ _ h => AlgEquiv.ext (fun x =>
    i.injective (DFunLike.congr_fun h x))) (IsGalois.card_aut_eq_finrank K L)

lemma labelCoord_bijective [FiniteDimensional K L] [IsGalois K L] :
    Bijective fun x g => Y.labelCoord i g x :=
  (isoPt (Y.resBSplit (labels_split i)) (.id Ω)).bijective

end Labels

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
