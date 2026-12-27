module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Defs
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FP.Universal
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.Transfer

import Mathlib.CategoryTheory.Limits.Preserves.Opposites

import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Construction of a model

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Basic` for the public API.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe u v u' v' u'' v''


namespace BSD.P4.Env.Impl
open BSD.SharedCat

variable (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

private abbrev A := (FP (FP E)ᵒᵖ)ᵒᵖ
private abbrev emb : E ⥤ A E := FP.y E ⋙ (FP.y (FP E)ᵒᵖ).rightOp
attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_rightOp

open Functor

private lemma univ (D : Type u') [Category.{v'} D] [Abelian D] :
    UniversalAt (empty E) (emb E) D where
  lift F _ _ := by
    let G := FP.extend (FP.extend F).op
    let K := (FP.y (FP E)ᵒᵖ).rightOp
    let e : K ⋙ G.leftOp ≅ FP.extend F :=
      NatIso.unop (FP.extendIso (FP.extend F).op).symm
    exact ⟨G.leftOp, inferInstance, preservesFiniteLimits_leftOp _,
      preservesFiniteColimits_leftOp _,
      ⟨isoWhiskerLeft (FP.y E) e ≪≫ FP.extendIso F⟩⟩
  liftHom F G _ _ _ _ _ _ := by
    let K := (FP.y (FP E)ᵒᵖ).rightOp
    have := comp_preservesFiniteColimits K F
    have H := FP.bijective G.rightOp F.rightOp
    refine (FP.bijective (K ⋙ F) (K ⋙ G)).comp
      (show Function.Bijective (fun f : F ⟶ G => whiskerLeft K f) from ?_)
    constructor
    · intro f g h
      exact congrArg NatTrans.leftOp (show f.rightOp = g.rightOp from
        H.1 (congrArg NatTrans.op h))
    · intro f
      obtain ⟨g, hg⟩ := H.2 (NatTrans.op f)
      exact ⟨g.leftOp, congrArg NatTrans.unop hg⟩
open AsSmall

local instance : HasFiniteProducts (AsSmall.{0} E) := ⟨fun _ => inferInstance⟩

local instance : (up.{v, u, 0} (C := E)).IsEquivalence :=
  inferInstanceAs ((AsSmall.equiv (C := E)).functor.IsEquivalence)

private lemma univSmall (D : Type u') [Category.{v'} D] [Abelian D] :
    UniversalAt (empty E) (up ⋙ emb (AsSmall.{0} E)) D where
  lift F _ _ := by
    obtain ⟨G, _, _, _, ⟨e⟩⟩ := (univ (AsSmall.{0} E) D).lift (down ⋙ F)
      (empty_mapsSES _)
    exact ⟨G, inferInstance, inferInstance, inferInstance, ⟨isoWhiskerLeft up e⟩⟩
  liftHom F G _ _ _ _ _ _ := by
    let K := emb (AsSmall.{0} E)
    let W := (whiskeringLeft E (AsSmall.{0} E) D).obj up
    have h : Function.Bijective (fun f : K ⋙ F ⟶ K ⋙ G => W.map f) :=
      ⟨W.map_injective, W.map_surjective⟩
    exact h.comp ((univ _ D).liftHom _ _)

theorem freyd (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] :
    ∃ (B : Type (max u v)) (_ : SmallCategory B) (_ : Abelian B)
      (U : E ⥤ B), U.Full ∧ U.Faithful ∧ U.Additive ∧
      (∀ X, Injective (U.obj X)) ∧
      (∀ (D : Type (max u v)) [SmallCategory D] [Abelian D],
        UniversalAt (empty E) U D) ∧
      (∀ (D : Type u') [Category.{v'} D] [Abelian D],
        UniversalAt (empty E) U D) := by
  refine ⟨_, _, _, up ⋙ emb (AsSmall.{0} E), inferInstance, inferInstance, inferInstance,
    fun X => ?_, univSmall E, univSmall E⟩
  change Injective (Opposite.op ((FP.y _).obj _))
  infer_instance

end BSD.P4.Env.Impl


namespace BSD.P4.Env.Impl

open ObjectProperty SerreClassLocalization ZeroObject

variable {E : Type u} [Category.{v} E] [Preadditive E] (σ : ExactData E)
  {B : Type u'} [Category.{v'} B] [Abelian B] (U : E ⥤ B) [U.Additive]

def kills (P : ObjectProperty B) : Prop :=
  ∀ ⦃S⦄, σ.confl S →
    P (kernel (S.map U).f) ∧ P (S.map U).homology ∧ P (cokernel (S.map U).g)

def rel : ObjectProperty B := fun X =>
  ∀ (P : ObjectProperty B) [P.IsSerreClass], kills σ U P → P X

instance : (rel σ U).IsSerreClass where
  exists_zero := ⟨0, isZero_zero B, fun P _ _ => P.prop_zero⟩
  prop_of_mono f _ h P _ hp := P.prop_of_mono f (h P hp)
  prop_of_epi f _ h P _ hp := P.prop_of_epi f (h P hp)
  prop_X₂_of_shortExact hs h₁ h₃ P _ hp :=
    P.prop_X₂_of_shortExact hs (h₁ P hp) (h₃ P hp)

lemma kills_rel : kills σ U (rel σ U) := fun _ h =>
  ⟨fun _ _ hp => (hp h).1, fun _ _ hp => (hp h).2.1, fun _ _ hp => (hp h).2.2⟩

variable {A : Type u''} [Category.{v''} A] [Abelian A] (L : B ⥤ A)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

open Preadditive

omit [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
private lemma sh_iff (S : ShortComplex A) :
    S.ShortExact ↔ Mono S.f ∧ S.Exact ∧ Epi S.g :=
  ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩,
   fun h => { mono_f := h.1, exact := h.2.1, epi_g := h.2.2 }⟩

lemma map_ses_iff (S : ShortComplex B) :
    (S.map L).ShortExact ↔
      IsZero (L.obj (kernel S.f)) ∧ IsZero (L.obj S.homology) ∧
      IsZero (L.obj (cokernel S.g)) := by
  rw [sh_iff, mono_iff_isZero_kernel, ShortComplex.exact_iff_isZero_homology,
    epi_iff_isZero_cokernel,
    (PreservesKernel.iso L S.f).isZero_iff,
    (PreservesCokernel.iso L S.g).isZero_iff,
    (S.mapHomologyIso L).isZero_iff]
  rfl

lemma exact_iff_kills : σ.mapsSES (U ⋙ L) ↔
    ∀ X, rel σ U X → IsZero (L.obj X) := by
  constructor
  · intro h X hX
    refine hX (ObjectProperty.inverseImage IsZero L) ?_
    exact fun S hS => (map_ses_iff L (S.map U)).1 (h hS)
  · intro h S hS
    obtain ⟨h₁, h₂, h₃⟩ := kills_rel σ U hS
    exact (map_ses_iff L (S.map U)).2 ⟨h _ h₁, h _ h₂, h _ h₃⟩

lemma inverts (h : σ.mapsSES (U ⋙ L)) :
    (rel σ U).isoModSerre.IsInvertedBy L := by
  rw [exact_iff_kills] at h
  intro X Y f hf
  rw [isIso_iff_mono_and_epi, mono_iff_isZero_kernel, epi_iff_isZero_cokernel,
    ← (PreservesKernel.iso L f).isZero_iff, ← (PreservesCokernel.iso L f).isZero_iff]
  exact ⟨h _ hf.1, h _ hf.2⟩

variable [L.IsLocalization (rel σ U).isoModSerre]

lemma quotient_mapsSES : σ.mapsSES (U ⋙ L) :=
  (exact_iff_kills σ U L).mpr fun X => (isZero_obj_iff L (rel σ U) X).mpr

universe u₃ v₃

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma quotient_universalAt (D : Type u₃) [Category.{v₃} D] [Abelian D]
    (h : UniversalAt (empty E) U D) : UniversalAt σ (U ⋙ L) D where
  lift F hadd hF := by
    obtain ⟨G, _, _, _, ⟨e⟩⟩ := h.lift F (empty_mapsSES F)
    have hG := inverts σ U G (fun S hS =>
      ShortComplex.shortExact_of_iso (S.mapNatIso e.symm) (hF hS))
    let H := Localization.lift G hG L
    let i : L ⋙ H ≅ G := Localization.fac G hG L
    have : PreservesFiniteLimits H :=
      (preservesFiniteLimits_comp_iff L (rel σ U) H).mp
        (preservesFiniteLimits_of_natIso i.symm)
    have : PreservesFiniteColimits H :=
      (preservesFiniteColimits_comp_iff L (rel σ U) H).mp
        (preservesFiniteColimits_of_natIso i.symm)
    exact ⟨H, H.additive_of_preserves_binary_products, inferInstance,
      inferInstance, ⟨Functor.associator .. ≪≫ Functor.isoWhiskerLeft U i ≪≫ e⟩⟩
  liftHom F G _ _ _ _ _ _ := by
    have hL : Function.Bijective (fun x : F ⟶ G => Functor.whiskerLeft L x) :=
      (Localization.fullyFaithfulWhiskeringLeft L
        (rel σ U).isoModSerre D).homEquiv.bijective
    exact (h.liftHom ..).comp hL

/-- Maps from these objects can be killed after inflation. -/
def killable : ObjectProperty B :=
  fun X => ∀ ⦃e⦄ (f : X ⟶ U.obj e), ∃ (e' : E) (i : e ⟶ e'), σ.infl i ∧ f ≫ U.map i = 0

variable [∀ e, Injective (U.obj e)]

instance : (killable σ U).IsSerreClass where
  exists_zero := ⟨0, isZero_zero B, fun e _ => ⟨e, _, σ.id_mem e, (isZero_zero B).eq_of_src _ _⟩⟩
  prop_of_mono j _ hY e f := by
    obtain ⟨g, rfl⟩ := Injective.factors f j
    obtain ⟨_, i, hi, hi'⟩ := hY g
    exact ⟨_, i, hi, by rw [Category.assoc, hi', comp_zero]⟩
  prop_of_epi j _ hX e f := by
    obtain ⟨_, i, hi, hi'⟩ := hX (j ≫ f)
    exact ⟨_, i, hi, by rw [← cancel_epi j, ← Category.assoc, hi', comp_zero]⟩
  prop_X₂_of_shortExact {S} h h₁ h₃ e f := by
    obtain ⟨_, i, hi, hi'⟩ := h₁ (S.f ≫ f)
    have := h.epi_g
    rw [Category.assoc] at hi'
    obtain ⟨_, j, hj, hj'⟩ := h₃ (h.exact.desc _ hi')
    refine ⟨_, i ≫ j, σ.comp_mem hi hj, ?_⟩
    rw [U.map_comp, ← Category.assoc, ← h.exact.g_desc _ hi', Category.assoc, hj', comp_zero]

variable [U.Full] [U.Faithful]

set_option backward.isDefEq.respectTransparency false in
lemma killable_rel : rel σ U ≤ killable σ U := by
  intro X hX
  apply hX
  intro S hS
  refine ⟨?_, ?_, ?_⟩
  · intro e f
    obtain ⟨g, rfl⟩ := Injective.factors f (kernel.ι (S.map U).f)
    obtain ⟨g, rfl⟩ := U.map_surjective g
    obtain ⟨_, i, j, hi, hj⟩ := σ.push hS g
    refine ⟨_, i, hi, ?_⟩
    rw [Category.assoc, ← U.map_comp, hj, U.map_comp]
    erw [kernel.condition_assoc, zero_comp]
  · intro e f
    refine ⟨e, _, σ.id_mem _, ?_⟩
    rw [U.map_id, Category.comp_id]
    let T := S.map U
    obtain ⟨g, rfl⟩ := Injective.factors f T.homologyι
    obtain ⟨w, hw⟩ := U.map_surjective (T.pOpcycles ≫ g)
    have hw' : S.f ≫ w = 0 := by
      apply U.map_injective
      rw [U.map_comp, hw, U.map_zero]
      change T.f ≫ _ = _
      simp
    obtain ⟨j, rfl⟩ := σ.prop_g hS w hw'
    have : g = T.fromOpcycles ≫ U.map j := by
      rw [← cancel_epi T.pOpcycles, ← hw, U.map_comp, T.p_fromOpcycles_assoc]
      rfl
    rw [this]
    simp
  · intro e f
    refine ⟨e, _, σ.id_mem _, ?_⟩
    rw [U.map_id, Category.comp_id, ← cancel_epi (cokernel.π (S.map U).g), comp_zero]
    obtain ⟨w, hw⟩ := U.map_surjective (cokernel.π (S.map U).g ≫ f)
    suffices w = 0 by rw [← hw, this, U.map_zero]
    have := σ.epi_g hS
    rw [← cancel_epi S.g, comp_zero]
    apply U.map_injective
    rw [U.map_comp, hw, U.map_zero]
    erw [cokernel.condition_assoc, zero_comp]

omit [Abelian A] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
lemma lift_after {X : B} {e : E} (f : L.obj X ⟶ L.obj (U.obj e)) :
    ∃ (e' : E) (i : e ⟶ e'), σ.infl i ∧ ∃ g, f ≫ L.map (U.map i) = L.map g := by
  obtain ⟨p, rfl⟩ := Localization.exists_leftFraction L (rel σ U).isoModSerre f
  obtain ⟨e', i, hi, hi'⟩ := killable_rel σ U _ p.hs.1 (kernel.ι p.s)
  obtain ⟨g, hg⟩ : ∃ g, p.s ≫ g = U.map i :=
    ⟨_, (ShortComplex.exact_kernel p.s).comp_descToInjective (U.map i) hi'⟩
  exact ⟨e', i, hi, p.f ≫ g, by
    rw [← hg, L.map_comp, p.map_comp_map_s_assoc, L.map_comp]⟩

include σ
omit [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
lemma quotient_faithful : (U ⋙ L).Faithful where
  map_injective {x y} f g eq := by
    rw [← sub_eq_zero, ← (U ⋙ L).map_sub] at eq
    let d := f - g
    have h := (map_eq_zero_iff L (rel σ U) (U.map d)).1 eq
    obtain ⟨_, i, hi, hi'⟩ := killable_rel σ U _ h (Abelian.image.ι _)
    have := σ.mono hi
    apply sub_eq_zero.mp
    rw [← cancel_mono i, zero_comp]
    apply U.map_injective
    rw [U.map_comp, U.map_zero, ← Abelian.image.fac (U.map d), Category.assoc, hi', comp_zero]

lemma quotient_full : (U ⋙ L).Full where
  map_surjective {x y} f := by
    have := quotient_faithful σ U L
    obtain ⟨z, i, hi, g, hg⟩ := lift_after σ U L f
    obtain ⟨g, rfl⟩ := U.map_surjective g
    change f ≫ (U ⋙ L).map i = (U ⋙ L).map g at hg
    have := (quotient_mapsSES σ U L).mono hi
    obtain ⟨h, rfl⟩ : ∃ h, h ≫ i = g := by
      rcases σ.confl_of_infl hi with h | ⟨w, p, hp, h⟩
      · exact ⟨g ≫ inv i, by simp⟩
      · have hg' : g ≫ p = 0 := by
          apply (U ⋙ L).map_injective
          rw [(U ⋙ L).map_comp, ← hg, Category.assoc, ← (U ⋙ L).map_comp, hp, (U ⋙ L).map_zero,
            comp_zero, (U ⋙ L).map_zero]
        exact σ.prop_f h g hg'
    exact ⟨h, by simpa only [Functor.map_comp, cancel_mono] using hg.symm⟩

omit [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
lemma quotient_effaces : Effaces σ (U ⋙ L) := by
  intro X Y i hi x f
  obtain ⟨X', Y', i', hi', ⟨e⟩⟩ := (SerreClassLocalization.mono_iff L (rel σ U) i).mp hi
  let ex : L.obj X' ≅ X := Arrow.leftFunc.mapIso e
  let ey : L.obj Y' ≅ Y := Arrow.rightFunc.mapIso e
  have w : ex.hom ≫ i = L.map i' ≫ ey.hom := Arrow.w e.hom
  obtain ⟨z, j, hj, g, hg⟩ := lift_after σ U L (ex.hom ≫ f)
  obtain ⟨h, rfl⟩ := Injective.factors g i'
  refine ⟨z, j, hj, ey.inv ≫ L.map h, ?_⟩
  rw [← cancel_epi ex.hom, ← Category.assoc, ← Category.assoc _ i, w,
    Category.assoc _ ey.hom, ey.hom_inv_id_assoc]
  exact hg.trans (L.map_comp ..)

end BSD.P4.Env.Impl

/-! ## Universe independence -/

public section

namespace BSD.P4.Env.Impl

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  (σ : ExactData E)

open ObjectProperty

theorem existsModel : ∃ M : Model σ, ∀ (D : Type u') [Category.{v'} D] [Abelian D],
    UniversalAt σ M.U D := by
  obtain ⟨B, _, _, U, _, _, _, _, hu, hv⟩ := freyd.{u, v, u', v'} E
  let N := rel σ U
  let L := N.isoModSerre.Q
  let := SerreClassLocalization.abelian L N
  have := SerreClassLocalization.preservesFiniteLimits L N
  have := SerreClassLocalization.preservesFiniteColimits L N
  let M : Model σ := {
    A := N.isoModSerre.Localization
    U := U ⋙ L
    full := quotient_full σ U L
    faithful := quotient_faithful σ U L
    exact := quotient_mapsSES σ U L
    effaces := quotient_effaces σ U L
    universal := fun D _ _ => quotient_universalAt σ U L D (hu D)
  }
  exact ⟨M, fun D _ _ => quotient_universalAt σ U L D (hv D)⟩

theorem model_nonempty : Nonempty (Model σ) := ⟨(existsModel.{u, v, 0, 0} σ).choose⟩

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

omit [HasFiniteBiproducts E] in
private theorem compIso (M N : Model σ)
    (F : M.A ⥤ N.A) (G : N.A ⥤ M.A)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : M.U ⋙ F ≅ N.U) (e' : N.U ⋙ G ≅ M.U) :
    Nonempty (F ⋙ G ≅ 𝟭 M.A) := by
  let i : M.U ⋙ F ⋙ G ≅ M.U ⋙ 𝟭 M.A :=
    (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ e' ≪≫
      (Functor.rightUnitor _).symm
  obtain ⟨f, hf⟩ := ((M.universal _).liftHom ..).2 i.hom
  obtain ⟨g, hg⟩ := ((M.universal _).liftHom ..).2 i.inv
  refine ⟨⟨f, g, ((M.universal _).liftHom ..).1 ?_, ((M.universal _).liftHom ..).1 ?_⟩⟩
  · simp [hf, hg]
  · simp [hf, hg]

theorem universalAt (M : Model σ) (D : Type u') [Category.{v'} D] [Abelian D] :
    UniversalAt σ M.U D := by
  obtain ⟨N, hN⟩ := existsModel.{u, v, u', v'} σ
  obtain ⟨F, _, _, _, ⟨i⟩⟩ := (N.universal _).lift M.U M.exact
  obtain ⟨G, _, _, _, ⟨j⟩⟩ := (M.universal _).lift N.U N.exact
  constructor
  · intro H _ hH
    obtain ⟨H', _, _, _, ⟨e⟩⟩ := (hN D).lift H hH
    exact ⟨G ⋙ H', inferInstance, inferInstance, inferInstance, ⟨(Functor.associator ..).symm ≪≫
      Functor.isoWhiskerRight j H' ≪≫ e⟩⟩
  intro K L _ _ _ _ _ _
  have : F.IsEquivalence :=
    .mk' G (compIso _ _ _ F G i j).some.symm (compIso _ _ _ G F j i).some
  have hF : Function.Bijective (fun f : K ⟶ L => Functor.whiskerLeft F f) :=
    let W := (Functor.whiskeringLeft _ _ D).obj F
    ⟨W.map_injective, W.map_surjective⟩
  have h : Function.Bijective (fun f : K ⟶ L => Functor.whiskerLeft (N.U ⋙ F) f) :=
    ((hN D).liftHom ..).comp hF
  let e := (Functor.whiskeringLeft _ _ D).mapIso i
  let W := Functor.whiskeringLeft E M.A D
  have e' : (fun f : K ⟶ L => Functor.whiskerLeft M.U f) =
      (Iso.homCongr (e.app K) (e.app L)) ∘ (fun f => Functor.whiskerLeft (N.U ⋙ F) f) := by
    funext f
    change (W.obj M.U).map f = e.inv.app K ≫ (W.obj _).map f ≫ e.hom.app L
    rw [e.hom.naturality]
    simp [W]
  rw [e']
  exact (Iso.homCongr (e.app K) (e.app L)).bijective.comp h

end BSD.P4.Env.Impl

end
end OAI.NumberTheory.BirchSwinnertonDyer
